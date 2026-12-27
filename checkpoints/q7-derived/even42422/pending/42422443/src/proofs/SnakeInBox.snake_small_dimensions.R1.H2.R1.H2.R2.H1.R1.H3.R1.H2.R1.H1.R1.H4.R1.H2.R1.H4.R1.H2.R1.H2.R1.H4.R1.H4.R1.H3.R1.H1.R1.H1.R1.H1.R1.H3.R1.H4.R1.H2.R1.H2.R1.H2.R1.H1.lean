import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s35242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 999920069864292432) (lf 57349)) (node (lf 6778429481) (lf 1035935128222482476) (lf 6778429481) (lf 6778429481)) (node (lf 70922862469153) (lf 9298194926834138529820) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121032805) (lf 108860778528776) (lf 8121032805) (lf 8121032805))) (node (node (lf 7379454313395251101828) (lf 3195211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 136352865214584) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 9371954890327439704108) (lf 1925327) (lf 1925327)) (node (lf 7449976913) (lf 129751768203276) (lf 7449976913) (lf 7449976913))) (node (node (lf 7895918115861830975622) (lf 86871082819614) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094107701) (lf 810734804009386014) (lf 4094107701) (lf 4094107701)) (node (lf 14967087323) (lf 846775145363636232) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 1071941381092147226) (lf 2089207) (lf 2089207))) (node (node (lf 2214846491) (lf 1008913529384468508) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860077) (lf 7895918118056491204636) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 14765416540) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747966) (lf 8707755012281399296048) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204363) (lf 3440927) (lf 9445777921807710224476) (lf 1204363)) (node (lf 11745419399) (lf 878307492533633076) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 9298113863140357341214) (lf 141300197728417) (lf 141300197728417)) (node (lf 1049465172316979368) (lf 8560280116893024223240) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046286980976582794) (lf 3244383) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401455) (lf 1026938375871692886) (lf 401455) (lf 401455)) (node (lf 663631) (lf 8265006138411358617658) (lf 663631) (lf 663631)) (node (lf 7047094321) (lf 8781641047976964751372) (lf 7047094321) (lf 7047094321))) (node (node (lf 50031738724379) (lf 13423370384) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564839) (lf 1116985076229275688) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 891811141905858572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 103364830920736) (lf 8389615675) (lf 8389615675))) (node (node (lf 999887088878043286) (lf 837756396606275614) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557187741) (lf 6420241642551826022428) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 17181892736) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 9445777897618454413360) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222793) (lf 1008908580441292858) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 1117002670025932840) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079361672) (lf 3375473) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719405) (lf 1035953271707844708) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 9298276011418640646208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 8560009910810986151962) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 139647641542782) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 864793392700719162) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 135800021450778) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 8191246169420499304480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516225564) (lf 878297596123529256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7084401006900703232156) (lf 8486285986010308657180) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 1112516666208354398) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889394241) (lf 129755660517446) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972293469052934) (lf 3522875) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1417261) (lf 1035933474257133632) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 6862999537914772619308) (lf 127556839325832) (lf 127556839325832)) (node (lf 8523735147) (lf 8117360102938608271372) (lf 8523735147) (lf 8523735147))) (node (node (lf 954862087519273106) (lf 3416479) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 97318390276241) (lf 756690508969213980) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 9150621005030519259220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8781496940485470027802) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 711654512359882780) (lf 14832345243) (lf 14832345243)) (node (lf 138001394393243) (lf 1026943870007279712) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 12616958003) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 103365904662576) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454621) (lf 783720902490964012) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 1008916278163537948) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643239) (lf 8559982879317617229832) (lf 128108608643239) (lf 128108608643239)) (node (lf 1157564759124410560) (lf 130856782774366) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 1153042459476590672) (lf 548871)) (node (lf 1315106069726691332) (lf 1135014320024813612) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 96718788228421268019740704) (lf 9372080982320913285148) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835916005) (lf 127552476479496) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155211) (lf 3342667) (lf 1155211) (lf 1155211)) (node (lf 59927477723149) (lf 963886881576763476) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925339) (lf 7084387489496965791790) (lf 1925339) (lf 1925339)) (node (lf 7449944113) (lf 8117459182130410602508) (lf 7449944113) (lf 7449944113))) (node (node (lf 3825410057) (lf 94567664803884) (lf 3825410057) (lf 3825410057)) (node (lf 16443220149) (lf 963857191340261406) (lf 16443220149) (lf 16443220149)) (node (lf 14967070931) (lf 135798813491208) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 8560289133987883630618) (lf 8658034793) (lf 8658034793))) (node (node (lf 6375612447) (lf 1116978478823964700) (lf 6375612447) (lf 6375612447)) (node (lf 68723839311925) (lf 9371657643955939688476) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 15570722920) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985919) (lf 1044931877553176624) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1597587) (lf 3293473) (lf 9445795942803289505896) (lf 1597587)) (node (lf 1384489) (lf 1008913530995081268) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 900814494748737576) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 8707863076682223829000) (lf 1925227) (lf 1925227))) (node (node (lf 148439304617990) (lf 3391845) (lf 148439304617990) (lf 148439304617990)) (node (lf 516143) (lf 1135024766928781398) (lf 516143) (lf 516143)) (node (lf 7449862223) (lf 8486457139288823463994) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 8781650055176219508748) (lf 974965) (lf 974965))) (node (node (lf 10404368998033204142098) (lf 117660831580246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 864785696119324716) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 990890333708189708) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 8707709967489032486944) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 963877533244899358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021037) (lf 900814493943431196) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1062958375723958342) (lf 1859683) (lf 1859683)) (node (lf 70927023841345) (lf 120958896275516) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 828759099802173576) (lf 1035935129162006586) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768159698950) (lf 8486457129393218813992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389500973) (lf 6493974566855176880140) (lf 8389500973) (lf 8389500973))) (node (node (lf 1269907) (lf 3539315) (lf 1269907) (lf 1269907)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 1026937276695609428) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 96767358402586) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569883) (lf 878296495538143256) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 1026926277821235264) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 1062947928685772826) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 999887084515360800) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910173) (lf 109964250382376) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 6862999529118679597084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 129757943210210) (lf 6493884492663606050824) (lf 129757943210210) (lf 129757943210210)) (node (lf 8657838145) (lf 14898937936) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315267629) (lf 1135012668542779456) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 7822257251347178405932) (lf 876623) (lf 876623)) (node (lf 8523735087) (lf 8781442889593360089100) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910035) (lf 3359103) (lf 1677910035) (lf 1677910035)) (node (lf 797232803100295312) (lf 109961632940060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8120967255) (lf 9372081013107238862932) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 122056126218266) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805813389) (lf 878296495806578716) (lf 10805813389) (lf 10805813389)) (node (lf 9224227824150620029082) (lf 1117018061578109028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 990895284127760444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 108863462883376) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454609) (lf 837764098019508268) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341567) (lf 8412670146501176623132) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 96766150443016) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 140753058660456) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 1062977062656868432) (lf 1138821)) (node (lf 6912548903) (lf 878307492130979886) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 9150341752166807830558) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835915945) (lf 891787498379329544) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 147337511018500) (lf 3260753) (lf 147337511018500) (lf 147337511018500)) (node (lf 130304812884109) (lf 1026937276360065108) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 9298194936729743179822) (lf 15906611405) (lf 15906611405)) (node (lf 8657936489) (lf 999876089399083020) (lf 8657936489) (lf 8657936489))) (node (node (lf 10805780617) (lf 107214061830190) (lf 10805780617) (lf 10805780617)) (node (lf 1515699) (lf 1134993977180651550) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 806229005090111500) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 96767761055776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615255) (lf 1144000076588236828) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 900812294920142876) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838161) (lf 15839158380) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 8560280138883256778800) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 7046832169) (lf 1116999922052169780) (lf 7046832169) (lf 7046832169)) (node (lf 9445602264933595480224) (lf 9297942731852075089960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 909419) (lf 8781713103371979554824) (lf 909419) (lf 909419))) (node (node (lf 97316510998665) (lf 3359079) (lf 97316510998665) (lf 97316510998665)) (node (lf 104465417232550) (lf 1035951072684589152) (lf 104465417232550) (lf 104465417232550)) (node (lf 16040714439) (lf 9298167921729048674362) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8781713105571002810380) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 125357412974692) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 1008900884195442732) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344076) (lf 1062947927746248716) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 120957017227296) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793629) (lf 1026907585788018718) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 8486276978811053899804) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 999920075568562268) (lf 15369789603) (lf 15369789603)) (node (lf 8658083937) (lf 130854501072956) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 1044936280432255112) (lf 1144021520219095098) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8486466157489772093634) (lf 9298167911833444024360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590573) (lf 8117288045344570212364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147957907) (lf 3424633) (lf 12147957907) (lf 12147957907)) (node (lf 11215908654132681343016) (lf 1135033563021803622) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376054855) (lf 1117018065336205412) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569869) (lf 963877532842246168) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416524441) (lf 126457260146790) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 98417028759584) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768237) (lf 8560280130087163756576) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910161) (lf 1008913530189774888) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 7822257242551085383708) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8190984947447971807240) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 17180917840) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009357) (lf 116561655914580) (lf 4094009357) (lf 4094009357)) (node (lf 1486246157188972610) (lf 8265096202707324796972) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144045712696983758) (lf 8560136003903971360780) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 1026906486611935260) (lf 434227) (lf 434227)) (node (lf 6510256153) (lf 9298194964217533874272) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 140747824168986) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 1144050654458658936) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 13288128563) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 127555160834096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8265006124671624773776) (lf 109964250415148) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819226783) (lf 9371909845535072895004) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 8191147077034557440008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3416479) (lf 990900775847329862) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 1153051255569743952) (lf 1138823)) (node (lf 11342766215) (lf 1116999921649516590) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 8264916051025648255006) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474212521) (lf 1062924286098538504) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3277149) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877965025420) (lf 1135023663659057236) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 8264979113515059462196) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 1152998479011381260) (lf 8657936433) (lf 8657936433))) (node (node (lf 828750302635278472) (lf 107214867136570) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 810740301567524904) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 9395658764) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8191147090228696973344) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365609119) (lf 774706001822973982) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919622172) (lf 8486258964412544385052) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 15973376110) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 8707863098672456384560) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 109963646165050) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 581699) (lf 963880282695057448) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 84671790792716) (lf 16846266603) (lf 16846266603))) (node (node (lf 87970662154376) (lf 3178861) (lf 87970662154376) (lf 87970662154376)) (node (lf 130854635823270) (lf 1135030264486920288) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698586323) (lf 1026930679088971840) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 6936696432321592819738) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 136352529252472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 1135001673762045996) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 1153019920293822476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2072701) (lf 130852622024736) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 1144001176099864606) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 7084333436405832597532) (lf 103915996946589) (lf 103915996946589)) (node (lf 1876069) (lf 1062970466325332060) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 13288210502) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 163831125229612) (lf 1008911878976176192) (lf 163831125229612) (lf 163831125229612)) (node (lf 8486466157489704943750) (lf 9298194933431208296488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930401964) (lf 6936768482219049484300) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295670937) (lf 3187075) (lf 14295670937) (lf 14295670937)) (node (lf 106114751783081) (lf 1144050657881211000) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 103364428267546) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638235) (lf 1035935126880305176) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 1135023663994601556) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 16577331248) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180221) (lf 8560289137286418513952) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677893785) (lf 1116985075893731368) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 9371783744745506291740) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 84671522357256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751809) (lf 130856648556636) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110512261177481) (lf 3227975) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702989) (lf 125357748478052) (lf 3288702989) (lf 3288702989)) (node (lf 1925325) (lf 9298113870836938735660) (lf 1925325) (lf 1925325)) (node (lf 1144045712428351662) (lf 9395896332) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429642899) (lf 107212585435160) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 1144000076923781148) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 9372081032898448162936) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 990876586591518746) (lf 991351) (lf 991351))) (node (node (lf 14832607389) (lf 954848892238331932) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504365) (lf 6420178592157042720796) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 655411) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 891809488611885104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 124256760676515) (lf 1008900880973979692) (lf 124256760676515) (lf 124256760676515)) (node (lf 35738222010401) (lf 9150611967044938924060) (lf 35738222010401) (lf 35738222010401)) (node (lf 66527500755045) (lf 103363220307976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 1071965570347958342) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 1044956066809086032) (lf 155653)) (node (lf 6778429485) (lf 1116987274916986924) (lf 6778429485) (lf 6778429485)) (node (lf 96716463925156082222497824) (lf 9371981903129110954012) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258153) (lf 9127460872) (lf 7047258153) (lf 7047258153))) (node (node (lf 7379454317793297612932) (lf 3244363) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009357) (lf 138551888011388) (lf 4094009357) (lf 4094009357)) (node (lf 1695883) (lf 9372062976718496792620) (lf 1695883) (lf 1695883)) (node (lf 7449976881) (lf 130851279847436) (lf 7449976881) (lf 7449976881))) (node (node (lf 1253401) (lf 107212988088350) (lf 1253401) (lf 1253401)) (node (lf 7852236853) (lf 837756401773658142) (lf 7852236853) (lf 7852236853)) (node (lf 14832853203) (lf 12013600776) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8191345245313766752282) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 1026906486276390940) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860061) (lf 8264852999531353325596) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329633) (lf 14899634270) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 8781541988576371720240) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335435) (lf 3178785) (lf 9445795936206219739228) (lf 1335435)) (node (lf 15503581351) (lf 109964250480692) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 9298194927933650157598) (lf 106115288670369) (lf 106115288670369)) (node (lf 9150634525732254580904) (lf 8707854069482969071624) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980775231620) (lf 3277151) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1035945575126450262) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 954873084648259642) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 9445723834631716569100) (lf 8657707057) (lf 8657707057))) (node (node (lf 50031738740763) (lf 116557897359444) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564823) (lf 783720902826508332) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 1112497969007476748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 7305757417884556427296) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 878304192522305566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 6641602571436743295004) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 108863664291910) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841401) (lf 8781713125362212110384) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 2617319431) (lf 2617319431)) (node (lf 128105521225897) (lf 1008913531397734458) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504854511682) (lf 1135017068535447592) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389501035) (lf 8559982881516640485388) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 1117018061242564708) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9372062987713613070400) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 8707583863400931000346) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 139651064135806) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 954865385248292922) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 990890334647713818) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727329366077) (lf 8707755003485306273824) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10625756967207516225560) (lf 878300894658461736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697964) (lf 9150368772665060474908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 1112519964743286878) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658034785) (lf 130855172161606) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188972293469052932) (lf 3178813) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 401453) (lf 1035935129564659776) (lf 401453) (lf 401453)) (node (lf 127556839325832) (lf 7084360466799689891884) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960495) (lf 8191147079233580695564) (lf 7449960495) (lf 7449960495))) (node (node (lf 954862087250788484) (lf 3441021) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751766673) (lf 774704907478728732) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510272597) (lf 9298194957620464107604) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 108861986488346) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386186381) (lf 756690508633669660) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001528610971) (lf 1117015862554853472) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161194702) (lf 12617932860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 8117414165925346115632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677861009) (lf 878297596391964716) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575611) (lf 1026930676673052700) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8707556831907562078216) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124213952) (lf 140752387571806) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 1062971565098647632) (lf 548883)) (node (lf 1315106070263595012) (lf 1144008871808360492) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 96718788228420168508112928) (lf 6862945487022662680606) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608659657) (lf 129751499767816) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 3178833) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 1008922874092453972) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794187) (lf 9297996778346138517550) (lf 1794187) (lf 1794187)) (node (lf 8657952849) (lf 8560181039900245147660) (lf 8657952849) (lf 8657952849))) (node (node (lf 10805780631) (lf 94567664214060) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675520925874) (lf 1008893187614048286) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846151899) (lf 990890333439754248) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 8707908122574102265882) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915351) (lf 1116999920441557020) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221912093) (lf 6346436651858344083484) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 15570231400) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 1062946276331094064) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3326241) (lf 9445804952201567518828) (lf 1597603)) (node (lf 2751782921) (lf 1026919680415924276) (lf 2751782921) (lf 2751782921)) (node (lf 7121298999747529801888) (lf 7822194198753371848744) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449976939) (lf 8707908112678497615880) (lf 7449976939) (lf 7449976939))) (node (node (lf 148439304618014) (lf 3424613) (lf 148439304618014) (lf 148439304618014)) (node (lf 909359) (lf 1144031966183538774) (lf 909359) (lf 909359)) (node (lf 778319) (lf 9150539925943575281722) (lf 778319) (lf 778319)) (node (lf 1007733) (lf 8707908114877520871436) (lf 1007733) (lf 1007733))) (node (node (lf 10404369013426501156891) (lf 123154967126112) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023575) (lf 109962706681900) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 999897532962947084) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8781496943784004911136) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 1008893187278503966) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 7822194192156302082076) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 127555362160720) (lf 6913040483) (lf 6913040483)) (node (lf 8658083961) (lf 122058407919676) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 1044936280432255142) (lf 1116999922454822970) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 127008023060679) (lf 9150539916047970631720) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 6936696424625011425292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1728659) (lf 3252619) (lf 1728659) (lf 1728659)) (node (lf 3288703017) (lf 1144039659006836836) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283858) (lf 1135023667752697940) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 878307490654584856) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 1135012668878323776) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664121374) (lf 10737836064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 1044923081460154400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357598865) (lf 954855489308098600) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808193998979228) (lf 7084360458003596869660) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134155989721314) (lf 76974940848136) (lf 134155989721314) (lf 134155989721314)) (node (lf 141304359002361) (lf 15570108496) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 499757) (lf 1135014321366990912) (lf 499757) (lf 499757)) (node (lf 745539) (lf 9297996777246626889772) (lf 745539) (lf 745539)) (node (lf 140203773485231) (lf 103363488743436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 3383707) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544912) (lf 954848892573876252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510272537) (lf 9150593984532266614870) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 127553684439066) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684894365) (lf 878297595318222876) (lf 12684894365) (lf 12684894365)) (node (lf 1126003273486450842) (lf 1135032460087623780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918370892693662) (lf 1044938479656304700) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527037) (lf 11811815472) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7084274890716363292816) (lf 878304193461829676) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325103) (lf 9150539909450900865052) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 130857722298476) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1071984262045827152) (lf 1204357)) (node (lf 6912598055) (lf 109964250431534) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 6420241643651337650206) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608430249) (lf 8191246156226359771144) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 147337511141389) (lf 3342673) (lf 147337511141389) (lf 147337511141389)) (node (lf 103365905588364) (lf 1035944475614822484) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832738445) (lf 9298276001523035996206) (lf 14832738445) (lf 14832738445)) (node (lf 7315726417) (lf 1044912086343876620) (lf 7315726417) (lf 7315726417))) (node (node (lf 12416458905) (lf 98965711314996) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 1144001176435408926) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1112473779751305228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 7305703374689027883040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282395) (lf 1144021518205829148) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 7822176177757792567324) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 15838666860) (lf 6510223393) (lf 6510223393)) (node (lf 140204578693311) (lf 8707854091473201627184) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 73733) (lf 3326245) (lf 73733) (lf 73733)) (node (lf 3825541129) (lf 1135014320561684532) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933327044768) (lf 900822191330246696) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007723) (lf 5903651734897633214476) (lf 1007723) (lf 1007723))) (node (node (lf 97317584773261) (lf 3408231) (lf 97317584773261) (lf 97317584773261)) (node (lf 1071961176731410598) (lf 1117015862219309152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 9298194943326812946490) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 9445795892225754628108) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 126453502009446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 1026915282704957484) (lf 3825639449) (lf 3825639449)) (node (lf 8265136760400524181660) (lf 1071955127001006092) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846250171) (lf 122056528871456) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 1116979578335592478) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 9150359765465805717532) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 1044956071842349148) (lf 15504007331) (lf 15504007331)) (node (lf 8658083905) (lf 140750105870396) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 3959808045) (lf 109964250579008) (lf 3959808045) (lf 3959808045)) (node (lf 7896134315035445444742) (lf 8486529186987256873000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598604) (lf 8560009903114404757516) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147990681) (lf 3449251) (lf 12147990681) (lf 12147990681)) (node (lf 97318524526761) (lf 1144040762276560998) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839052823) (lf 1135032463845720164) (lf 5839052823) (lf 5839052823)) (node (lf 8121131109) (lf 8560081968405024210970) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164998020239958042) (lf 1008913529116033048) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622825) (lf 1008922874427998292) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 1112511164489383968) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 8707854082677108604960) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954577) (lf 1026913083346157608) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 8412553052910864777244) (lf 4362592287) (lf 4362592287)) (node (lf 57731273482311) (lf 8559919828922833928200) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304358969537) (lf 122060555403356) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315365933) (lf 117661167542358) (lf 7315365933) (lf 7315365933)) (node (lf 1695949) (lf 8412670155297269645356) (lf 1695949) (lf 1695949)) (node (lf 1144045712696983726) (lf 8707709956493916209164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1035913685866692636) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 9372063005305799114848) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 891797393983979546) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719763613) (lf 878307490923020316) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 6346382606463792283672) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 13289021510) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 129754184122416) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8265006124671624741008) (lf 954857688331354156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325167) (lf 8412724189696705167388) (lf 17114325167) (lf 17114325167)) (node (lf 9076870067985174806694) (lf 8560081958509419560968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 999907975236288582) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1153052355081388112) (lf 1204359)) (node (lf 15503532199) (lf 1135014320159031342) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 9297942726354516951070) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835670185) (lf 1071931485487497224) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6346382602072256233604) (lf 3342685) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129754989961356) (lf 1135023667417153620) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465223) (lf 8265006135112823734324) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 8191345237617185357836) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 105562781081664) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 837761899331797032) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 12013633548) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 8560081971703559094304) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076311) (lf 878296495940796446) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 9150341751067296202780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 15972884590) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 8781650074967428808752) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155205) (lf 3457321) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 109964250529850) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 1008916278968844328) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 7305604284502109274124) (lf 16040943843) (lf 16040943843))) (node (node (lf 96766755176584) (lf 3309933) (lf 96766755176584) (lf 96766755176584)) (node (lf 1450033) (lf 1144037459983581280) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 9150593972437638709312) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 87971265249306) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539877081226) (lf 138548129915004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 1144008873016803372) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976408625308) (lf 1112485875318915098) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 140748226822176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293661) (lf 774711504212951080) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 7822203199355556839452) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315726437) (lf 1044957166320730163) (lf 7315726437) (lf 7315726437)) (node (lf 70926889590849) (lf 120959567364166) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740061028098481635332) (lf 3522871) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346455084) (lf 1008913531800387648) (lf 163834346455084) (lf 163834346455084)) (node (lf 128106595147913) (lf 9372062974519473537064) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 96766418878476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295670941) (lf 3219847) (lf 14295670941) (lf 14295670941)) (node (lf 97318524493969) (lf 1144052853146370172) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 8117414153830718210074) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682651) (lf 1116999920173121560) (lf 121506840682651) (lf 121506840682651)) (node (lf 4094124059) (lf 1144030863249358932) (lf 4094124059) (lf 4094124059)) (node (lf 123710025097375) (lf 135801497845808) (lf 123710025097375) (lf 123710025097375)) (node (lf 139105067049149) (lf 8781650066171335786528) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863938201) (lf 1116999921246863400) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 8486367050803601473564) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118569510) (lf 7305604282303086018568) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304224555201) (lf 140752253354076) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261243017) (lf 3260743) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315267629) (lf 125357748936804) (lf 7315267629) (lf 7315267629)) (node (lf 1679499) (lf 9371900847131911159852) (lf 1679499) (lf 1679499)) (node (lf 9372022478413690945710) (lf 120955675049996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 85771571781660) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 756691608480841758) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 806221308240166920) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 999883785980477466) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730829) (lf 954870333855924252) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 6862900449926877265948) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 1466448) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 8117459201921619902512) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3557138473) (lf 1008913530458210348) (lf 3557138473) (lf 3557138473)) (node (lf 35738221944865) (lf 9298185919634883772444) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032807) (lf 7305757404690416893960) (lf 8121032807) (lf 8121032807)) (node (lf 3227913) (lf 1153030364848586822) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 1062970465587003472) (lf 548869)) (node (lf 1315079681447624708) (lf 1116999921515298860) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 96718788228421268288241712) (lf 9298275991627431346204) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 120955406614536) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379454317793767399558) (lf 3260747) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315365933) (lf 138551888470140) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 9372080991117006307372) (lf 1794243) (lf 1794243)) (node (lf 8657952873) (lf 140746884644876) (lf 8657952873) (lf 8657952873))) (node (node (lf 1677910025) (lf 92368641548328) (lf 1677910025) (lf 1677910025)) (node (lf 11363716799950966136882) (lf 109961767157790) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846135515) (lf 16577003528) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8560280126788628873242) (lf 2023639) (lf 2023639))) (node (node (lf 2214846487) (lf 1026927927893983260) (lf 2214846487) (lf 2214846487)) (node (lf 35738221977645) (lf 8412426952121298173980) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 16577708126) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 990888681219424304) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597579) (lf 3211553) (lf 8707908159957497610334) (lf 1597579)) (node (lf 15503515783) (lf 954870335466537012) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 9372080983420424912926) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129196200) (lf 8781641045777941495816) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 148437157003270) (lf 3318163) (lf 148437157003270) (lf 148437157003270)) (node (lf 7449485359) (lf 1117010364661170262) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1026930678686318650) (lf 7449731143) (lf 7449731143)) (node (lf 13577380159482921549872) (lf 8560289126291302236172) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 50031738707987) (lf 116561319952468) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023615) (lf 810742500590780460) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 98415686582284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 8117414157129253093408) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581619609754) (lf 864777999202385950) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 103916399665325) (lf 6862963500321660567580) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668512) (lf 990900781685899334) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083965) (lf 108864268189756) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289417) (lf 1026922978950807610) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027664488512300269574) (lf 1144024267790204968) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389501029) (lf 8707556834106585333772) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 3288719401) (lf 1117018065000661092) (lf 3288719401) (lf 3288719401)) (node (lf 7852499029) (lf 9372081002112122585152) (lf 7852499029) (lf 7852499029)) (node (lf 2056371) (lf 8781370839695903424538) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 702645114081869848) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1008908580776837178) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 1044933530176258074) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 8781541979780278698016) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516209176) (lf 878304193193394216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 9297942725255005323292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611234) (lf 1071984266676387944) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8658034753) (lf 140750776959046) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 84122371432583) (lf 3309885) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094042157) (lf 1116998270033264704) (lf 4094042157) (lf 4094042157)) (node (lf 15570903176) (lf 9297969755648862617644) (lf 15570903176) (lf 15570903176)) (node (lf 8523735143) (lf 8560081960708442816524) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087519223940) (lf 3473789) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751733905) (lf 783712106733486108) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885333) (lf 9298276022413756923988) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 10335420442) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230797) (lf 878294296783290396) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 1135030261064368224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265145767599913156766) (lf 12617441340) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653501) (lf 8191201142220318539824) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123705863905425) (lf 810742500255236140) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575599) (lf 1117002669220626460) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 87970057289736) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564758855778496) (lf 129757942218856) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1161964988953313284) (lf 3211535) (lf 1071978764487606352) (lf 1161964988953313284)) (node (lf 1368103) (lf 1144021519279570988) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 900812295054360606) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659625) (lf 130851011411976) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 1008922877850550356) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 8412580084404233699374) (lf 1925259) (lf 1925259)) (node (lf 8657952817) (lf 8781541968785162420236) (lf 8657952817) (lf 8657952817))) (node (node (lf 10268893321) (lf 107213927612460) (lf 10268893321) (lf 10268893321)) (node (lf 516135) (lf 1026907586123563038) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 1062947927477813256) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 9445777885523826507802) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6375596059) (lf 1134992877333479452) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311917) (lf 6420223628153316507676) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 16577790056) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887615) (lf 1071953475720052784) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1026927929504596020) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 6862972514117985091624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255283307) (lf 8781695088973470040072) (lf 8255283307) (lf 8255283307))) (node (node (lf 1216014783430770694) (lf 3457381) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 131403519221927) (lf 1026943869671735392) (lf 131403519221927) (lf 131403519221927)) (node (lf 909391) (lf 9298113878533520130106) (lf 909391) (lf 909391)) (node (lf 1007715) (lf 8781695091172493295628) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426366930962) (lf 123158389719136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 954857688666898476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 1112511163147206668) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 108862389141536) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 1008893184392585246) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 8264916049926136627228) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 135805256138832) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808609) (lf 127555966140476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881915957384) (lf 1135009370007896122) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 127007083520135) (lf 9298113868637915480104) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788191944845590572) (lf 87970325725196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 1144039662764933220) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 1135030264822464608) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 792718202181648410) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521677) (lf 109964250251288) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 123158725263456) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 12013797408) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672121417788) (lf 1062937480238071840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677910169) (lf 963877533915988008) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 7084387479601361141788) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 630578719991365640) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304359002337) (lf 15838576720) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 368653) (lf 1144019867797536832) (lf 368653) (lf 368653)) (node (lf 876611) (lf 1026930677746794540) (lf 876611) (lf 876611)) (node (lf 140203773452463) (lf 7305757406889440149516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 3408255) (lf 2080563219) (lf 2080563219)) (node (lf 864788446912512144) (lf 963856091828633628) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8120885273) (lf 9372081014206750490710) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 129752707727386) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378013) (lf 878300893853155356) (lf 14832378013) (lf 14832378013)) (node (lf 1126004372998078618) (lf 1135033559599251558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 1112516663926652988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 120958090969136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8264866511433774596240) (lf 864785690951942188) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819325087) (lf 9298113862040845713436) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 792708306576998408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293443) (lf 140753327095916) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1153049056546455632) (lf 1335429)) (node (lf 11342766243) (lf 1026916381881040942) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 6862963501421172195358) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899593) (lf 999873890375827464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1206988891270258692) (lf 3178845) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 129754989985965) (lf 1117009265149542484) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480269) (lf 9372080992216517935150) (lf 15906480269) (lf 15906480269)) (node (lf 7315726385) (lf 1062926485121794060) (lf 7315726385) (lf 7315726385))) (node (node (lf 12416393353) (lf 107214464483380) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 774711504548495400) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 1112477078286237708) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 792721500716531744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326811) (lf 878294296917508126) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570745373) (lf 8264898035527627112476) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838113) (lf 16577822828) (lf 8657838113) (lf 8657838113)) (node (lf 140203773386943) (lf 8781641067768174051376) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106501) (lf 3375401) (lf 106501) (lf 106501)) (node (lf 7046766601) (lf 1144021519816441908) (lf 7046766601) (lf 7046766601)) (node (lf 9445602263833815416992) (lf 7822257249148155150376) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 6493947545257412608012) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773257) (lf 3424615) (lf 97317584773257) (lf 97317584773257)) (node (lf 130853696299174) (lf 1117015865977405536) (lf 130853696299174) (lf 130853696299174)) (node (lf 184724396580942) (lf 9298276008120105762874) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 9445804899425009385484) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 126456924602470) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 1035922481959714860) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344028) (lf 1071933685114978316) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 127554087092256) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793625) (lf 1134993976845107230) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 9297933718055750565916) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772442787) (lf 1112516666074136668) (lf 15772442787) (lf 15772442787)) (node (lf 70927023611969) (lf 8560181066288524214332) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 7181033517) (lf 954870336271843392) (lf 7181033517) (lf 7181033517)) (node (lf 8486430125394151096454) (lf 9150611973642008690728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598572) (lf 8707583855704349605900) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295474329) (lf 3473785) (lf 14295474329) (lf 14295474329)) (node (lf 106114751783085) (lf 1135043458626453624) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 1117019164847833190) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8707655920994969059354) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813403) (lf 1026904287253135384) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 1026937272937513044) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 1062947929088426016) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 8781641058972081029152) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123708011454623) (lf 1026927928699289640) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 9150422815860589019164) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8781280757807751200776) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358772929) (lf 127558113624156) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315234829) (lf 123158725222496) (lf 7315234829) (lf 7315234829)) (node (lf 1679555) (lf 8486457131592242069548) (lf 1679555) (lf 1679555)) (node (lf 1076488969238724782) (lf 8781496932788888633356) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429659287) (lf 125353654517827) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 1116978479159509020) (lf 417811) (lf 417811)) (node (lf 8120967193) (lf 9150621013826612281444) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 8191246166121964421146) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684861581) (lf 109961632899100) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026781) (lf 900805697581842456) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 13288529990) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 130853695766576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8265006124671490523280) (lf 954870334929666092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325151) (lf 9298167905236374257692) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 8707655911099364409352) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 1044943972181082182) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3293467) (lf 8707863122861712195676) (lf 1335431)) (node (lf 11745419427) (lf 1144021519413788718) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 900822190659158046) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117020816129425608) (lf 1152996279988125704) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7526974222789667537028) (lf 3162463) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877965025420) (lf 1008923977362178134) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 1026930678283665460) (lf 6376005711) (lf 6376005711)) (node (lf 8657903697) (lf 8560280119092047478796) (lf 8657903697) (lf 8657903697))) (node (node (lf 32437673631771) (lf 107215269789760) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466535) (lf 864783497096069160) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 9396215820) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8707655924293503942688) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592731) (lf 878297595452440606) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187765) (lf 9297915703657241051164) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 16577839214) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881518900173848766) (lf 8707908134668730171440) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 954865384912748602) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728707) (lf 1026930677478359080) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 693631313797922828) (lf 16846282987) (lf 16846282987))) (node (node (lf 96767761850508) (lf 3342701) (lf 96767761850508) (lf 96767761850508)) (node (lf 26941189365801) (lf 1144037463741677664) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9298167925027583557696) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 720660608143589402) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 138548129792067) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 864786795630952494) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 12013748250) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 891800692518862880) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293657) (lf 878296496611885096) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 7895990175650529263644) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852630117) (lf 1044957171353976926) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 122059079008326) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188963496369373188) (lf 3359035) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342130966965370924) (lf 1026926277485690944) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15570903238) (lf 7084333445201925619756) (lf 15570903238) (lf 15570903238)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999))) (node (node (lf 810733705035399300) (lf 3375485) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106114751783057) (lf 1144052856904466556) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108003719927611542) (lf 9150593983432754987092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8560136011600552755226) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537361549) (lf 1134990678310223896) (lf 10537361549) (lf 10537361549)) (node (lf 94905178124558541550665754) (lf 1008923973939626070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 1112510066051481648) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8707908125872637149216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677893777) (lf 1135014319756378152) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 693629114774667272) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956119745) (lf 127558247841886) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 126457260564582) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695939) (lf 9150593961442522431532) (lf 1695939) (lf 1695939)) (node (lf 7449976937) (lf 122055186694156) (lf 7449976937) (lf 7449976937))) (node (node (lf 14429708439) (lf 107212853870620) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 774706006990356510) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 806229004821676040) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 1044919782925271066) (lf 974951) (lf 974951))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860085) (lf 7084261378811794538524) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 974928) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 8191246178216592326704) (lf 2089087) (lf 2089087))) (node (node (lf 3020234757) (lf 1026915282369413164) (lf 3020234757) (lf 3020234757)) (node (lf 70922862567473) (lf 9371972895929856196636) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047274537) (lf 8117414143935113560072) (lf 7047274537) (lf 7047274537)) (node (lf 3326217) (lf 8560280150977884684358) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 1071977664975962192) (lf 155655)) (node (lf 1315106070263595048) (lf 1135001673426501676) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 96718788228421268288241696) (lf 9372062967922403770396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 122054918258696) (lf 8121032745) (lf 8121032745))) (node (node (lf 7379454317793767399556) (lf 3293515) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315234829) (lf 139651400097918) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 7084360467899201519662) (lf 1925315) (lf 1925315)) (node (lf 7449944145) (lf 891789697402585100) (lf 7449944145) (lf 7449944145))) (node (node (lf 2214797321) (lf 107213659177000) (lf 2214797321) (lf 2214797321)) (node (lf 12685090997) (lf 954849992085504030) (lf 12685090997) (lf 12685090997)) (node (lf 14832853147) (lf 98415418146824) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8707854079378573721626) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165847) (lf 1035935127148740636) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738221977629) (lf 9297870667660967264284) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 15570108467) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 999895880608383024) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1335443) (lf 3277089) (lf 8781713156148537688168) (lf 1335443)) (node (lf 8486285992611741450374) (lf 963877534721294388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 6862963506918730334248) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020815994978472) (lf 8560289124092278980616) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 148439304486918) (lf 3342687) (lf 148439304486918) (lf 148439304486918)) (node (lf 385063) (lf 1117010368419266646) (lf 385063) (lf 385063)) (node (lf 647239) (lf 1135017069743407162) (lf 647239) (lf 647239)) (node (lf 13577380158383141290032) (lf 8707863078881247084556) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10404224882845128286226) (lf 117657408987222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 837764098355052588) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 135799081926668) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 8560136014899087638560) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581619609750) (lf 878307491057238046) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100906021045) (lf 7084324429206577840156) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 999907980940656710) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023841377) (lf 12617121852) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 188423) (lf 3326251) (lf 188423) (lf 188423)) (node (lf 128105521160329) (lf 1026927929907249210) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106338197510) (lf 8265096200508301541416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 8781343810401557757964) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237139) (lf 3482023) (lf 1237139) (lf 1237139)) (node (lf 4362477615) (lf 1135032459752079460) (lf 4362477615) (lf 4362477615)) (node (lf 14832804051) (lf 1008922878186094676) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 6936768489915630878746) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 1116994971833925690) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 1112516661644951578) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419804) (lf 990879885126402080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357631633) (lf 878307491728326696) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 9371729701549977747484) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611234) (lf 1153049059969204328) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 14764703824) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110510650499207) (lf 3350935) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288702989) (lf 1116999922857476160) (lf 3288702989) (lf 3288702989)) (node (lf 745551) (lf 7084387488397454164012) (lf 745551) (lf 745551)) (node (lf 7449927727) (lf 8707655913298387664908) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087519273092) (lf 3539325) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 864788446912544936) (lf 837755302262030364) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167513) (lf 9372062998708729348180) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 120956614574106) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730843) (lf 774704907143184412) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 1144037460319125600) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194654) (lf 16577429564) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224522429) (lf 8707709976285125509168) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454617) (lf 878300894926897196) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 1135017067730141212) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 720650712538939400) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157563659344150720) (lf 130857453863016) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1153043558988234832) (lf 1106053)) (node (lf 3154452519) (lf 878304193596047406) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 7822176178857304195102) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835915977) (lf 140746616209416) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 147336437276676) (lf 3244369) (lf 147336437276676) (lf 147336437276676)) (node (lf 130304007577741) (lf 1026937272601968724) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478226382986) (lf 9150539919346505515054) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449747505) (lf 990868890010124300) (lf 7449747505) (lf 7449747505))) (node (node (lf 88520954929289) (lf 95667176431662) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123072213014) (lf 1116979578671136798) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 1153019920025387016) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 6936768493214165762080) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614550798358) (lf 1135014318951071772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33538661785629) (lf 6862945485923151052828) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313249) (lf 15838576691) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 8191345257408394657840) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 1035935128759353396) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545760) (lf 7822203205952626606120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 893035) (lf 9445777875628221857800) (lf 893035) (lf 893035))) (node (node (lf 88520417976457) (lf 3539301) (lf 88520417976457) (lf 88520417976457)) (node (lf 131404458762415) (lf 1026943873429831776) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972615) (lf 9371900854828492554298) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 9445777877827245113356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501148690) (lf 125353990381668) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543157) (lf 963864887921655852) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 1112516660705427468) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 10738073632) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 1008913529518686238) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 8412490002516081475612) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 129754385449040) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 129754989428796) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 1135014320964337722) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127008023044231) (lf 9371900844932887904296) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 720652911562194956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 4362477609) (lf 1117019164512288870) (lf 4362477609) (lf 4362477609)) (node (lf 5839151175) (lf 1035953272043389028) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 8117360110635189665818) (lf 2007157) (lf 2007157))) (node (node (lf 51131384602653) (lf 954870333587488792) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 125357748519012) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 10738393120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 114852675792886373586534460) (lf 8191345248612301635616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123705863954585) (lf 1008898684836642856) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 900822190524940316) (lf 4362592315) (lf 4362592315)) (node (lf 134156258181349) (lf 8117197971152999383048) (lf 134156258181349) (lf 134156258181349)) (node (lf 141304359002305) (lf 15972810832) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110510650499205) (lf 3473729) (lf 110510650499205) (lf 110510650499205)) (node (lf 892973) (lf 1144021520621748288) (lf 892973) (lf 892973)) (node (lf 876635) (lf 1135017068803883052) (lf 876635) (lf 876635)) (node (lf 140203773255855) (lf 8117414146134136815628) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 864788446778294416) (lf 1008892088102420508) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120967253) (lf 9298185957018279116896) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 130852219371546) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638221) (lf 837755301926486044) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 1135043455203901560) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1062952878165819452) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 122057602613296) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8265006124671624773784) (lf 878307491996762156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325179) (lf 8265105201110486532124) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 8117360100739585015816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 140753461313646) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1071986461069115472) (lf 1597573)) (node (lf 11745435815) (lf 1035935128356700206) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 900814494077648926) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899561) (lf 1044909887320621064) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293082253) (lf 3195229) (lf 95118293082253) (lf 95118293082253)) (node (lf 129754184654988) (lf 1117009268907638868) (lf 129754184654988) (lf 129754184654988)) (node (lf 129757137707148) (lf 7084387492795500675124) (lf 129757137707148) (lf 129757137707148)) (node (lf 8657936465) (lf 1071933684510752780) (lf 8657936465) (lf 8657936465))) (node (node (lf 101715631349897) (lf 102264246198330) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515671) (lf 783718703803252776) (lf 1515671) (lf 1515671)) (node (lf 53332555816989) (lf 846775145632071692) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 8117360113933724549152) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326807) (lf 774706006654812190) (lf 122606352326807) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 8412471988117571960860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010214945) (lf 15972810803) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106334) (lf 8560289146082511536176) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3408169) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 878307492936286266) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 9297996775047603634216) (lf 1597507) (lf 1597507)) (node (lf 15906726115) (lf 6936669403027247153164) (lf 15906726115) (lf 15906726115))) (node (node (lf 792721505079361672) (lf 3539303) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130854635831471) (lf 1135030260728823904) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430150867) (lf 9372080998813587701818) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 6493974574551758274586) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 136349106659448) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 1116987275252531244) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 1112519959240359948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9372081034554964132026) (lf 129753110380576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 1135014319085289502) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 9371720694350722990108) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 1062970470351863900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658067577) (lf 8560280145480326545468) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 891803995751907463) (lf 3408183) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 7181131821) (lf 963877535526600768) (lf 7181131821) (lf 7181131821)) (node (lf 8486466154191170060422) (lf 9150620980841263448104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1067481769849749676) (lf 8781370831999322030092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12147957893) (lf 3539321) (lf 12147957893) (lf 12147957893)) (node (lf 97318524526737) (lf 1144050654123114616) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976533143) (lf 8265105231896812109908) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8781442897289941483546) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223397517) (lf 1026927927625547800) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 1035944472192270420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 12013928496) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 9445723845626832846880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223381137) (lf 1035935127954047016) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341807) (lf 9297996768450533867548) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 6493947543058389352456) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304224751841) (lf 129757136912476) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094042157) (lf 123158725681248) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 9150539918246993887276) (lf 1794253) (lf 1794253)) (node (lf 1144045712696787118) (lf 108861046964236) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671546515) (lf 83572548526104) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1134992877669023772) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 9298276032309361573990) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8560181047596826542106) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345229) (lf 109964250284060) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311931) (lf 7896161310237346398232) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 16577511494) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513899808129212) (lf 140749300564016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15235080355) (lf 1008900883859898412) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 8781442887394336833544) (lf 7047274597) (lf 7047274597)) (node (lf 3178761) (lf 1062958370958999622) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 9445732885811436437596) (lf 1597575)) (node (lf 15503515811) (lf 878304193998700596) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 9150539910550412492830) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117020816129425576) (lf 8191345235418162102280) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7527046280383705464964) (lf 3211615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1026938372113596502) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9298167918430513791028) (lf 7449747535) (lf 7449747535)) (node (lf 8657903665) (lf 8707854071681992327180) (lf 8657903665) (lf 8657903665))) (node (node (lf 32437539397651) (lf 13422952587) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466519) (lf 109962438246440) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 16577036300) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8781442900588476366880) (lf 8523849851) (lf 8523849851))) (node (node (lf 855771900802187414) (lf 837756401438113822) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187757) (lf 9371702679952213475356) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474209) (lf 17181335680) (lf 141302345474209) (lf 141302345474209)) (node (lf 9408965512754617893054) (lf 8781695110963702595632) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 954870335869190202) (lf 128104447402121) (lf 128104447402121)) (node (lf 1859779) (lf 1035937876733116456) (lf 1859779) (lf 1859779)) (node (lf 1126030764565946594) (lf 8117261023746805940236) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 96767761850504) (lf 3285391) (lf 96767761850504) (lf 96767761850504)) (node (lf 35737416622125) (lf 1035953267949748324) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 9371954901322555981888) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 8117288053041151606810) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 138551552508028) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 864790094165835828) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 98416626106394) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 8117459193125526880288) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756950164884652056) (lf 783718703467708456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905906333) (lf 8412499009715336232988) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418583777378) (lf 1044957167327445086) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 8658067521) (lf 127556637229126) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1188972292462395396) (lf 3391803) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 163834346553388) (lf 1026927930309902400) (lf 163834346553388) (lf 163834346553388)) (node (lf 13490503816) (lf 900815594528817196) (lf 13490503816) (lf 13490503816)) (node (lf 7449960551) (lf 792710505600253964) (lf 7449960551) (lf 7449960551))) (node (node (lf 954848893111255172) (lf 3391869) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751766697) (lf 711654512695427100) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553853078) (lf 9298185950421209350228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 8707709964190497603610) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684861595) (lf 1135014318682636312) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559963) (lf 1144031962760986710) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 1112518862144634928) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 9445777888822361391136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863938193) (lf 1144021519011135528) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341871) (lf 954873082634993692) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 8117261021547782684680) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410592) (lf 129757271130206) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 7379382255801213173892) (lf 3162443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 136352864755832) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 9298167914032467279916) (lf 1794255) (lf 1794255)) (node (lf 8657952877) (lf 127552744914956) (lf 8657952877) (lf 8657952877))) (node (node (lf 14429642887) (lf 86871083409438) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 783713206245113886) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 806232303356608520) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 1062934181703188506) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1008892087766876188) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 900806797361922076) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 2023504) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 8560181059691454447664) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6778363945) (lf 1026927928967725100) (lf 6778363945) (lf 6778363945)) (node (lf 70922862567457) (lf 9150620974244193681436) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 8560136001704948105224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p35242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x249a890c089035602f40dc8739091611ec47d91158a6e445a83cc0250046004400c848301ea41e2874c1b9011206ac05e892b0e72122c23d8531124614642c98f8487c306e404481ab017a24ac48d87c121d643a40de81bb11ee445447d41b9835602240dc83e12231446e329829687c3122c1f081ab223610cc1f483251eee1ce423d8089224204f488b8539099202f438b89370f462502890c3e1035610c42d3808902f202f447d511b87c23ddc1a7834d0356446c8878089017a24dc47b87a31282155488fc4ed124d446e88d9100a18f0f9486343e1837206ac04483e12231445e0458089222e38d40a68ece87c31f743ea87a1223606ac0458089017a44044a089370312443c37d83e10e3e1b442cc878311d223b447588e111ba217c88f817d216223ec48b838306bb0bcc08e835ca23f0dbc3a587490c9224241d9839f11f6245c0a1911d85e60d7288dc1b90356022c04481a10aae446c05e892712360f9c3ee819f126e03cc27688f6a23706ac0dc80890dc6446605e891aa1ff022c3d4c3170626067a371c08b21fd06e60d5808903723ddc3d486e3218a02f44a046e38dc64402886c3cf07aa267c3f989b883731e84371910d0356022c04480bd220243140d0853d12821bec38f911907aa1e0c47b88e903720ce447588fb10d205f41b78404a233250438f86fb011606ac0d0853d011203cc0cf83cd07da245c88a878305e60ddc47d88ed11c2217c1ae9117827e050c7305115811603cc0cf83cd034214f44a091050df61c7c3c18869222723ac47446e3a21a0fdc0d5808b011205fc1e991130f4202f487390cd02fa0dbc06980d51226248c19786e305e242a42025113a21a06ac2d3510da21a16643df8f76a21b4434888d10f220306ac0449100a21f022c0c481811da144360d5808b011243140d08599017a3ddc3d48940a21713fc0c68128a2130784218510783ba10c2882c08b01e6034c0cf891307da0f9c48b902f1235440e04480baa20302f447f50ff87ce10cc18b819ea1fb41243ff507d8c3641f287dc4f511ed43e607e90f7896e137287ac089017943ce1f882b1064e067a878c8791196203a877c4a70096024c876d04f014d21c6438887311cd43ae0d5808b004a008c0088019090643a40d0856107ea067c83c892b037a23da874c8ff036e24aa873c8ff036623da428c8d310a12176475885c92bb2adc0de895ca1cb085c15883130495438e1f882b0a1c314b4866c8fb219a23fa86fc5ab0b7d437604583a713b1436e37880e4a1b3246c49b87af1281435610d85f0909f0f9486a47f18fe2213c17850d78b821b320d2c1a505e1429637f83532149435610b82d90561434e35186990d1a405a868c6ff21492b5e56b87b1156542fe10b82b094cb0fcc33a4a5994b2299255dc7c3217d29b606c853294b32964536485392fe1ee44c647f387de2aea182c7f310a50bc61788304a19f1c043928796a19b06bc48d50a38a5a078404580892145432e47588cca19342ec11c483b918e20ea863c433062a0ac2862c08b0aba068255dc08b05f21cc41b64a6d94da1f1c55d50c390da234646988d0a1831bb43ba50bf8f562aea52cc7ad0f5e2962858c08b05f242c285ec7250ee542ee41d88c711a9069685388ce8343068419181a4a1731b043b8509987ea426285bc6f10ee942d63f98870a1673c1474e813f1ea142c61f18364a133022c07e9098a15f1bfc37390ab062a1c52856c6ff0dd60d2438a50ab8b5e17c2854c86b214f238442748558e621e6a3fac7f510aa0c3a41cc8d3107122c647588b0a14b1b9438a48c5918e2312851c3b702f94286362832ca13f0ebc071509d90d2100a84dc7250ee20a343ba50998ac206a284bc2f90e021cc436649e593ca07fc0fd8a2a93cb27f410089e4a12b0bdc1855093811241de136826f1ccd0ade3928798856b0ad419082b68ef7141c09a47778ef61acc3bb49d985f21cac1b549cf8dfe1b9c83d49cb85f20d922e7c9cf13b213bc4e545c98dfe41da21ac5c90d6a173a218c435062610c2848c3130642093a847c6f30b8942363ea83e90f35422e0b49089811200ec04e5087823206641965085869a073408c4425884a10541965083864210b2840c493007605dc04e44558876115283fc6ff20fb0d4c38d4a6595ae2acc3da8a6484a31acc36184ca81e30d4417e80f120790936126831504a141ee1a98718a0f303cc0788565091600b283bc3550e312dde27484ef16ed41d63738712907f236441f5073868610ba838c805113322fc44c506f843e087433a4845806608d402f47ef8fde2112836c11101b920c64528830a0d71424366484191b62102834c2a50151419e0549045a08a2102832c50d091d20be01a882f0121418e1179061808a017a82fc6310546096a82ec6e50e2d007600e8015048a020282dc34d086521d646c8874a0b320b446d87f8a0af20fc46c87fea0ab012c054504187ea1c94820505381524146234825aa09f1ffc826c8d91015412e087832ca093236440b50479032411646d880c905f082440188cb105d410e28c86db0e954106380855d0f9a1e6a81fc4b30cf140f6381821b065940ee1a681e3023140e6380866d206f088c2f94c578bee180c62b5035843617ba819c21b0c26112c2f8503181ea136a11ec243047a0cb2817c32f06e21012816c5ab0bb1) (ReplayFast.packedGroup 6 0xda2894c6cd222e10fc24748b591a622d2893c16d03dd449601d815d01920392891c0f307e2067a890c35b1bb91fee0a08e3c80c7225c446406191961fec031800100c142060449080a10b03cc84250f98e0a43e288fc21705650d9e17c8366902f205c46c8822a22b140488a48e98a0223a288cc8931057219c41550f78e0a43da88bc63d0c761b3288ac1770a6d44461fd81c0a21f210c40d812aa20b26e419687110fcd44061a1842a9ff33ffc7fc84a91fe53ffe24f849d1ffd43ee014848e8ec316743b047958f2a15a2879c2a1164543a63c58676a1cf1b943bc50e18e560d9a86cc43f0d9943361a6842a8aeb15d4291509f88d2427a45cc83f1171432e088807e9013219c40450a3828a024a413c8bf104d225e46d889689bb1c1426e509f86b6097282ec5010f16417283ec50120bb16642b4501f8dde1dca807c14f0a45402604580c90ef540060b8809c9ecb00c40484f638e0a1c042b64f0f8e0a1c042b14ed188f211cc763c5e30ce91c3e38786cc950700c402f4a69a13e037a40dc8bf103529662c98e4c948316142c98f308ec31e2c2b447558eaa1d8436649e988f211cc2f186709373105c213832c936b0bf417d802c935716142c98f4e932316447ed484d914a21324b7c96f132215e42c2901e932325bc8048571201d25be2bd85910b0e40024b0c0210026125405148bb848e0454041456b914a22ea2b3c56b08fe159a4a2c481091215924a0c0f909b5215638083ef10a91e6e380879a86170be41d2830a924f1c7c37d87a50cd21e020eac08b05f20752489c0a711d70174405c80b11b21fda474c59b0a6d222601f88538122200446d87f900b91b8e44484708837024425a83659012219c44941d587da0d920dcc48b08f602240dc81d503d2077429b841b0dc6214c4748149028e3962474ce61028a3d8a429c08b0112244a371c41b216206e40ea81d103c607740f4897f128a25bc3718f7710a61f4c27a898890a725844bf848b0116120c2b489910a863d941ad8ed08dc726343d08941124e0d3c1f4842c883706e40ea81e903ba078c00880210842106c7bb86e310a6262438b86e901bd1c5e37f87168dc71b8c0dc84211eee11ec0ea81e90916077429b81d103c623a42c3808b011200440108e611d9e03741d6826d13d204744cb48e98116022400880211356290408e8e3501ba0eb413689f68dc706e40ea81dd03c626d20eac1b9127623ac0f081e703aa1b8c47f88fb011602240088021136a245c08e8e3501ba0eb447449b5802200844da48eb927623ac7bb87bd125526d61ce80dc934b1bfc83e49679006017c4aec8cb0ff5250642989888e371bfc38d49139d8e38d40a88ece872b0e544b7838112cd0e561c1839513d123ae0dc84212162022449d89170dc6244c0e488eb0702246e149890891d723fc21086e30916022c2418ec711d6063449b8f650fa615a2489c92b1276122c23d853711f614741c18f6291d71084371892b2162245c08e88fb03b243ea371d0b1122e022c0f081d511f623fc1c1811d1d8d06e624684830dc643d447581b9056a0f9447bc2b1044619c20dcc0b7091a120c33b81b891d71fcc86288eb11fd1b8e04480bd016e022c75b86e3031a3c640dd87f311d702dc0458eb70112392448b835b023a3c3c47d83b311d309b448446e3816e022c47f81a10dc626940dd878b0373243c1558f1e816f06e4474893b11d602dc0d583b7122610c2475c8eb11d202dc0d5891b11ee244e48980b703561f3c0dd91109237244c0dc848b08f644544c6491391d206e449d88eb11d202dc0d587db11ef1b8c47f48eb91d202dc0dc81ab0022008488788f711d606c488b893b1256166429484310762039247bd10f11d202dc0dc88f7035606ec49d83b70f9e10c247bc8e9016e06e4851893a91d723ec474c1ab21e906ee24584830ad243a42b140b7837206ac47581bb016e25721f0d0cb11d106ee1f081ab122643fc47589b5011202f40d5808b09160684241856301fa067c1f683cd0a7a24ac48d8941122e06ec0de86fb0e4623ec47b878311e642d488249b58f4226cc52c48eb8356022405e81b9127623ac489808b035606842ab90ff07c226d47bb87d7126e447c47b49b58f4243644d9c6ff20b923ae1f08941122606ac04580f3033e0fb448b87230df606e449d83cd064a068429e89b31eee1e0c2cc88e9222e23ac47d8869220926ce3d090eb21b1269604590f292270f840dc8913134a26cc8708a6893673ddc0dc81ab0916120c4d9910f0ada26d487a8940936b06ac3d790f50e0a439c49b90eb127526ce0d589b9136a1ebc4d986ff21d62a0a4d2c9131eee0f8424584830ad2443c4d589a50f6a26e2489c3e10916120c48985692221244e0d58089223244843d081b90356022c04480bd22224404866893b0b320f4c0be83ab0fae0354069836f122e24dc491891306761b5481790a9a1520bc2890c1ab1507022405e90e692bb257453443e1837206ac04483e1218a02f449d87cd21c102de49d80b715050f860d58089017a0f82870c1ab011202f487085a6a1d70d5482e40b7811201dc05b50e981160f9c07e819e924f25fc3d3899087c343ac48d41b9837206ac04480bd12560f84874892711ed43a689080d521d144460d5808b03424442493c089035602f404581b522020f9c0cf80fd09d6)) (q (ReplayFast.packedGroup 6 0xd40475223868e0462910c10722fd238625888e0a43f00ec05150538542414a90ec037015e027290dc63522c9486624a80b3051e028290bc5e708ad47de37591f6a42b14dc0c988a8810f02d4043521389560634055521181ba1bdc06f520f8b3e14da906c8010121482e31c86370d99482606e80df240f1bdc84a5205888e0a7c2e88674a40721048ca520189a211128ffc26d232b18c48ca51fd9ff21b3431c848ea3f718c443f51f98c6a3b1a8f4c4ab23d147de1a4871681cf111c878905481c3039c00980e0a3eb09e4117913b9eca44ec54151f384ce02428f8c26d012147be28786cca3db124432991398ed21d5c7fc91390d9947ae1f588a8a3d3063405351e784da3d943ff904d22d9479646d87fea3c7090403e51e18eba1b328efc4910ec6194a8eec8d9101a200404951db8ffe02528ecc5d1088d1e7e1f787310f3d435e2e190d6a0a34144897516d895a45b28ebd05704b5475625b84daa3a702bc04f51d18c6a195a8e7c4fd0259412e27c8520822f045c82551cd89ae04028d8c4f923612026404808ea39721d422351c9822201f28e3c549114621ea8e2c6ef0ee9470e43a87f693d31e2c4f4519d8ec21e2c8ce40fb8f16158a07bc32d01ee03ec01651c1a09a029a8dfc81b1022029a8dec0ad2377411412d51b9852a028a8dbc01b00fd46d601f91aaa36702bc84551b18ae21482832c4b320c946be028802ca35b12243b051ab84f60a848d4880d015146a6420862f0542096a8d3c347212946963fb8875088946868d0825aa347454c03e51a1908e1b8a8cfc169013546762448670a33700d404841f3885202d40f9519982aa45ea8cbc0b5048a0bb28cac2ab04b5464e33d85670ba246462668448a31f13f4095518d88520bb2430c86111e5462e2378522a10f055484351898a1a1d828c3c78b0fc5460e82484fd230604a28c2c30f11dd460e0058856a3031754223517f807e01728bec35904bd45ee0648134a2b7104c8ad51798062023a898c111226145de26888dea2eb18bc42b4ec789623b1a8b9c03f014d044e0858113065945c62588452a2df179430f516d807e45ae15580a8a25f00fc05450e190e21d2a843c0c901bd41762f28226a05f0a84055425d8c5e0a8412e502d8e620fbc1b34fff854a415275ec18d22162dde00380a691c3178c22a42418476090419648df8096111246dd04d11b30a8482a48d3854202a2465c2f9225d23260799086917700e445d476189661d823cac4b30f29231e1319076915b13d45bb47838dfa40b22edc6fd0bb5176637e85d88e171be438546fb8df61e0a3c0c6fb0f01112621c8448888710e422144478872111a222c439088922ae1e7902e91530be487048a59d7a126c7ff487389664172430c87310c120f6439883c903f21cc40f430f91a60c3a433c8d31155211e43388469067219c419481590ce205243fc8db10fd003646d800c905b236c416489d918e22b2443c8e111bd221647088a890bf238442f4865914a219243cc8cb10f1215e46c88568fd323643f4488391b22272357c8c90d5d11c644284709103220c238487f910211c242cc88708e1215e43f8470861f216418747eb90ae0c3a006c7eb00191fb63f6800c8fd31fa4006516981160682886c157013a11dc09a5055894e4152875c6ff21d5249e1ef8926a1ab1c0c86a4941897a250215bc701056d42be30490aea1571c0c855508d8e0242323bdc08b0ef541d637f9074a0f71bfc83d4137811604da099c08b026504e604581388277022c09d445988761162228c43b08a11e5e380879686db0be41b6436b85f20daa3cfc7010f3d1e663808798826b022c09a44c1887a1302050c0890141028e04480a28137022404d47198dfe1c6238ac6ff0e291c4e37f87128f3b1c043ce45f18e0617c281bc703206d17ce38185f28bdb1c0c2f650358e0640d22f7c7030bdd115e21d845688a710ec22945b7887e16da0fcc2fb03f140ce3829032813f022404f409d81120272818c7052061136638284d889c31c1427044db8e0a136a26fc70509bd273e1e9910c917f185c4e748a3917e228a8b3c5df0d994596258848e9ff314147fc5163848208ec0c98191065945862688471088a220446d8876a2bf11cc23f8532a2bb05b408881f4a29f04448a7515b8846454a8acc7f9101a0174053810302fe07b28a9c04d22a5455e13a8090a2ab104c15782eca29b02bc8a65153809e0cb28a7d14f01bd400604480b3092640028a8c4b30a02166c2b2514f803601f28a6c089092605c401b809c8ffb219c3fe4087848a0216042800f010d452e3768772a2931d142915147808a44b28a2c6ed0ef1450e1a680dca2830d1406e4ff98a061b3275ecff9094612948064247848e0cb23fdcebd02961fea75ece4f028a3af289fc7ef1039216e187887310b5439e3f190e70fc9206646d8818a27b44f40a4814f1d7944f67a381411df13c9631386250b5e17ca75cc70d0fcd39be75c8e4b1c6e050c7374eb99d7204fc0a68eda9d733c940a38eb8a2771fe4400c8db100144e621e848ea26f3ea439d8fb2a26b13c42924f039e063a6c0a48e409e0705140a88f02a2671cbc3cd5131807201f2897d0e10a6d44b6083805c9d7f3afc0a58141029e38fa75fcebf02a205247194ebf9ca2051475f42c3937a27bc16189e2a257025c48e436985f2) (q (ReplayFast.packedGroup 6 0x13e48a453478b2212d246fc875209a012c46f80a7099a4d1a9cbc045088d4e5614080909013148c404889aa1fb43f404753938eca19529c8c03126f9485e02a9216a467014c919538f9d7a1ffa9c6c0b108bd010e02187f4802b009c00a80e2a717209440093898506024a9c3c09705314e1644884b4a2cb10ec8b25383869a10ba9c0c0f509b9446619183130231070e88c81c2a1f743ec09c537f806e02729bec03f09424b86970805ca6f7223c25a4853807e00c4429537995ea13bc5775377907e09629bac2e308614dce24d93718b2612d29b4c58109694d4e25388de80c3018440152a9831a45ca64bc2830121318629486ef0ee12e9e249817b01450e3e26e92a909b50e2e1c5838f06fe325a5d1cc6118c62e8c1b88ba698c731841ba837b18c530fe9a98c410bf630fa8e0c03f2382017a7b3c49d1ce715e425a4c6585ee39cc7b38c6507062e8a633c5e3056219d2630cba518c20e1c6334f679ce60df41bd8bb49ce70be417b8c6b18c20e4c5d243c585f20bdc1e24e599cb24da47394e599cce09d41398e589ccf3d9c7334eb98ebe3ae29b7c4a1015123ae250803f11d602a29b6c17326d71d9c29a43c582e610843b383c4a6d30a047b353678b7639fa75ed049209a12ac75e53658b823fe29b1c5e908b13d9e13c82831ecd39ce13d82771ce54d863af86f30a694d7e38f93130e96221c476535d894202aa9adc18d1f914d6624484770ca549f636b927ca6af2344461535590ba23729a9c6070bfa33529a8c48908fe4d3e38187010ce14d36019910b807e017a823c05308a933ae242848b063e015c4da4cdd8c1e1c6266cd0472215335e66b84eb09ce337266bccd909e233aa456c4f3115a13b466b534ba696180c3038cd0a69731043008c3ca1db00fc8765349911a22f29a3c17f0ac94d165bb8128a687051c27e8128a68313e424e887e8a77012c22345358a6a11dc29d533f8b0a12d2992c801209a4c94047507b806e41ea99ec8950a454cee3bf854aa6730d441275337883a0baa99ac15b0ef54cce08b91e28847044401c8413083a108c9049153018e478a998c49521114cbe08a830701b94cb613a932b812220044469329894212d28f1c0b523c54c9e403881301224c9600080a6a64718bc12f526f808a111283dc49524dd196e30d907a8cab195423c865aa6431c942aa908ca63f143409b47298aaa42343619030843b00b44da821d06591c9e3938729091d4c761ef8780a637116c02888e0a633124c0b88532a62f1c943e68770a62b1c8c88e53138e3e1e02988cf310e763cda987c3d3080d4c3631a8658a6171c943cd457589f215d2984c18d09fe4a7c053530781660282982c5010966123a981c03522ad4c0614385bb105d4bfe9619054a07f1e2c81f52fd88fe19ea41bc85f106d4ac60a692b111794bee260920aa4ef49dc8bd52f9891214ca97bc70b2186101297ac59901f54bce01d817701454bc62c9803325d3128425a92e9111d4bbe28692ed82ba45ea975c59325c244b21b2d2e706ca22f2974c95d24414b9e01892e5829a023a971c49b0b2612d4447803312ba451a966c03125994b8695d84b4a5bf05c490c52dd8a0e04e207dc4b301f547068e087f6a2fb2104317827510fe13dc8be813882432104400862f04ea21fc049812104bd4b6e25a92d9911a20048f852d782aa06548bd52d5894200c496591f0a5a71bfc30f52d18ec6167c29b84890ca54b3e0bf8872a59b0244965c8012596223425a52cb808a1ffc401887512ba01742758444a5931634963c181258b128495f84b4a587205444952c18166422a95fc88b209a45ca95ec181014d22f62c684b4906720cc45e52bb8ffa224a95cc26d105d4ade3fc87f7105a21d410485f7088d4ad640387ff106221d422385fd0bee0822959c879111d4ac61b2808ea55f13f443f52ada09a2122955c5e706594aa62578454a54f413494852a58a1a069a951c7ef10260292950c6350ced4a7e40a86e2a53b1bd484a529b818e0cb21b4c72b06d1416682c8208a53300cc8d251fb894a47ea94bc5af0d994a562d8821d03f14a4e1288366a523012c25380a6910321e4440528f84520ba2946c1a7062e03cc904528b8afa0624255804b09a215244539289902a48c291dc10724754a1e317887ea50b1e2c3385283854a02aa940c62f04b548a609c9229026941a62569068a4ff124c0b2809ca4fb0cd4385527b8556415293cc5370a661bbc39386cc87df1cc41f78798a4ef0fb409c5275855649ce8339194a4e3221c3a4526f816249b6147809ea47306242bb9238a4d7205444d5269a32a411482a526789c61112932c18122e548ee01f923aa4c7087c2d981f8a4c303f426f4247847e091a92fc4a910ad4976263920aa4b7139c0df5259897a1372825c5772095495e0b09255819204e28d2d147008a128c26891a4a4a7123c09c873306cd49463fc880122f1493e06584d5098149360c184ff0251492e318825aa30312948c05249a05a15b2923c4fd030246fc0945245822a454a921c7f5106a08e2920c78b0b4d48fe82280aaa43710ec90d523d82fe029a91dc1890afa48e69189237837e48d64138810a4670154196523189560624053522f8096129c0c0813f209f029c827808ea45b12443b484c90a7148ae31a906581164192914c3ed1151489e11a9060a44b) (ReplayFast.packedGroup 6 0x1044fe83730d522ab40db83cf14560cbc3d081ab080e21b442882f10d9e1b5c4f28ac313a6196c53c41b78d5228ac02089fd284a1e8438d81b7037a26c437d89548e37503c4fe46fb865e0dcc1e7892f011645a487f853d224650540798a1500b201d40cf82bf13a60fd4455820f0e362b2a354c04113fa0dcc1e783f706b250943d0892f01161aa44e9833705921014434886b10ba444c44386fb155a2b5c4d88e3322d214f49f78acb21320fd454f819f09d641e44aa4e3385ee123401181cb038e255427a84f109d62b0c53c8a8f153e1bfc1a486eb27ce337425b83c70b6e1d5256bcaad06e60f3c1fb8e331c96260c0eb8ad712aa4f9c821c4f51585392e0bf8aad027a04740f79315223a2b2c39080d9158e2a3c3e5940a9c672ab40db8373011602247258ad71306047471982871d852b5e55683730f420ef456387212086431237dc373079e1e8437d88f5136204744c181df15ae2b1c390864928221d2426290c581b62a3a47ac1d3218a45a49fb8aca8df74c5437d911c8d53010435489fd125e440c16d87ed84a6285237dcacb0e421f3456346a9925e01e453c4041a84a022414d892f284a1beca11941b10d221741e7886d10a22344a178ac70e424474435888705e61e84a1882bb05c20b5c4e98a15066e083ca198ac30fa22ab48218a8f0dd201042fa93e9018b50b451540419072214413088f5047200cca1a86a90dba0c3c020820b018a20c43f654358e9614744c183b905e228aaa19c6d10c0e1c2aa18c089052d50be3d080890f962b0ca1483bb145649f430389d305c20a5aa14c0890535508e1bb837106ea2b1c51589830f9a1f2c0698aad28462b0aa0dc3cf0f420224a1582968df70f3c3d0892f01122b2ca0388ed11e6429c85a86fb2836260c1ba942b0179506e1e794250f4224bc044941b155a50a4563837728560a641dc8a2b065e50b636e82f0a8570aec1708405066e274aa14c3bf0a5a50aaa0dc3f7284a02242b787e3077e0a6a37dc92f0f422b2ca0388f3216a23b442f83f72836260c0ef8aad0fc60efc37d541b83560f3c1ba941aa84b1e84497848d08f6022c32986570eca27643b18a45284a2b0ca0e87cb0fae29745658aad079e50ac0d586fb13060dd4a0388ed11e6217c85a941ba62a101c08e83391362072c4aa54078e460f3ca038781142a197416b82b48df706ac04589d9148a1c8c1e7892f03ae071c4aa89b10672150c37d88f3216a506c20354258116123423d86530eca276452287630cae1e84497942914ba50aca16898303be075ca12542da85606ac1e7833b06ea101c436886910a2234442e942d223a1aac178870b1456181c9ee89d2a85b24bc08e89b103a6072ca12542b811602240be898306ea39baa14c48d08f6194c32b892f01120b8c3ed80bd155a24bc0f19422a84f07a40f19425955a508e27a8954a8430d0ca0fc6f1212950763ec834f1365506e1b88a2b27ce2b0c1b883751456260c06980db283325542798a8ea82b43fca0a5417871229149fe8ac6a82b03cc08c541384a627f2a08c6490f7e1d32725c0891c9609d4794471b90da21a4428883922260bc411c93ef0dae17d43d0871b1585503e1368089281b09bc72a51238116448aa05c4ef158550268899312a80f19a43d987232639501642882f0a7c3022c9f054038e3e1bea849c08921260a5c4fe440b8f7e102aa00c3eb0ced426e372909aa7ff065c0cc91e2a1db12848769178a7fb022c1d489d8a7f7444c3c053f991e602f485a82bb08094fde29e93eea7eb1d2c9f9c887119d48fe256923f23294fc63b38536a7df1c8c37d4ad7811602241de93ee95772aec56b53ef8a5a05f2928c031007e494402f53ed8dd64fa29f5c3e7085d41463ff904d100e1fbc82853e986921c629f3c3490dd642529f2c4a724094f76246847b01120d1414d90950dea1bc43294ab7873a42c2545d3dd156e147c54553e38eca19629f0c3eb13954f7e3b78658a3bb099c8ee53dda7ba146c28e8a98a7bb25e428c898ca7b710ec21e9380a7b324b4495802ca7af1f2c4d953d58dd217229e9c78f033215a29d9d3b30a914f4640a88a6a79f0ecc21853cd91be222a9e5d2ef1fbd09f67d7827d1d014f260b280a2a78f00d48f9476d8eda1b32021c68f1fd501060208042a78b14dc299848f0eda1d6c26390d8a787057484452a989564aa288bc6cd222e10fc98248cb85424e9a3f8c8cb027111b61fe846c8fd71fac37087f0a783014404053bf91164ef6826927aa303012c8c0406380c6148a0c2c4870059011e0238185014d4eee0bf810303dd4ee68408fd6a76f3a041388faea33303248cc850f0ef6484426580dea44f00cc91353b580a211529d9c8a7102a029a9d8c26b1f5d4ebe27e818102554eb601a91f0a2d71fdc826916aa0c3011483091c3230111b639f839888d705ac0fa412d88d6002c236812d06b620743f7825ea75705bc145809a825b0d6c0a4812ca753124c0b2937ea74f06040e088251046206482680ab014a119c0038128819b03340c88134a74b053c88853a3818e043407153a1893e12747f0539f85e60f6442d50fb811614441b090fa91bf129c46f52e98b264ba29cec63509224c14899848ea40b012c8268875240a02a29cdc62f04e60d6c42c87ef26454a268bb804b251221f29ccc4fd028604a28a4c14f0aee)))) (q (q (ReplayFast.packedGroup 6 0x43aa87bc0f521ed250638289408903120432c52cd8ffe47c295fc76f09220a3432c528f8c62097a92fc8bb0e2d489624893dea40302d420e82eea3d7141c8b241cf839e4cd28c8c88d22d3164c994515989f215228a7c6690a9544b6261911aa2474844265511b807204448434a6594ca19c2883c193082607c2881c5af0c1a40d287fc5010b3614ca87ac801233540260b09008a1bb126c9cb50d982b20d7c0c98132a197065428681590269431e148809ea18b15f426884a30a9142c601c90caa12717448c88564a0f30d5438b5043911a3afa815c039229d3afe250933e9cdf20049124e59895e123a725c4a1269138de01f91589c6703440164c61893a15cc25a4ad7893a4da2565c03f24612b1e27c8522958710f486c4abf89364b3255bc29f251d2ab611a9300953f10e427c84a310ad2a3e019912c94f3143496b4a5d893629164ae888f267d28ae82688d2942b011433749fd91324e124f2c4a1257e22f24aac22f04c600fc019895493a70624255857709f24eca4e7c0c9027526c625088bc930712ac053495580be24be3fb904d0ff2210482948f7896e136247ac4f924bd19e60e6938287530ea48f546738cf2120433948f3892a028a3cec0c9026519be2519200878f1e7442a83e9078d19ae335866f091d1d2e390874a90df1b6439086450e9121ae045808910a33afc73747ed8426199c3c1471b8916120c0dd81cd0ad11bee19f870a880f0fc415c42db891a120c0eac8f70569031607e81a8808303144fe8041091a11ec04481d50cae09b41378eb283ab0314246847b0cae075456180410f8a1edc3e187ab14ba2b1c5568acb26421c9454f8c6109ca2a3a0eac0c5008247dc0ea8ac713660d4c37d41d588f61234062865703aa27f4020892f09061924203871b13a60b9416d861114ba285455f86750f7e199c815471b818a01048fb89e4880f031402091f720fe1bea0eac0c5091a11ec32b84071586075452e80c513fa0104497871b156e2914a1390c70fd91c6e2038ac303aa2974020892f0e362854a1390c68e37022406289fd1cb2075452e892f0e360edc87a80110042078c06e471b83aa297484980c513fa0af44e9834b1456022472c836f080e2b0c020892f01161c6c1d083e306da10cc38e81e910dd1c6e06289fd04a62912203c1d514ba03144fe8041125e0224a0e834f23ee06e438b86b31cb2101c04590c707ca07741b683c883ab03144fe82cd212503160628089052e0754246847b0ca5075638d8a5d10a22b0c19d80c5008224bc04493fd148a075414983bb14561f1436b8f77058e285410b90e5056217d41f9870b15962334889940690a303140208011004247dc428886b21d60efc06e486b818a123423d80892235214604482928e370314020848d08f60224435871b158650741a787170dd22144329829890a3004401083b301c91c6e4358a2b0e3603144978851076a0e7c1d98ac7148a1c8443781e921e921be4c18ac70dae0cd455687b90a3a1d2ca0288e290a30104428892e90d7010449791f7075a2b0c428d42726e91c6e0628041125e0dbc38d8a5d26ea441c85881e903c6260c5228aad12aa0dec51591f720851c6e1b780c500821c6c51591f727ba2b0c0eac1d513a51c6e1b8941683ab0b3c3e28f76818b010449782e314ba031456393fd148a07541b883751456260c8fb80d301b6506456141d5925e0b8c52e82d7142a0b844e9833705761c6c0ea8ac30c0e1f1442886412851075638d80c5158e24bc1718a5d05c2274c19b82d7142a0aec02080890dca1c4c2fa829b0c8221443d981d5159521461e8840510de0aac427c8c50d491c6e0628ac7125e0b8c52e82d7142a0f4417089d305760104008802107760efc51586a9158643ac06e46a9866e181c36b87c525ed0756020848d09061b944d9871306260adc33a860f14f1031649782e314ba0b5c50a83d105c2274c19b82bb00821efc0ea840510da21444689433158647dc06241d5891a11ec39c865306de50a2020c92f01121e84a128041148a1fcc56581d527fa2b1ca1882e305ae297450a83d5124e23cc85a942b06de0a6a15fc6830e9107560208a450d5242c452e89fd27c2285415f808b13b22b1c1c681d5139e1fcc56587a10e3628ac197840510d2444c493471b8082291404586a906d61acc4e5831321291aa64fe8041148a1fcc56594250f4224bc1b786a90576107c52e83d50e364374563884f13a60cdc202886922264c4c32e886b07d60ae43328223157d21ae38d892f284a1aa420f89fd05ce213e0208a4521ba2b1c3f98acb284a24bc246808909060b6c33b8a150c9219a41368eb08e37010452287f3159624bca1286a9083e29741ea82bb06de1e84515832f080a21b4434885122261bec16d8a150cd24c7435582f08df727944e946a993fa022484986a913a60b2452e842101791aa64fe9093059a29744278407858228520dbc3eb056101060208a5d284a24bc04481b705c60a5a0dbc04114ba5094497808913fa06dc203841f0179101e4fe80891cb2504c16e8a14836f022421484211cb101061ac9425125e022c04483f7008227f41b986a9036e101c4aa86fb03be074c4c183c1136204741368e368df728ac19789fd06e60f3c3d080890e3606cc4d893f911e9101e0db80410d5224bc04481e513ca274c03a80b8836f) (ReplayFast.packedGroup 6 0x197c22154f9a9f20242636c5bb18d954be4f3820113fd03d607a84dea9f32004a7c54438516510aa15c26f041119be38186b10d7a1bfc2e6861e830713440c1942b09fe050444f88a1103221e43378128a99709cca65513fa27e049a689cd131a220cb2a96c43f08ea121c32c93090cad39b61358e6caa5709ac68b55298d3a3ad2a93ce710282394aa5ec6590caa18dc2e5524b8852167c0fa5057818e48223b6d05724951d6e3ad876ca1431bfc38186b10d7a52f241bc83704711aee35d90a0aa4b131c06580deaa471bcc26586c70b9504ae095846f04bd54261ff859503813ca604887ff2092413440387ef2a113b7e7948edf02963b0aa90c6031721547e9528138aa3b0ee4071435f83260d7c9264b7783022ddc9cc466f800e19baa8dc21d04420cb2a8cc2e72a230c54a88550fa2160a7c114950eaa2f09c47d35515828e3af2a89c0e5234e037aa88c3130571543e17381e905d1543617381dd05d1542e0648155027154261ad81812a122ddc0935461831a5182a84c46904bd541e122828d240154161ac9422aa0705ac20e81f48aeb1cfc2ba5501826a04e40c98367115218e432952cb89364b2aa7fc29f26ed53f61469392a9f7122429c549189424ca4a4880a6a9f322349b845278e7e149aa7bc0c902aa0372a7ac5cb23a153ce09f9191011d53c622d8452a9df1d4436654918ade524255bd10b156e44ba35fc6bf099553b60bf92a6a67712b427f818d267553ae0c49290a48b00e404092450109518e2e89462a9d30cb4a6c82ed29cf0fa433b54e58ea61f8aa71c29b05d1481625384b3240953869f3861ea9b30ab4a6c54df894e12d28bdc15f22f5537638186ff0c49536e0bf9290a9b30abc19654d7a0aa199c29d54d597ce19145f154d393661c5c3748538a90b0bdca4254d1812246464009190836b0244400888d0ffe4134250888922e606d499454cf86b24c8aa66c41f23ed532e1ad9322a2f3107c17341ad89422234445888f100241344ae917922e606b48bf54c98852465aa56d4ad232d531e0a881451df15316289848ea9871ce41e154c182fe4c7aa5fd0511ec952f62e68622a977014422b54b9a466135c22c4913807e244aa5bc7010ce552d60888086a967210412d54b19f4e52be34b8fb2a95b0ba420e829aa9571bfc38087e4a95352a404254a188525282a54c05108b9529e13a8f64a08f411c0fa549586b204ca823c0f303e1238625885e311c2411ca4a823ca94b033411e51d7a3ae0242a51c091100e1fbc94054a18b3e4572a4fc80f293b21e48bb53c188b64f02a4dc11723455266a4986ed0c4d525e2f1903e91c312c42f188e10c4a411c02a8711065a5256157878d0ce5524e31386250b5e1732a48c17f03dd4dde1ad814526ee476aa47c2210439523628381670a6d01861178061278d50ee2be943aa4b7138c92d4ac78aee2b1aa45c35b26ed3ca60a2813f1e514dae0bc936aa49b056ca1250fd827e43f409f924ca91319842a354878dda17321f0c3e10f0152161a1832ca9071a848145481a6a23d8aa3fc0cb09951e562cd85010f2951f6336861ea8f713742b654798d1e37d2a3bd2b30cdd51d608b824700f951ce38287010acd51c63a281490a4551be1f2842ca7bf05fc804481782824f7c40b9438a8db1bcc265546b8c56129442b546989a229caa33d2570b453e0e3408f82a8cb1e2ca1f8672a8c70a7c33951178ea61d7c88b47338e660daaa30c4ff0a95517e2f58458a8bb05049efc35b27bd516e1dd80e0a8b3178c22c525582ba4952809c6950d06404aa2bc6831d2d515698d86951d25514e3408f1ea8a3132c071544f87ce0ecc215544d8f1616643f2544b90824a02a24c2fd05ee038aa23c58d1f1d51167ce86871f45510e0ba809a821b00e408680c701bd51060008444a87f0a7ca1b543d82be04e2a1dc4d1285550e60c1942ea86f18bc137825aa86b1a4c3408f9ea86713f49cd4fa18d261a5c7d050278d1e1a8481354318b0226aa955c45b11764aac22a43eb87d60acaa17c141222120ce3178209106619329e4c493279150b644a9148a857060c27f8548a85303240ae80dea84f0594a12c507026d508e28689cea8430f9c215541b82ba1e728f5c49323d550660a581c0a4af141c92b54178b1e50561ff81c0a827052c0a88f46a823273c0be540f89fa051c291540b887611844905407883a0f2aa02c477091219629fec4b709954fe620e84291f654fde24f849b1e894fbe3818458a7d3117404051fd892247f29f0c14d209512062398480a7bf13fc0c1812aa7a70bdc17c83c8a7670bf417c8138a75f14448f753ab8d661b042e553a38e0a03f419652d38e064b4a9c2c4910ede05cc47453098dda172a54fca9f111546660aa9198a51312ac98452478286491a8d4c269235124be131892e878f433c1e346a9859e1aa291fc2ab247d318e253928887170e2c6315375893622f2968c49125a14676259919ca6db050c9d74a8b827a2a2a9b4c59d27a54cbe3db9432a2ef129c8bb50a38512428a456c1031159473601c932e99d70c74675405380a6473212ec26904b9431e24a90c68cf30f9c33c47ed8bee1fb29b1c03927454d2605993aa8a77129c29d533587b64fba990c4b126c533763748cdca62b167c9b6530187b64c528c4c19523114bce24992f2a5ef0ec4a1052d78fae)) (q (ReplayFast.packedGroup 6 0xd6c9bb928f15ce2f3c14f8d99016a11948fc845e99ff019c01a8091100222346308d8304aa34f440387ef23fe4ca46cc858b0c6a12cc6cf94fd0f16358ca7f867682cf0a340b342558a1a0be417e825499f721d429d4c8d896643a2644c1692431321e0ad9552983b18d42489304982f05b406e4b4b822251225a4c35b1ad52d06057849521152ca6117910a9633557c054499f91824d1c3524255832a04ea0b3c2f905ee1dbc0b983c880cf019c150816704aa019c4cf826904ce34c24cfc0670576095405e831d06360ac40b382971645059e03386a31b3e019c58c899f1692059c5a586350a2a1a843518b411a9a2ca47638d3d1ae604fc8ee4b4b80ce1a3c6cc4b4980ce1a3c6cc80670d422c6431a8b490932127424d86770f1636f47638da696932d24400888d1a9a22f45a54bdd80e201a40164b4b969618d403386a116822c646d98ec723ba36925a5cb411a9a04f40a6813f1b62350a5a4cb41278e019a5a0c2551a352cfe9ba88db91b6222a594c6c90d72371c6d9876509222c962e586529633019c18e82bb06360ac256fd2ad05a1267e12a806705760a4c0338255133e0aec18e831b017a0ac4879499f84c6019a480c5010a710956033890104aa267a4d1c1750145095613182fb05760c7418d831f1a9a35cc15882a117ba4154409884d04aa2b7c148819f182509566a682bb06360c4417b842b1ac60fec1688c87040209524d0c3fb1239267e48082fb00ce1a6c6aa8da9132e2362480c06712022684148899f0d3634324cfc06713460c4418e82bb049208bc15d831d06360ac44cf49a19202268c188831d00ce0aec12486c90d720bdc1318b15164a080459985cd0076431a480cd6300ce268c4808311063a0aec12482f905ee26841178b1906e22c6a4d0c0671346240415d831b062210ac18e8249045e2c72480c2bb06360c44215831d04921b2435c82f719fe340413b83fb165224044d08b490ca21732581c35b1a792c06163891095ff2de404b8afe95bf058c6d849b5a08a50da4d1c067057602fa4d0c2f905ee2cfc5a0837d1695267e1508b1692032c741008b3e84ab0be417b8b3d18ba32246468c87012e19441bd89b480cf355c6a6806704a90d968ec867285f702241b242558942095417d8181027e45a4290c88d264a222a17dc52104aa464417d8093027a36c2290c26d04a906d601881b485f74c0c6a4425584aa346c17d815d04aa34f217dcdb11a790956250825505f634a41e1d2a5111626c217dc31b063e046c0cf82fa86cb00dc8d742fb878602240c084a10d8a1ae417d82f905ee0bf429080b1006e240c4808b03160200b401e80a7101a190ca21877906ca35a2321c897094216340a184fd10fe190c29145218302128401d899f1a1616340a184fd254a208c44a81bf0a42040caad499f830212848b98997a09a11c64459168878706046db83c301624b2468643c380761b1435c82f905ee2c0c58094431ade1de41b2c37d1621095668d8255057302c4840425586220c7c17b82fd02ee555a0bed2871019019e6a68d5706360c7c17c82f72ac20d9408d819f29da12840c082b902fa1244033828d0ede0f241e1813d07ee107c69c85970382208c8268d3280cf345c1ad806682fb0604250811b05f234a42c6814309fa267c12a817d06b6345c14689971336305a0becc1516f60a340be425589fa060417c952b13464db44d0881b102211c412a80aa9347098427e814303020be417b825704a6460c9d3889507ee530c291499f85f2240447f8b0315be05f4953828d1a422bf49488257253d0ae6a76818109420c6c18f831d0236067c17c80b919f62404581917306b6205468b828d15fa095c1298aff057218d49128d2909fa1b8a033c2f9133e2c0c60e89a300cd305e0338c16a7a705e49e954ed806a53ca952d04d20922dda1b2d56106ca3532699c6c90d7202ac8b99291055633ec6908d33263653d26d8c31b063e0be417e8133254a4eca1b2c2f906ca495c69e436586ca346c7378d0b1a86022c9538da522d2318c44594ed1b6139be4d8814d1cde2232695c26d1a234ad4048436586ca34a401892e886cb128417c89e506ca34440bf8189284634aaab0cd4d2ac2355aab1c35b1829558683d828f1a062f744f292f31b012f7617c82fd02fe06040c48d3d17ba360a6d8c2f905fa350c5ee8db0aabf4134445933eaabb13ac25a555b8986512255bc03109421ffc401904d12ba2ada9e9c76f27a55566248921aaaa31d145b251af85f60bf421d91aea54f10ec0289550a1530cbc1b890a911552f76286813a936b2f741be8bcc82cf059caa9406f893612d4953888a80cf019c03789b4aaaf00ec08c80dcaaab0a4447955538a0e4ecaaa8c0391369553e06f834701c947f62e191fcaa9b04fc76c4eb989ae13542ef85e71d7150f60648361287953963f387e30e221e3c1964eb9884a166475c86cd0f0e53929b2c6f50d994ac601a92b08d5f170c9b2430390b60c0c357554b84d6096aaa4c68b1d09551e3438e7eaa8b1a04740554388fe14e2aa0c03b288549b624a926ca30b09ac8c2506180664182a9fc0c9287946161ad928ea0c308d48304881910228521fcc3f9230954f63498fe6aa7700d496c8f66aa7316e4104454d894a1dfc2bd84d10a9954de3408fb8aa6b05149c45533806a54c613694f88cbf) (q (ReplayFast.packedGroup 6 0x55b61a794d2aad714b41db8776aad31b5c93e9567a4e2233aa77d4ef24161d742e18654a9df195c32c85c30b8253ba02dc03300b53886ab38f91045e3882ab3c231046a37baab2c5bb1fa9558682282588307128c0c1555f8876118aaadc35b1dd554aea958f34997b16c40fc4c9f993e0dc465e52618aae498245cc6c70d82144a326c62f0c9a22e412f54c586b63aea612c6b30d82173260dcc1b0cd230922dac02b03f21b1c36085b52989555e36386b5099531562fe8c549e1306240c08f0898a7181c2fd860118a5554e3918780aa5716ec79b44df8c224352227c65d206d03fe4a0802d089e03fc26f54ff918a23c2a7ac05902313c367d9835b1e1935160ba8d44a9e70c841898248a36b12ac8da54ed831a4702423c8471135535e4ae94c3806652b611a910a878712841e154a38942161401a942d850e106a992c4f9264a50b290fc045243d524646f848927c94d5613791949a8b12546a248719692051c9c7486f8f7e0ddc202887110dd447639087490e9f4d5488e4345868a507a3a6c74d0d561d3a4f0c2f7068a0cb20d2c6d7034a49f24dfc405218649f24ddc9bb05960b044df49bb93760b144f0548184de3ebaa3bc315064e0462a27cad7258648c2831c03320c550d611782311bfd36a62488da897970ce45e550138d36404a813c69b204d50c634d94349f431a6c7d041c98392513a8f5c08b23d5335e0d59430915b22b466b51fb887247ea98cc59b263151ae131905ea4ef032493b4d0b892a342a927c509249d1e560cc8794a65f12cca405259867e4cba07cc0f924b135460338d509b5f01846d74c678962319a9e2c1792789464e2599192a4a7022c9295279891249e296cd2d9267d39ce24e888b1ce5512e0c684ff0af232faa24c03f05564dba98cc5012631510e064815d0a1a05fc09a543d82fe4bb29fcc8db09694e66025878b0966039e33b8671053e17440734db3894236ca6dec4a3008a15e46de537b8956413442b800924614d368c59208a55701449555325887251aa987d39900064882970c80120854b2614f902d0ced4ab60009052a54f29e476c4b77911a2ddc44551fd8b8247f2952c5e90c6d4a5e14f8676a50708bc9a6505980664164885521f89364b8290aca650561483e3388a65226547662008fb2a39f201c3f791fea38f28ac3ff51b7895a4a0a444c03104ea22228d7d009242a495a8c5c013236d461e58b80e2a3072ce43228b32a2fb04440b581eaa25f47dc06e50f9a1e24d4a879c4fd0ae2063465f50e99d9206347b750b98dda42e42e650c78026006c040506d8f8a41b2660c7ab0f661e94660506d8f7e33e2817c04b1ced396601c919895bf0a8456f88d29b8f20348174dc58a2250f26ded477096936de43c937a9b6715e425a92b322ed36a63b1920e9b4f055c90e4da58a1a45ea6c0c2810542528a6b7d411263d35ae286808b087639626b4c88b209a33ca6aac593274d35261488ba69a8b0a4490f4d3da85e20944118b77903241345bb4d398b0a4efc25a4d33901a21dca6b4d318b3a461a690c5090a161224259878b261a195c338875d252d345e21d8d0f88ba2482686c3e50561342e148876526193406018809499fb087c2d985f099e70604948456b8126201c402856b1132462c3264cbf895613448e39352979b0d3c37387dd0e2d2f2e0d9930e979309e41418f609747120433b46bf8d621afa365c6cb0d72132a1c5cba307162f345e4837317952f361c28379179932ee65f8cfd19761ecc6794cfd8f621f246614cbf8f8a1f0c3d58cbe990f25bc5ae8b6309ca2d4a31bc6370b6d3196a25880c8ab3140407d90f910e5154e2ac8553091d305e248876326192d2e0b480be9693051c0474b1d807e060492380031225260e01f8982962f1ba438b4b03963a0b1c58b4847908e097a55bc0671af50f1640084a104ea455c0498005027a45f2090c80122ae0014090425580c2019c143803516061a5c34084a10122201c3ff88010fde223455b8dc71b8a18bca1b825f053e09546d98c87078a2d246a2425580ce31846de825509661e2c6a28677028e460c244817f0ec12ade0308287006a0244400888d2652201c3f7808d0c82019c36286b9286e0a7c5a58c1719fa10a420e93f905361dcc55b81dd18c933f60308035050e024440387ef1002223499487ff209a50dc14f80670c8202345a58c17111200fc401895d221608a4081949105ce05ac14d4c1780c2019c317825f1a1e16146858c87078a33f41ad8d00969702d412294ac96071a4c03046c9807642040b4816680c3364403380611a3612543648d5712aa46cc68146c98d920be490c828f016605bc0ab8b271606358a364c6c904c6355a364d21902de09ac6b1406184da01846c841678d721b2c17b82fd09960392030c0350122201c3f78061232a3662030c03500c2355c04881670d921ae42e5806705ee0bf46868d030072044460b8b4a9a1b1ffc8268d0d259635ca686c6351d8e0a7c594c4a1225d018601a809110022234401895d0ffe412403386b90d960bdc5948d8118c2360c12a8d3d028e2d2c681822f00c2017c0818007239e132c1ad80e102d6358a5a5c0670d721b2c01c84cb16952ca603382f705fa05b45948cff807241b2594c0351652340a0b3c0350122201c3f7806705f233fc6c08c8702ce05b469e8d63028a) (ReplayFast.packedGroup 6 0x169a5d6c37f01a64f9c97b8d6d082a120c5fb8679068e425435b86b1253a034406b9383290a079c08886b327b62eb4818871b08ca4d3430f46b39702159c7f14483868e425435986b1253a4f9c20a82f707d233d43cc9383090608f48b74bf78f6e2fda6b6c415154a4f9c069837f15e925fe5f88cf492f325e4277897e9a8f187c2314d2f88ee49525a8cc5501a2034c8d3437fa9f62d449ee813d049e0dfc76f81e32b1229321bfcb5127ba0dfc20a824f1dba104c0f180d701a20444aaf948f1ada351c0a28d2ea91f0d1ca429571291e0ba2a74c14b028a3aea76fc0d701352d465a88347253a53a24b1cedf12c52d469ee813d18aa03641a382f705ca0d1412290951576035c358853501362d4411e54e9a9c24f7420a8cf1154a0ba29eec34705be4f7494e8413082a0d1c84a93e702221ac424194850c3e179c22f53dd827a31549ee847729d2034409c54e9a7ba11e423a847305be0b8c1bf8415049e0d1c17b958f149a4a7484a93e725a61ad430f8bf124c653a4719844d0be5563e9ee849309220a6aa8fd41f0a694f76171813d01b25354a7d908910a214e424282e329aa53ec16f837f027a093c06c834705ee14d42808abb26fe3b7494e92d327ce16949ee861ea9f704f462a80d1234d4f765f8842490d711f424293db07d2538a1bfc347283e11ec06c813d06fe0d1c20a886b27ba123416a8347253a194c62b437f891611ec0458089027a315406c94d50a720dfc42881e715163ea2a6ac347283d21ae245847b027a078c03b886b157614ca8d3c79d17cb07341ca4b9188f253ea20ac24f18aa03641a391a70d9e1bc437586f501a6105492b95892b1e547c5c882e505be2b8c573838115ed2e4628a8b9117ca2f3c5f394d524b21edc39093f30e8d547ea8f86551f5e335417291830c8e2bc2ac7c53503ce3b743138245023156363fd8fa6ab13420417192f2882b469c37a80d301a21bac1278c55082a078c17282e30c4e335452683950f3933565c88be303fe2ea220ad1a70dea034c37586b1049e315417b8415082607343ce958719aa2ba2ac3c23d0c4d1056ac380d301ae469c37a86eb0de21ac41278c55068e0bdcac484152b1755fc08c55898cf24e0c3ce83e92b120b7c3138a4d17ea3fa2ac4c09b16a22ba2ac3c1e7234e1ac41a382f70232079cabf84150b4d55fe1209244aa4f2d9c5ae8545161552c6a588faeaa3f0b8c5744b7b9dd63eb479a955b16f5538e2b685a49e4f1c5ca0e87dd0a693b7676e95271c853b767938edd02963b02793c145027e3c9a97dceeb1f5a051473f51378dfe1c043ef4f059e0a44dc7d74f058e7e1cf47eb4bf7980a1eac6044bf597ea1ef43d28bf697eb30143e18bf497bf2f7c5f3851917c129365268f271dba050c7db4a4d949a3b040a48f5096f706045bd4cd59dd63f540a48fac949b053c0a08f04940f281c30385fb1731281e5cd85fd17fd263632c940525f50e561f38cd486ff0e545038a4d06fe2632848c06b157540d629c85a68983130439b86cc99eb1c041f4948499e30f94381822329093356a40819e96a30f9c209879d10a12aee0f38118956717dc3008cd4954b01dc81d4a478b72180467a49639c8a050472a48fb84e639aa2e7cb910c0a2f92241c11108c9093e1a3929d27ce173c62985cf01b24bdc127847b01a6122c29c8347253a01042468483212a1acc9f38c5505ca0b6416f867512c623ec0f384290bee1e6455d871b1f6625bc1ca8cf091f721ac47d496385ca17d4848807b16a1173e06c92f7049e11ec069848b0a720d1c94e8041091a120c84a86b50d6e4f9c2fa82f70b9e0b6481e94e72069173e06980d912c621ac0f385cf0c0a2acc54a8a7f09c62eb45524963931218144b1424f868e425435a93e7253a17d4523824f2a3d33463d18fb2849f0d1c84a86b527ce4a742fa82e5049e538c03d8b51199f33442fd8cce96a317dc5a854e3868e093c03485f10876538aa8fcc530be210ec9a5844d29c7498c7194a4781ae034c1a3929d27ce034417b8c5525ee42543588a47269a2fc46295481aa3e04ca5f8c21f17e1291e1908a47207a090421d85f508c629ec2fb8a7c948f314c111848708ea194c62b82e319ea180452389ff15920e04a404cf593b6180c5624c57a112538a62ac34707c655fc84a4c5398a6315c62a8cf4ab0b147c28e8a8c97e308947194bef8a3e14745a94b8992fa25ec272898a85130a243a2856a97070f8c1b34b8197022e0c5f7854517ed2e0e2a1854117e12e065c18b810a7e2e22ac1c0310835560606880d701b238cc9ec892527b6138c494557f8d660d9aabed57b15de1464575557b95ee2d6428d8b64aaf355e47ba86811ed555e634d95778d063f3a5d6c44b09b909f613e827f050239aa5d5cbad176a14645d55571868e0bdc1968219042a38ce06b8e32a69b0864ab852718e420f6c98988ed04d249c28c5d2b326a539660888e58a28302148c59141269906b601881acaaeb00d420d514f831213e4250858d101a227c8a780aaa26b13f489a940ea93b3184447895d1089228604680bc8a9b1534a4e88a081cf012c25380e6aae71c4c83a86e50ca5491e31a849302ca141c147896124521962321c4a10302491c053800b0c8620328dbc189236d0f1606483c4aae30854016556f8da61804385472d8e5a1e5a97cc47925f1))))) (q (q (q (ReplayFast.packedGroup 6 0x36410a821901ae03449f383d9005a4f6449b84ef12450f66012958082a70d1ca0f815285e724441628906846f13bc49c4153a7ce08dc0a98347049e062c190842b03c631545a38347049e062c190842b03c6079c62a84ef1689054e11b8347049e062c190842b03ce0bcc21687a1039a078c2f7851f0db60e0c30288e7103e054a1aec3d906b9054e0d58153023a2c3c58545ef868e093c0c583210856078c0f38b65046e093c1a3818b064210ac0f18b66846f0d1c127818b064210ac0f180d916b20d1c127818b064210ac0ec81e701b214d40f18b5305e60d1c127818b064210ac0ec81cd18aa036428e8237183e32ac08e83830f3a3b6a11bc2f30a3a0d1c127818b064210b43d0842b039a315406c86d10bde1ac42ff86b507063d8411b81111bf91ad606c8a3f147a2fc465446b183c61e8428e86d10df6233c4438b430c0b0e0c3a545ef981e30d41ec811d07061c843a7874a85e74f9c127818b068e0c8421581e303b2079c06c82f315dd16a633486671805062e0c585f527da062c35880d30d6a093c1a385ef253a16a22f7c5f5068e092a2e7c97512ee00b22d4c5cf0c0a01dc0f180c0882f19a498e418b868e507c0c542f395662baa0c5d3e719ea062c12782f302221f7c21842f381a6036435a8989068e046481d841716c5062e1a3929d12c61ac406986b513120f9c1e6897919ea093c62a80d903ce10c43d087dd19a2062c5dd8b79178e2f0c5df86df05e62e3437d88cd2226500c989853d0a8a19743328bbd178240c407a86c70896189c2f742f3a9e601d4572418b868e03641e6929d19a216a45e98b8517fa2fa45fc8cc7030e2e5ca79807b17c5061e17986f9041e0cfc37d88cd22261fd4a019313030e062c1518eb68b530d1c06c83cd253a334436c80d9068e16a46038885173e083c19f86fb058a235441d94f504712216a79807515f116a632286d90cd2249c47688ef11e2221445a88c50fda1a941628aed0b522e4c6668aea95db2bd45cd8075018116a627285bf0b5202f45768ae115e640cc5744cd197ae30245e28bed17f6301439186df0cd21e0447788d10df62e7408c807b17cd333e32294ff0d49333603a811884d33d841348fae999718549f64cc78daa1b6c6024c57a2264cd25f7c6070df51ac635a824f01b21ac421881e703c607645b1caeb23ee4de2559c4ef15e91ac635a80d315662d8c12780d70d622e2614a809a8d631ad40698ab316c6093c04480650d62035c23a91b896c7036499893e700ca2fbc9ed8b8895670d1c17b8989064a26e408c460595e22bd43028ae092c7034c4b14a4d8aee15cc78a45cf8b9e2f8a4b1cc5513120f9c3ce46b593120f9c62a813d0f3a1ad2361cab3199d1ad606c86c3049e079c21887db027a1ad45c88479090e0d1c67a897912c602244c4929d21121ac40f384310fba424403294f314991ad61a380d9049e33d44bc86c303ce10c43ed89630fba04f44c486b5253a311c5b18faf092644649bf8aa500ea189c9a58f5d02823c2a623c4950ca51ad61a380d9049e33d44bc86c303ce10c43ed8963188e04f40448347212a035c35a80a3013607e423a8b5f96be38ca623c24f0c820a524b1c13d10a22e445fb867712c64a748ef4bf788e6550a4b1c96317ee311c62b86831c6a052c75b4c579c8e052c7624c478282051472486831cad2fde7b086831dc23cac09f8e7492c7258c7d74b6396c63ebc0a781491d852fbe04486b0975b15e44d54b7196e2146c28f8ccc96e3331c28e8cca96df2dbc28d851d19bd2dbe66d851f19dd2d8e7d78f5302823c1a361d4d5049e1b0c2188cf527ce1f7a5a8cb6316a23cc40a08ee696c73ea476c81431e412d7e03280be96a3053c0a48eba949b4d2c3138a4c961304f45f7957a960f3d840a881491c691c6e623851f18a11b0e62a8cf513120f9c0f1841716be47dc088813d0f3a0364584871b0ace4f6c5898b51160e2d8c5b790b70d861c9c25784dc96df2d645b3c4ef16dd2d8e5b18383168613bc5a34b638a3a3ecc76d87b9023a2d1a5a8d1f7168a2d8c5b38b510ad2142c85b8b65070633425a8c4af08be2d32589c47308ee15a2584c13d0f3a2c247d58b7b26621ddc4b78b4507062d92584cb0920621adc361877516262d145a98b0b16ca047428f83831db52c4e583854316e213bc5ad4b07960e2c3e2778b0e9613549c5a88b130a7e2c225bdcf031f552d7e09e80d9068e547a5a8c5410a862d7a4c4c347131252124bcc24f1a191ac61a390951c661ad40fc448384e24dda20ac1cd07ce068a1bfc3e504425212127c48308ea11ec20a8347049e01ac08c841306fe2624ab8437f882a093c1a3806b023210a48fb841305ee4a7484a86b1290a48cc1128d46849f0d1c84a86eb0d62120c23d84751c660d1c94e8415049e04642099571290a087c30f8464849f31540698b5101a20d1c241841517ca1bac23d84751c664a741bf824f00f60444931897893131ac484a49798c3e2dea480c9791311120e1a390950d6e1ac406c929d25ee4f9c06880d701a62d441bf8415049e315417b848308521094552811900f601ac1ca8b7b2782187c9c08cf1043e2e2462b8e33091a194a359c0550962517a241c679068e425435b80d925ee4f9c06b80d306fe10541278aa51ada120c5fb8bad0826446403d8fe927824e0435985a51202) (ReplayFast.packedGroup 6 0x6ac2b3881f08221f742a89485023239fc922821b0d85207e1a3815307620e741d783ad0d6201cc32580d70f4e026c68f81ab05ee03448d3881f081a562a40fce391d023a1472d814304f61cec5da47a781ae054c325806d0d620eb41d783471cf6026c0f18fd71f8e1e9c08c47b980e6054c20682e5290a2fc431047a781621a6c7b6472984c63e2a375c0370135192e32583470dd61c6e0f18ccc8dd701cc0a980d104da192c0f185e1011a01b41d683af073a0d1c17b86eb081a15449a594810c0a2ea2375c64b03c62282325c07302a60eb41368b2a8bc301cc2f0851da07614722f0c5e1299a054a2f0c6eb00e6054c1a393ed0e2e147420887d300ea01940c386208a3b1bac37f8153068e0bdc9f687170842104408c9485047e4912039c06d0d62054c1d683af073a0ec41b7834700e61bac38b93ed154a1e8420f87dd0fa6183c06b809b0a3a25e42608b3316722c9c59d8b350db216561ed866526bd147604d85671cf50c261378e9e85b72cbc59c8b2716621e9c1848b3b11ba14fc62b407380e60b6c552806d02a60eb438d83d880e7147416d8aa500da1ac40a983ad075e0ec43dc85e1103e01ec0398729013609b47518e611d3e10743258e510b2a07fc628481f80da1ac40a983ad075e0d1c08c80d7083a026c7c982751cc11ca655282db0f7201ec3948b6109de2d523dcc06d0e37079c2d345e1954a054c1d783b10acd08565b782148a3b2a9403686b102a60eb41d783b10bc2079c06b809b0e3513065d5851d098231fa28ec51f0a3a31c2282c7b90a0a147428c8b928f733134628851b17391c6e1ec85670e351e9e3dc87a71905178616d8aa500da1ac40a983ad075e0ec406b809b0bc2207c38dc2790e35207e2d385668bc3169c1ec42db954a01b43588153075a0ebc1d883470842107c08c80d700f601ac16d85e107b2026c4bc85670e3709ec74f45e1875a0ebc04d907707b116cea9f8dc523dd141638d8b948983146c63c43d996622cdc2778b2c86132ce45938b370da21d2a16dc153075a0ebc21080d701360344208841f00da0e743ea84c1030e314ca4083d8837306e416d89ba830f054c18480d101ae0eb41ce83b105ee1c0c6789485043e061c0c2873715861412260c1530612034406b83ad073a0ec417b861f25a633c4a4285e1043e061c0c284c127b614165f883cd937606e20c2c48d0309061e2458485005901b60a983af073a0ec41a382f70e9e03645c88923126e01b40c384850a0614142809031211a035c06883091e4e0f34208855100f6424430f92d3005a16cc40f45518c4e40f430e43cd8e9e079c4c4818782a60e74a9f815307621d3c0f380d9075e14e423a893712462fdc2a8859901ae034451e818700d201ec9a68bdd19ea538c35a92630d8e0e3a0c3c96302a60ec41d7874f03ce03645fb85511246166451e8f6323ee14e423a806d0bea0eb449b8059073a0dbc1e68187081a52141068bf10c4601dc59c8b27166e2bf45718b150e420d7419f8836830f47dc1d885f5075a2acc0f3839d068e061a1e6d1f7076217d41d68ab303ce0e741a382bb030f10cc05e83cd07d20f945918b39164e2cdc57e8b3b162a1b443d1818692c71d3c0f38a3d04c6258a51ec3e7033d258e0a9874f0aa216648fb83b101b20ebc29c847500da0eb44918ab3126e2fdc3588f630c3e054c5f89485081a41da394cb2103fe2da22a8c15307621d3c0f380d9075e01b449b892317ee2e442d287d508221f7407a870325a601ec30e40f582a60c2406880d7073a0ec41a382f712ea4aac07a84c087af2b8459183d7164d01b6068834702a60ec41d7874f03ce036449b8a3d0e0a4f6c06b896327da1ca41d6892315662fdc5c886b10aa228fc07a85a500a2104410e802d0cee5214036821f18a62bac4bc91831fc92bae7558e930d023ab251fc7291566079c28a836f0b3210cc1e683e500da2bac51f8c5308961172575cae120ee25e413d8eaa95c32c8c59c8b37167619a436887a526bd15461a3815307620ebc3a781e701b224dc51e870527b6035c4b1839d24ae0c249f68729075a248c5598b9105ee107c20685a5290a25d42a88bf10e6e1b349278c5308ba2baa51ec15307620ebc3a780d917ee0e7451e870115de11dc5768ae117ca15b2576c3470dfe0ca43818aec95df0d1c0a983b10e9e03641d78a3d0dfe0ca438185390a022b84576c24b18a63632570c1e7083e169251ec153073a1d3c0f38a3d07d20ebc49183470faa10cca4091f705ee090467a83ad15660ec406c893717ee2b8403b934b15d739fc66a8f35027e3baa570c34705ee454c922845d08762fc422c4a3d82a60c2451e4ab3806e2e9a036c06d174e02f251fc4330642092c9a54a3d82a60ec41d7874f03ce036449b892317ee2e441ce834705ee207c06b897507ce1044a7189898a0216924bcc26720ed25d621f82f7290a454c0fb802c92c74d34a42840d049524de23d848b0a71248e3a7888583ce488a40fcff909811d3e0a983af0762036429a46f9806e23ca35ac1f91c650f661ec8605a1661814721814d1d81181630290b28d63054c1d683b10ca918160a181471ca517be6e482351cc9159e584957c87b32b8457881ff15c5093e1318e608433159c643421597f62fa428c8bf2831711ec23a934c82a7093c1a3818b064210ac0f381e302a6)) (q (ReplayFast.packedGroup 6 0xd762828153076219a4332835d0c96324c6788cf686bb054c1d8834706ba324462c8217049201d45b6435d85ee33c481e8c3082372174889811a844b0d1c0a9836f07620e741d783ad0a0a03643d087d5044a0d745d98bb5176e1b4439083db07ae23348898781124e19945d08cf117610f5e5d98bef171616cc5d4435d86ba0d1c0a9836f07620e741d783ad0a0a03643d087d5044a0f5c604851d119a15445ce85b317cd147639183db2226094c3c08bc50cca33c460043d78e4219243a48cc70da22faa1aec34702a60dbc1d8839d075e0eb428280d90f421f5411288e311ca2344462835d04520f5c2a8925904a62f0c6788a070a3915460a987a101b214141d783b1180a192c5f6451d859649643248bff180e199435243d7976649645da435d91ba444c17b834702a60dbc1d8839d075e0eb428280d90f4210443ea822507ae0d745db8b8b07b64c4c81e866517610f5e5ce8c09207a0f6c39187810cca30021aec8dd22260d1c0a9836f07620e741d783ad0a0a03643d087d5044a0d745cf855107b64c4c678866517310d761a38153075e079c2d9811900ea2ba2112cba517ae2f645e88bd50c921c7c663874911c6234492c8b8f0b662f3a07ac7a10a0a054c1d7839d07620dbc1eb85a901ea08945eb8bd50a3a2e3a112c5a90faa054c208841f044a0d722a8c25317190d7607a85a90faa1e8406c850502a60ebc1d8836f06ba2e6c5cc8b93173e2e7436a859486bb03d43ea87a101b214140a983af07620dbc1ae8cc717d617845f6435d86ba2fbc46688cf2226221c3a58c01181219941ed955286bb2ffc6028595180d03d60a9835d0aa20f5c20f83ad075e0b2c32480d701ea3e4c479824e844b1c0c0c3d485044a061a28ed2590c9214721aec6230aa20f5c3ea81530f4214141ce83b1068e0d7465a8cb70d630b2c303833f0c96235441d88c50d62322c6788cb3042208e402c8aba8d63181c165866904de1a921aec55107ae1f540a987a107621ac442e911302360d7420ac25319290d760a983b10faa0f5c1658add075a104420f85a903720d1c06b80d101ea357410e411b82a60ec41b783db0e460d7498093350f02046c29e8415183633c43328c228d63188c2a883d70f42233432582cb0a0a054c1d88ad5075a1f54208841f0b5206e41eb834701ae034407a8d5d043a094c649464b8daa2fba311c55107ae1f540a98411083e1e840f380d90a0a0e741d8836f068e188c6568ce919ca0b2c303833f0aae20d408c80f500b2357411c820d2909155e391885d22260d7498093350aae3082311c5510faa1e8406c850502a60e741b78623195632bc36892590e3e4fd2311c55107ae1f543d080d90a0a054c1b787210bc2339c324874d11ba2174889835d26024cd42ab8c1e8bc3054c3d0836f0da21d2c47188d117dd15462d487d50f4203642828153073a0ec41b785511896313c61a8c4d07b61b449af86650cd231246788c2e8b530f5c0a9841f075a0ebc1a380d701a203d42f080750b511786124818b0146093a2d9c07b157515461eb8153083e079c1d683af068e046407a8551154a16a6375824e8aa3054c1b783b1073a141407a8c4318661f543d086db0e421d2c46e885d22260d742a88c5b18224c0499a8557823614f420a455183ce13946068c390aae168a28ed3f30e990f5e1eb80f582a61f5420881e701b201b437a83ad075e0ec41a38b910b32046491280f50d7a173207ac15307620ebc49b8bf71722034406b806d0dea0d1c17b89751ff203d42e343d782a6034406b87d50822107c0f380d90a0a01b437a83ad073a0ec41b7834702320f5c03b807500ca06e40c38625187e36d44ba85ca87af24241eb890d166e2cb410e84e50e0a2cba13dd3db04f5141628287dd23ed14160a980d101b2035c0368ccb0dea1bfc1d683af073a0ec41a382f70a6a14749f691f7117e0444304841f08221f4c0dc89750b660dfc260824f0aa2141414f867318520b1478b8ecf1f2a04fc2d445519cc2141414f82a30ce63a82282c9f1043a317a127c26d049d0dfe6a285cc861309b418442e587d21e6a10ec3e506fe087213dc43f08ea26342e6421587d21f4c21940738c6a2e8a036c0d902a60eb41d7834700e6035c06886c303c6085404480a308ea01b413d864b0bc2188c9318b5e84f701b40a983ad075e035c10a80a308ea022436180730d620b9485087b880db14140a9839d075a0ebc06b8215014611dca9f86c303c61e9c03980d10d620ec4036841f05ca42b49a58be504f63fa439d952b0aa23bac0c08b8680db054c1d787a700e60ec403684c08c9701d40c5824889832dc45ef406d8d86078c1a38119068e1b0c0f1815300da0eb41d780d7042a028c23b84c108661f743588505073a54fc3d3807300ea4d2c66a8551aa56050c775450582a60ebc3d380730762207a260c4110b4d09ee9a58fe4842b1b0c3d3807302a6192c03686b1075a0ebc1d8834705ee1c6c26082150a0a085420f84110fba4d2c2a88e651d5609ec6378c730a3e2eba260c3470d86054c38d87a700e6192c03686b1075a0ebc1d882f71d024d9c260850508221f742a8450583c6169a260c4c103fe141240fcbe31992147c66946c381ae054c1d683af01361e9c32583b10d8639340f385668d87192c0a9807301ae0eb41d7809b1a3e1e9c1d8834705ee) (q (ReplayFast.packedGroup 6 0x5fca8443db8a56132a1ecc52909950f5e18e831b06220c7c68981431a510f360a6813f1a850dfe01a826d23ad0c261bf83091a350dfe55b8d57016a1b221aed3e50ffd0c266ab82551af50bf627c857310110b6e3c590e6858309b4a5f427ba09a222c630424f998241b466242279a8a3d8210fc6971eed08766a28fa6843309d468d41bb81661b220dcc57722b10696a3587ef10263ffa0c3c83d11ae1bea0c2c2f705fa33fa0a9c33503490496822936e81af0a7c9b740d1854226d446c407587ba03ac3fa407390824a1c0068125264501b601f84a10ff221dc446917f2aba1112035c58b0b1e3cba032c0652076007603283470232054c1d683af1dbe054c20e806b003a14141d683af07620364068406b803a1d3a032c11100c901a678c8a4d1e2d0196039815300d2104420f801d0a0a01b437a83ad075e0e741d8836f068e0bdc06c936b01ea061403a804f00d601948a98cf50e0a130406b418592022a2c12789f313ee13bc50140f5887e121c11240d7849e0b6a03ac07501b200740a9806926d601cc20f8505075a0ebc1d880d18ace093c1ec407580da0d1c06880d7005a16c403486f50e3601dc2e5801d0a0a054c1d887df12fe1892039c06d0dea054c1d683af01121bac01b80a300ca11d41eb837e80e31cdc5614069868e01b406880d701b201a400e85050dea054c1d683af073a0ec417b8071081a01cc03a862529ba521413d9153043e00b40c2847b0cb20b0203ac153073a0bdc1a383b1075e0eb403686f50a0a007403480d901ae03440388be500d601dc04d82e901ea061403a85cd044a196423d802c81eb14d4011802b043a1c14a398c8680e7054c1ce83af068e01b406882f707620eb437a8505003a01a406c80d700e22f94039806b00ee0ba494a81870dea06142e58075873a10341d79481076214d41d682f70d7a1b044ba94d90f3211ec48081bb0cb20afc4b789f680e7103437a82f700e60ca4027957f0236172c2d785b1044d01ce37a83ad075e0e741d88cf5290a1c14381947303722e0461f8dc080e314d4219832506420f9c1f483e504f61e741e68071030e01cc035806500a242ac61f860517ea159c81040738642147a038c321064a01c4035851c80e318942d7837f0b9a01cc79280bd278101a603686f502a60eb41d8834705ee01c403a807b00d2105406c80d101ea0c243068245086608642e68659197a061210cc3e702a60ebc1d8801d01b214d467a85050d8e0e3c10c4309a97a10d207ac41500d201c423d8475005a147c2d88433048a172a00ec06d0dea054c1d683af07620d1c17b81e701b203d418485b301ae03441ae83db110a01d40348415206a11ec28f8475005a10cc2d8801d0b8d147e192827b0a3b32f40164415864208ec21943db86ba01b418480d101ae1bd40a9848b090a4d342e686bd0b6252145ee840d29e50d760a983b1075e0eb40f380d901ea062c2d3430981ea079c06c806d0dea054c1d683af07620d1c1848abb00d60d742d389370b9a10fc1ebc5b11c650d76a0290350922169a0dcc7030d7a537461f837f0372171a184c153075a0ec41d7806d0dea14140f380d9061203d42d3430997224894160d49308690afe184826d281a050c1378e44844b11d432c85cc83735014a9f860503172e4491241879a8a10d208dc3e505ba10ca07ac1e701b214140a983ad073a1e8420f87d501ea089408d851f030e062c38181b9185631ec63b8c6918ea49641ed8665281223320dcc51f075a0e741d8836f0c920afc6af82c1280a54fc69d418b830e03d4112811b0a3e1f540a98411083e1e840f380d90a0a0eb41ce836f290a083444280590372192415f82c1031630d46559259067e181c864418b86ba1b44673818b2602338442f8cf111da249c647435d8e421d2488e88e307b623446739259189d0b060a181471c92351478e42bf85960b046258c4f186a30bc3688cf124e2199462441b9985631ec63b8c6924b20cfc303871f0da20f6c46688d5119e444c41d88870f020afc11c418783ce0d1c08c834702a6104417b903d01ea089408d851f01b201d45ab8153075e0eb403a86eb00da034406b83470b66104417b80f5044a046c28f85150faa1e840f380d90a0a1bd41ce83b106de061ca42824704f6469c9a686050bf62a520c3c6eb0a3e061c5ad8ca303170f6c332930110c24c4a0c3c143028e345208dc1530822107c06c83b1068e046c54c8a9b030e313406b80d1269a521412486bd00d21ad20c3c15306de0ec40f380d90f42089408d839d195a1f546748557106a141467283ad18f210441a382cb067e181c08c80590472083410894850e06338a08dc7d502a61e8428283ad073a0ec41a3811b18d632d465b81870d6230da0c3c15307620e7408d83470b66329a08dc7d502a6104428283b1023633e40c394850e0a139467641878652054c1d88adb15ba0eb4642834701ae034410e84148237089407a87d502a6104420f87a103ce01b41d683af06de0f6c391811b119a0d743c088ed10be4c040a18147030e0f5ca4281b9042e035c06886730316028c72b43d78dea1af41bf8d148373054c1d883ad0faa104420f81b903ce0d1c194811902a6034406b87d50822079c06c806d0dea0eb41d8834705ee25d413d837f043a19cc72b41878faa054c208841f068e0bdc381903d030d) (ReplayFast.packedGroup 6 0x5c014843b096e2fa45f5839906b63b9477385270986038c08881db08be2d5a5f5c35d06e227ac3d987c514a2426c5254be98e720d744f3839b17cf1ecc3e28a35213628c225bc35d096e4bdc5f2d3e70e4a2f1a5efc48500522f760aa9228945328a43da8a3497b306ec55b4bd5941a1eac5024bc7978e2f4e3d987c515b12f463d987bf15b92f3e820941092cb1214a08897305be25925e3ca6f0f56299a5e1cbc114d61edc5334bc18f8a1efc56a4bbf8f8a2ad25dec9390f6e24fa5ddc485005204f409c94e8976f2edc3db87bf131607845334bb7931e2b540f087c514d52ec62428029027a2ec49148fa91767051c76c4bb1890a00a409e8151028a48a4773496986ba1214506896913de1eaca0893eb069e28121aec43b06ba3f125d5c4a712452e969a984cd24912c8e42094ca86bb0d74242847d1e763f4424d8593096a222c8268c63252233cc7f1817f1de22c8c80485a697472a042748a72974310f421d893909ea13a447c938112512e7e6b49372973b20047254b9b8bea10fc5cd89d70c06181c5608b97159d2e6e21f85fb0bfa17dc4ed8b9713a92e662fd85fd13b52e5e37385ca972b086c2f94b93926a19944a14b43a25628dc4b98b4306f60d14510481f890a00a44b98393103e29aa5c6c9d50c0e2b125c5c03312250de65c389ef06f228825c3c37306e2279a1c0cb8513ce28cc1c08a1e970b2e144f58391149d2e161bc837d1411252e533894b09da295a5c0c475002e027c1d9809c96f30b2c4f74b71922a0dc448c4b5ba7ca222a1aec35d1eee2d6c5b88e85015e25547074b7186ba3ddc21d8fc516db47949e3435d88763f147e88b5b090e11f40598e8516da0d747f64b6d9b4210ec7e28d9f090e11f44048fb312fe1ffc40093e51a663fba5adcb6d1c1e2d9c7428da108763f145ad81bb1eee121c23e8b711fda20247d9897f0ffe41348b693e51fdd2dc67e88b671d0a10ec7e2848708fa0d76340828723360d747f74b6d802e007c5ad8f7716da2dbc7f44b6d96b63ddc7e885f50d0e1a4c7f78fed08fa121c21f8017003e10ec9f490d516d920262438475051a20225b7c24523912db633a82d32a592da62fa8d0e96cf11d48454b5b96b611d48458e8496c710ec02c8b6296b72d6c5b2c43b16c7117c4904b5b96b63f425afc915040224c25adcd171242005c00f843b1f8a126c088807d11f2186c49c803504f213d420d4b59887611725abca7709c613c45aaca7327b625325a9c4eb09d2256a54bca8d152e2d1e21e843b09ea13a44a79381151108de11b93d8968b007c00b8aa50052044490447f1a4ee1fc25a1c973146e0e0c535483384de20ca59dc05129e12ce6155935c966f26d49b74b358d6a3a82599c08b0a0e5562598c59b22b9149e2c58526965f128c0258189014e2cb691a9110965714c406d8536964f0384a3f80dc96474f349944b2189b635ac26e4b15885202e2587c69d1eed2c2611190ab0ce12bd657a8c810f5631f257cc2a11ee92bd63d887c319052bbe19085f114c920de071883727cd2bb625591aa95d70cdc87083ec95d31c9437287cb0ee52a563de8a9495c706ec6a64ae183c6433256dc3f7059e2c0a55dc72b0ef12ace78b85851e292a96189831506220c6418b93329533286c3dd8a188feb12e426540eb81d60f4c3fa462385b2188a54ac5190e990fb63df82cf08090da63289144826304c41f6836895170eec1a24a4d8072450251fc1d92199281e1a183ad0855261619d8409218655ba4b2c96512da08044c24a03869e1c5a4f9c1e320b526ee075939e931b00a400b80dc82170d0c1d6842c803b042c00e49898f525082111c671044619da4bfc035192d198e67e85f1087e00b2330c4f9094216348a793410cc619844bcc0ab27a2152a4bac6350ce1131e26384c92251258eab28fd6926f1d44329492385020a846c0862f0002096c82288d283171dbc0c545e18bc22e420c5d2250bc2062a480c26d11db00d42c2932a91cb15e4aba48a18b3e4fc243dc87b1b5122162108d3090f71abc96848618122217e400888d1ecd1146382870308a1217634d8060907b4eec053483b862e0c4c0d34837aa3a037a41ac5010b321564298481fa4522762405c475090e195a404c74b0cb11ee637784ca8f4f1d443ae8ac28f3317545314759934a294a3a7c48708ea19623a5c7590ed62b0a2d9c22f006616ca3a4c495007605749e186c3017d1c6e393901e8d930f9c0d346c78942029c96189b08d870a3c47946c189264b0235ec50d02691ad6155826f24d11ac631582750556475c00081252501197e2a5829f0efa19da325c05108b6020a312c6a10d263d8483d8fae8abf12ec2af85128c470d2c10b82488c0b09b4a0645e1891248b492e40ff811200dc07f45c780aa17ac22a45b3807e442c40590688b63161420d45a9851e4bca2cac09129ae200a2c7c635257d159e133905e8aaf00c496c45518c6a168c64685a68a6b0d3c3ee8b16826f10bc9f583e3026d03de1f880f68a3f1ba483c44b7877a42da089c7cf076210b2032c2f700ca0eb4193832b022643321d5c3b10fb210b21c7c4b7071d0da61d583688a3b09ac9474505806e130612293c084ab134423784690af20954451948884ab1344234887b0cbd06ee6ab8d7b0376095468d41bb8376355a23dc4291a6110560308d7a8823)))) (q (q (ReplayFast.packedGroup 6 0x2ec61f282a113812dbe21f843b21aa17c418a8b6f13ba0d7438a8b9b8f6e276a5b7c5d112ca03b47b88d891b1a0d743a58b6f1f5a0ff45924b6f887e10ec38185f10e962d1618a9082964b10fc21d8a6321aa271a584c55509b12bbe567860115812b8e243843f08fa10ec5774a9983ce03724b2c35d01da1a7c34e8f6a90cb0d4c38a48098e021e8e3928ac28f3314644c0476d887601e42304679979239ac13b8e5a86af0a8c57c435595322842076c2bb01da0d541ab8799087610fc2f6835d090e11d4012847d0f4619e432b91ed0ca60a3c404876d0bee2e6c2fd90a515891db61308fad1fce3f5473f81510cce1db49c44809890e11d407683570cf2194c1ae843f087617b456088091fce1a2c7e54809973618048528ace8f3310ec21f85ed06ba0c4418d81bb15c6358c6b98d891b3210bc1ff87988cf30d7407683570cf254b23d1cd8d0d0a367233cc43b087e17b42e586510dce2f0c4b282df0baa2e6c1558fe68bab28643db8a1a86af0d54076835d090e11f421d934f0f4617546c483570cf22c241ca8809096e2f0c37a86f307d210bc0f081e701c119e61ab80ed0f4617546c4843b1f7e0d547d6847d090e4d3c2428475087e0094014865723da194c130828f283e1ce473f8bb12712201c3ff8865209a2fa433c85f1064222a45f583992ab6536c09d467984c20d74243847d14ca19d433888a905aa19e45f589698f86299a1abc0ed0f4617546c483551f5a11f4243934f06ba11d421f802508760c542f886750ce20a7c4048965072a44e4378865704c20a3c16a82d31cfe0d5c5d8938920a204547044965890e11d432c82d5178520262438475087e2b0c3928b248f47121c23a95728e2b121c23a90d10e2a1b9c32945d588760d74076835505762f6434e8fb908fa121c9a784a7009617543d1839516111e8e23e847505762f6421f8487269e009489c843b1f723e9c32b8261051e39e401a8bb1256a4e222eac35d090e11d432c8bc30a4f0b8c5de4395890e11d421f802508fa44e439290c086ab03b41ae848708fa0d546c6839507374d3c6ce4395887635dc38086ff06561c0c242847d005217545678ad30f461ebc3bf8ad114c6361420e83a3076e0e547b1435585760e6a076c2bb06ba03b41aa839b97b220221aac48708ea0a3432c86ff0e022f545e3828d08ea005c1db80a304da347a076c35d090e11f40768d7f269e1a2c6ce40ed85762f64243847506ba03b41aa8fa71cf20a3c1cd435581da121c23a835d06aa0a3c2938653090e11f43458e8312ca2f0c30a86090cea0b5c49049658d163a0c243847d05aa0b8c33a86091779149e076843b06ba0d541478e770936121c23a82bb17b210fc012847d2272194473d858b0d163a0c29382d50cea174441bcdb70a75149e7358261090e11f42d285270cf219dc1d482d317d61e4e4e387178402297a33cc485002e00a4392902d238a2fac07180e514b6076c5e745a586ba2f9485b452786ba2f9c510435585762f642438475087a195c32c90d70e4a0d5424384750737196432b839784d614ac30a89f086ab121c23e843b1f4a1a2c0738fb081db0aec5ec848708ea0d7421e847d06aa3e9c07686570cb2435c13687250a561a2c30486711f6103b67d3843b1f4a126c2438475006a0aec5ec8485087e009423e802904c203b439c913917623ea404a858b100e20143f788990a46503c2378ed904be0d6409d804b02fe413a076c2611f4e10ec7d2849b090e11d401a85f50ca616e4076845f0a3a207a076c03508763e946b28d61057610dc02c804b012220bc40387ff106241343f4820b20aa4a440768331054e0aa4921435586ba0e5c23e847505762f6421f8487004a0d5489c806b050600d421d85a50a560e6c1ff85268a57121c23a843d0cae2f5439290d6873702444028827100e219439c808d0ca22ec41cd83990a560bfc1ac817f12c916961ae839708fa11d415d8bd9087e121c0128355227201ac1418035011a4f9c3728ac30e561c945dd8095100e2014432882717d22fac4b4865112ca05fc295406b80d63f1c2cb8f308a5710eca0c85279e5a2f447974355872e023415d8bd9090e11d421e86590ca6170c86b8b4506ba121400b843d003e11f421d8355048a149c25b85a517860b8c03e9381270619e43c9856c86ab0d7400b802916de18549f3871706aa20dc06e852b103d2dbe05c8bbc968b0d7400b843d0052169c26584b720f220da293c61524bd12de5a28ab50f6e2ae21cbc48708ea0d7400b801f096e194c1cb8527016a2dba2e7c98f0f6e262a293c5270b9e2edc30a93e714762a141be8a22976f0a0c01a8b4517ba1cfc5db8ab897bb10ec7e38fbb17a3126c20d45cf82da173a5a2c7bd0f862b5240fca770f7a2a122e7c02b002e007c014843b08be173a293c283006a121423a8029087604f40a8814502723b9c7728ee30a6e126c28ec56f08350e5e1ae902d072e04f421d8b4508be2a1c3d28a84872f0e5c432880727110e5e1ae902d17a20d641418399072e1cfc28e835d205a2f44242847502da14dc40f956d176d14761418035090e11f404a88070fde147412c92971fb112de23e847505762f6421f8487004a44e42428029096e1cac5ee836a896f0a0c01a8bb1012a200444688051132201c4328bdf096e25c41ad8ee51d7e3b9a25bc73906ba) (ReplayFast.packedGroup 6 0x36621ecc6ff072a19044b5816706a20d742438475042a194a1a8c39512ca0d746c68d890e960d445e143978276059c5bc811c872b04ec0b380ed072a27bc1328bb6872b059c08e835d090e11d421f839514420e5c3298bc30dce08542e543978ca21c5a1cac35d090e10fc012847d05ee4f9c5e18bc70ca2169438091ec86af3e9c1ad8ee48277121c23a83570ca60d5c0768d591aae059c08e848708ea10fc012847d22721d2c09d8a5f0402169451041dbaa5e07ec0ff8a2c827703b46ab8d590e9610c423e8475087e121c012913906ba076c21683e907c604ea0edc34f0686076a09dcf61090e121423e8029085a51bc1f3867702762b8a1abc0ed1ab2355c4b28f7106ba0d5c3a58651072e3d821abc35d02ce25940768f71042a0e546ab8d59087a435c24384750cb2207c5e68356872b03b46ab89651ee2356421e90d706ba121c23a86150cb212dc1abc0ed06ba121c23a847d06ae10c49e78f11052243ec72d8ec9027e173a1abc1e91779085652986151785059e4b280ed06ba0fdc0b383571ee20e540b38214872b2f0c30a87bf15090d5e167811c86a3121c23a843f172e194a15bc0170052038a0b3c11d01da0d740b382b705ee1bc41a8835715861c945e943579ab20ff46b3435185ee0fdc114847d07761d2c381832506521c046ac897505920acc16142b782ce0d7415b83f70c8210543a58701178d0c16182874b1ab208bc68242b7823a03b41ae82b706a20b3c7b0435182ce03b41ae848708ea10fc012847d06ae0ff46ac913903b73db421e85870f72005c21e80290876038c072938103b62ad454b832f89ca2a72182cd57045e340a15bcd5707fa358a08ec2b7023a059e37286ff090e11d421f8017087a009423e8029136647dc87583112272514208ec395056e04741a889650c820d742438475087e10ec1ec81672072195c30f83a915161f145628acf149628c42d5832f06e21b84182416786ba059c5e343d982ce0d745e382b706a2190421e87010e4a105486b439582ce271c15b835d072a0d4c5e3439582ce0adc4e3811d06ba0fcc985839506a6299a1cac43d0f86296c2aa8a5709ca29541aac6ef07b10ade0b3835106ba21940b388af06b904760b3835d023a271c3cd835d01da059c08e89c7056e1bfc4e086e50f660b1c4ef8d570f450ade4e387c513b504760b3835106ba04741ca8a11056e10041aa42b786ba1ecc50e8701090e11f43a5831b056e19d43e2861114310e5608e816701da0d74243847d072a26745e386ff0e9619dc6ab82a31b312676320870112d710543a5439586a203b41ca8344823b059c1a8835d023a21965e18401890e11d430b8652868b0aac57c41c785423db208ec35d02ce047417c902d11521cac1928ac30dca2f1a08ec34506ba03b41a8816710ca11d400b811d12d6027c05181c7133a3d845db8f21080227ba4cec37906ae28da4b5c0ed06ba121c23a843f004a11f4328896b16860d5c1fe8d571ab244e47b687c9090a11d40148b67012e074ca80898102923b224b5c35d1ec21a8c7d3435386a626ca08ec345090a00a409d8bb117923d8476c82a1141e267408e896b012e24425e4c47d0052121409d848716860ff45e48ec90c220d6c33a8a49141e199c57c4bc987fa3b241ad87c514952ec65d88bb706f228dc1c28a1e976f098c7b04bb193c627ac1bc82a11ec12196149867910ca27bc5cdc7c514092b8e7ba8ec905560d6c507435787fa0ffc7884215890e11d4329416786a203b4243848508ea10f410a834b02ce0d5c216832506360fa41f18ae286af00a41a8821502ce1d3c1cf8485076604e413080ed08760d5c7b48ec916de0e547ba84a50c62012c15591bd141e04744b54b6f87ca42fa1cac48708ea11f433a860d0ca50d5e1ca8351042a059c3a7839f069603b41ae8487090a11d421e835708660c6c1f48ae38e6e435c3294357890e11d423e840f06ae194c30690bf0ce90d5e207848708ea447c1ab86530c2e17521cac0ed06ba11f438187011ab225d43468d9c82cf08541a5835101da0d741ca842d076e0ed4432876f002e2b8c0b3874a95c71c046ac826317a9219624384750c2e195a3ded10901b91c5605d89390f56250a1cac31b064a1d2c1ae80ed06960c841f48431072a11d412491b305250e5624384750cae185c5ea8475002e09248e98678842b0e544ef821506ba1eaca0e89da872b0e5410a80ed0e020fa4216874b076a355c13189bc872b08541a880ed06ba005c00f843b06320c441a7834d0e96276c21887ab0f86277c4e8839503d2189c03e845e842b03b41ae89dd0f6e1e943de89db13be27441a78bb704290d461ae871506a221941a7834b17362772432c35d17862194457c9c70f371efc4ee43518e2a2dbc4b280ed1ee236246c6835d090e11d421f8017004a11f401491390e963eb41fe868d1fce19c439290b7238a1e6c4e3835101c51e6e00b8029069a038a182c5bf115e0c14178471596de1c541ae896501da3dc46c48d8d0e963eb41fe847d08ea10fc2438025227243445d88a670d1a2f1c3e18fe70e4a296c571879b238a155452a84e514ad2ec64b280ed1ee20d74243847d28de19d43468fe68e2b25940768f7106ba121c23a87150cb212dc5e18bc90642092c5d84bc981da005c01484330216078454c4bbb828e47725dbc1e9120d)) (q (ReplayFast.packedGroup 6 0x744b9835d25ae1efc4c7411b821600744b980ed06ba1eec3e387af131e26044c993170dde25ec27989470b4e26040f288fc821700744b9835d02161f144c5410b803a25cc1ae810b0f922602085c01d12e6042c96b89470a5225ec2428475087a10eca69831709ba139c4be410b86ba121423a80170052263c29c87bb1316147c897401d823600740f081cd08ea005c0f4809d01da0c1414d890c803b007408e810b039a03b41ae87771e0a2ae43d88adc803b046c0b6801c823b046c00e81dd03b20734076835d096e1ddc297811d156a254c2798a8c823b1f0c49c410b823607340768ae9069e11d400e81dd06ba121458b85311e0a24fa00ec10b039a04741a180290236007400b9208823b0d74076847502160b7c08d908b039a005c01480dd01ca094c1a6851f0dde1dcc392811c8217073408d80170052078c06e921105ee0d7408582a30e022b0c39293e7096d0a8e1a191f701da0d7416f811d839a03b41ae83c9054610b2085c11b01da0d7408e80b302160f2416f42a388fa121c33b82d5060a2bd20e6c11b0546046c20e80ed023a07340ee82bf918e24320e6c2bf02360474207841d06ba121400b847d005210ec06e80e504a6079c08881cd0a3e43dc2b2930b0e290afe08d811d083a03b41d888c706ba47dc2d242a3875a0ecc1da825386ba005c01480dd01ca079c28f84b68487268c0e24137a296187a08dc137023603b41ae8487087e10f423e8ab705be4d3c1e4825304860d3c372842f15860ed41db875b0e4a0c8433b90b905b20b741514243826e0d7407682df08fa121c9a78ab70236121421f843d0052090c1da83a3076e1d6c190813900d6169c1cb82bf1301090e1ae80ed05be0f2423e8487269e2adc09b811b072a005c00f843b085e4e0c18b8243073a0b8c16a807d0cee1c943b986ed08be561a1cec39502360d7407682df079210bc1219383026e094c23a8017087652644c6956b072e0c149c6809e872f27ec3e18a0484a70ec4839413781da0d742428475002e00a409b834305be0f2421783ad073a0ebc051813904a616942e7826f0c0a3bb409f8e8084a747dc09b41c584de0e5a09bc1c5026e0d7412983a1076609bc2d243a186ba094c34b81c502363e9c39e8a3315aa1eac56e8bbd05c640b45c2425386ba071408d852706ba03b40e2811b0b4a0e8412943c9890e11f41f294e6874310649d8425381da046c1ae82df038a169423e8487026e0f242ea867704a60fa421783a114961edc52743c985ba2ef2151c3d90545060e21d8fc31e723f847d881831ddd07160e2834f002e00a48c342df85be1a5c33f8fce85bf3f343458fea838b147c1a78137090a11d40e2853102f210bc9f5886a838b121409b834f05be07140798a3c838b121409b834f05be0f241d983a1026e04f41fb81c484af19144ff41c5820603b41ae85a700d610dc21d8ab9148626bc4fd93110c923f047e68eed0936095c09181c510561b8a1e4c35d085e0fa403585a715721e9455e42df82ba057c0b0842f27d60f8ca084137802e00a44c681370a3e039209bc48708ea11f416f898d069a121409b90fb005204d49d9811b072a03b41ae843f002e12dc0729085048a169c26485cd25a62b0a16fc98d023603b41ae843f002e10f401480e50a3e1034264852b0f6e1e945188ad907d2425c9c183c905be276c2e68201158914ae1ae843f087a28cc56a87ab15ba0fa484b938307920b7c4ee85cd04022b22206c11b06420d744c680170052039428f85cf10a20944206836d0a4e0f22190c475002e027417180a282370d7400b802908620c849e783ad076a046c243847d07ca0fa433b8345143a1e9450d432181da0d74243843f08fa10ec295843306420f941f48677068a17cc50e8a170cca3dd434c8fea8a5710c4076835d08ea005c1a7834d068614ac4d188c70b4b28243db8a048a57005c01483b701b9047623a801702390f66137890c872f09b4740439581da0d741a8c3510d221a5c7e543519fca1a747e64305a76e09d447d42a39d02076c13689bc8277291c5c640ed92ca03b409d835d0d463f2a0b3c017003e10ec9f4940a8237450c21940ed82ce121c23a811b0ca6170c501848708ea046c32985c302ce04ec076835d087a0d4419483050546435a182c35d096e0e54218909503ce0c12194c64108290a8e243847d064a0ca49a78d9d05660a8c2ea4395890e11d432c839f07660eb41ae84b7090a005c014873707d22a642194351890e11d432c816701da005c014834d06860c141d980dc860b0d7425b801700521ef208dc16701da0d7423a801706a20c1408d831906221d2c29584310cf2047605181dd013d046e0b3813b023a0d7416582c5140a278c48687c3023607a44fd4305890e11d41a88657023a08a40b3813b01da005c00f847d08760d3c857861505960b141ca89e3121a2994a3789f301060c121cac167069e1bfc09d811d01da0d7416582c50d1a278c6cc874b28dd0d460b3941d01da059c1da8b45023a08a4328835d087e11f421d861f06a217cc95083e502160e541008acd0f562b121caca310f5628d21a8c11d045219449698167076a03b42438475087e005c012847d00520fa4392810b085a0c441a69139238a038a0b3c13b02ce0474114835d072a0e5c1a883d9178e1c045e182c50d1a1d2c3288a1128fa) (q (ReplayFast.packedGroup 6 0x21bc202893110da440c46889350bf61c2a080c42f123a0b1c6ab801d0e0210fc00b843d003e1e2c3c386cd09e21f442ae85551272240c494810116ca06bc03f88fd01aa13944924409885e244448e82c71aae24fc00e840902022482278c91d058e0074217848508ea00ac00b801f00521f9c9ec81db0dd224d429889250cce14647ca44099222247416383d1003a11f400f842f090e121423a802b002e00a427884090fce4f640ed8675126a1e7c33389191f1a3e6c1bb85731ec20ef47ca4409803a1e8421d87d112721b4419d840910da23445b4870a89e310bc78c8f15087636cc78941018e02007c014843b08ba117c278824700f615742aa81008ab3086c30985f089e310ec3f3861b08b90f3654b83cd09e613c455a43cd92a60f344ad44f589ea25442ac894e89eb13d42ac84eb151913d654e84f1151113a627485a5153a13d455344e992a6256c27489508bab121421e847d0876136426e80fd0ad1173e5c289e68b8f10f421d80fd09c1169627684eb1569156627384e312a514e623a8017013a2e0451f41bd8056005c00f8029037914ae0158017003e00a428f41bd923a4f640de88f88a4f027c15f451f97424f6212bc4c904ae2822264c6490c8e2b22217c42f099209145b244df8bea00743d0843f087624c430e86450be6197435244c9887610fc21790d5126a13242fd85f712720f6449844c9885e10ec21f90d5127e121c23a84c905a6243432c86491fc9132649a848708fa244433a86671fcd12de3228930885f0aec483893f09920c3649c92590c0e2334889830d16c610ba186c01d0f4210fc21d830d041e084425b8911126a250c81b865d2625132615d8167066f2d944838017003e020430a893103fe0804486891527ce0eb41d2891d12320cdc1e7886e896f10fc21d820f0422244481c8934886f00743d08a811476288c1be8152885f0cfc21744238cce2b4a20cc665142d0fb619b842310da10641f68a4b085f08e485d925888330cdc20c43ed866e0c3410883ed06ee2922211c8d11072496411c8211159d10661e7837707d9103e2fa801d0f4210fc21d90370c12197453d8ccf0f01103681687e087b310fc5cb43d7830a108a190c31f064101c61f48070879b13bc5a343c98c7224da1dec17311410eee1e683d682270fa408943ab86920eaa1dbc28d27c50ec63d9906c875f128ca1d43a1807650a21cec4b10b8d0e5e0c0930e872b52aca724353894e4e621a6c4771a410c8618b94b885b311e493c42d58b3215620f4c14f282d076e21f843b09bd046e0ed89d51386080c4de40ed823603b40f48a2114a62d644d286150f2508660c68eba83d347dc08d41e584262442085c10b03c207a447e410b8056005c00f8029130207749ec4071890e121419283e300e103b61fb835d178607940768a850c2a2d62076c1e515922a144d289dd23ee080451940eb81d6427200ec0ed003a042c09e80170052039428f80dc81db47dc00ec35d003a2f0c0768219003a0d7417b86f110122f1a10cc10b027a00741ae8017005210ec07280dd21ee086429487c514ae13a452d4219821604f400b802901ca085637781e3887a132a076c10b027a00741ae80170052299c0f182150a5203941ae810b003a299c0f1852901da04f400b802901be0d1c378813d212a11d400b8218842b10f43dc821484330eec05182d4842b03b41ae810b003a299c0f1813d002e00a45e390db262d078e3e48ab482372f0c1ae410b8236042c10a81e302f24f9a0f1c21503c6046c085801d01da0d745e1835d0a5a0ef437890bd04310b560e28a04842b00741ae8215178608540f1811b02160d7429682a38f922efa10cc219157a1ebc55a42198f8e1ed456c421584320854085811b0a5a078c1ae83530f92274210ac2190dca042c08d852d042a16e40f180ed06ba0a8c3628773077e076a151c6ff087e10f43ad8ae9040228a210cc215043228cc5428201134a277210cc1e503c508560f1811b021603b41ae8215087e14b410c9487155e1f1c562421983b21f24557421583c60d7410a87bf159108561ae80ed03c607645e041e3803a03b41ae843f03c6173421a86ed0429078e00e8a5f0236042c00e80ed06ba08645e182a3138e08040ff8a2103c627ba151c01d0eb1086621f843d0a5a296c3d887c314de299c3808ae90eb605ec1df8d91043227ba08dc10b023600741518a6b01da1ddc1df89ef077a288485c820314bd0a8e00e80ed06ba0a8c21a8a5f12c61cec7f285f70c062c92151c35d01da3c1400e82a303b2297c16c89c7040207fc16a42d98c36294a16ac9ef0772288208dc1e502350a8e1ae8739003a2f0a129c43d08762c220f2c7bf06b9046e085811b03ca03b43bb83bf06ba094c0e28b9a84a703b40ba877683cb046c5e0835c839b10fc0fd81ff14662b2408ec6f50b99046e085811b023a07340f1c3b927cd07360e68a3301da0764564820113b9076621f81d8839b2694542411d8236282408580ed087e04740e681d98dce173208ec11d27cd073608d8ac91412080c519411b86ba1ecc08d411d82ea071208dc10b01da1ddc1de83bf0dca046c3b88725141a28d41018acc823710fc2e6410b803a03b41ae89730216046c4c5811d0f821ed44c789930dca1c943b8411d8236262c08e91f712d904764c0801700520bfc06e811b1316) (ReplayFast.packedGroup 6 0x24e21a5c06512320ea458042f385f2246214ec0ed046e0d74a55806506e20a743d382f712290a76032808105460efc14e42a381da08dc1ae94ab00ca10fc21e832f1aae1d543d382a30de22aec179433786b63b32151c32f087a03b411b835d2956019421f8d570eaa3d843d381bd035602045c382a30dca076455d834b13d50a8e197843d01da0d74a558065087e355c3aa8f61170e1e9c3f288090dda0a8c1a589ff066e0f4c4c2434b870a137c3238a2c866f27ac098899a854728c41c28a0485330f541e78a5084d30a8c4b48a5a837b06f411bc1e3125906f604080ed00ca10fc21e835d037a0efca5587551aae0cbc48e41bd837a09a4032843f087a08dc17c872b06961b3211bc299046e08e4179832f859a2432179cf61121a0dcc48c429981da355c0338d5113423e9a11bc0ed06ba52ac03287a7053106f613480ed00ca1c1c11b835d037a354440487e4846f1c1c3e18236837b020407681bd01aa24b4277892482270f3454b93db022509a603286f10dca1bbc00b802901c62a5c9ed8113156a138c553411389de0cba040c0650226020437786e50799020613480ed022606f40fa8d5100ca121423e8809125a23f44a182f301023c3c6a942f3887e10f43aa83830d9909a649681e306b908e6076891c846f03b45df8a5a83db1b4c2fc870a83c703b43e4891c830f00ac0148017003e4f640328485087e10f423e88090d9a250c78780811f55044e032802b002e007c01493d927b6085449484e3124903b6179823700ca24941d181e301b20d0c08988f901da0eac21689390fb613b42ea892881db0bcc03281e30686044c4a183a3046e249406c8187066e23f423a8017013a121421e847d08760c8c1f3927728f607b448184e10a5203b449441e38746019411b89250dde0cdc47e82f308ea005c04e8487087e00ac012801f08fa00a448a81e30a524f6411c83b5064a0c6c1f1913912320a641bd826912190ed61d18065046e249437782f306ba10b4188834f101224e43d689428747019411b89250dde0bcc23a8017066e02741da890d03c61dbc463418780ca08dc49286ef066e23f41798475002e027421f843d030e0ed448683a304720eec21983250d9a1d6c12843bb86321d2c463423980ca005c015801f005208e21d1c3370052121403283a302720bcc23a8017013a0c4418d84330ece0eec6a84187887e10f4218838308461b34188818688470c64192842a85e711d400b8337013a08dc0328487090a10fc015843d003e11f401482bb003a1f3c3ed8429083e2f6449293d9128623f4377808107061b34381934f1e1e0bca1c1c48500521cac3a9813910a10d5621e835486971bfc49c433d8dde202219bc065046e10f449286ef0a5e132a15fc43f08760afc2f64237846e0072186c4e5127108de032802b002e007c01487db0fb208da179cb931b850206040834a84731f6c3ec851e845b19a4211421183c23e24809901083c3409ca188f9c830f0c6c215410b867e08442ff81870471020629e853f0b8e24a2032c1e101024fb40858065066e24fa0f0c10b0619075621e86f7099507263228a9a82cf121c23a929d0ca5042e0328907127e00743d0808100ca04741a1842f090e121423a8017003e0bcc16583e5121a281c1d6929d0ca612dc49881671f5e1b6448c83830e4223f408580db039228fc0f08925120601f447c85310a320cf471187471b7208b44dd88e682cf11d400b89cb0532055c04e4081803a1e8404081670bea24e448a815309e2019408e82f307ca245449f842f090e11f41b7837d123240b40ea44f181020c360328907061a24fa200c3b30801059e03281668803121c23a865908690fce5cc89d70c0e2b3a1f0c3e10402191451943e18c8a27721a5c54312050afe2438017004a007c23e80290876088c3318670823b241c167891c8103019400b801f08762d94040845d0c2a01c65af890680cb0194038842f16dd0196032893f07e6040425b407f887e0472032c071003a0194243847500fe194c08083e0852f10fc21e82f726c901fe2178475002e149c217807f08ea005c14b81750139092e4f7838913cd01fe217829508ea005c04f84df121901960388217085e0d2c12585f50c460f9449f801d0f42121c23a8017003e0afc32986590802186449c807f00ca2454278836f073e55a4390891889e30f9400b801f00fe14e414942bf842e0d2c125862307ca11d400b801f057e02745c08539027a10ac03f810b0c362e8215fc297057d137e7d782771ccd102637f87010fc10fce00e807107c3085c21787e107e60ac21eccaef058f17dc2fd8ac483cf1c8c0d7c3e124f903b62a28b7a80e311f424380ed0cee086c217893f1286244449a801d0f4a249c47788b511a21fb449881010fc21f7c49c86d10bf61c2c93e8341122a23e417b86f503ce03d40388a068203185c1ec40ed82020fa4076878f058e1f4449f81af12390b1e3808101063610fc21e83e901da1e24366878d127e13c44884101803a04043ea87d30a55086e21f843b1729040649f801d085e121c0158017003e11f4014891d12220b1c2048101035e076c3e88675126a4f643338f8d0b023e6a0d7c911058e0f4400e87a1090e10fc23e843b12721b4419d81af0cea086c2f885f50c261834385935709bd06be19d86d1003a1e843cf891906ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x743a98a850e3a0cf428a87a10056121c8ef81e714f60f8c70581db0db227243a388dd2226249c0ff822f142627c416b8f7283b30854543833d003a121c23e8a7d0ce2199470681d923be0f8c7f541d98cca007410a833d05c62b0c3a98a850f4200ac2438475023a04044e485fd030e3fac32c822f0d4a3dd446082d72226249c50941878c82076208ec33d042a0b8c561818702390cf6243847d0e061c049a78a7d150e19946ce411d9502145400e87a10e3a1d4c54286d10e8e238c468925913920474385927d0682288c06c894c830f085417183eb0a520cf40c38a7687d72a0421f8641211e17d43798215003a1e8454283eb00e225dc03f8a230726054a1f5c01d090a11d421f843d150a1f7c5959097086d079e10a81e707d60b0c6c683e287d7079c10a861d0e060f8e00e8a7b0c8a2a14377875315860b8e6bd8ab710ba06ea0f3c215003a121c8ef843d08763f045408a7b0c023f940f382d509b251a47ef4215803a1e842438475087a08540f284cb03aa194c3748a85150229ec511860102a60e4c1c4839112ee294c17189f087b72b443338a1a87b315cc03743d38f0e137418f8ac2879f0b5c1f543cd8936537c9598446877f0b3c1f643bb83f628ba07ac6f301e90896243843f075a0892171c02b05c60ecc9c340db81b614dc0ea43b58f0e435a0e6ca09039a27721d5c1c915210ea63228956874710d408d438d871a2a6c4c7851b15710e36ac2879912f50e16015848708ea0b8c32c42cd802e00a407182cd22010e0e6d98ea686f74efc75f43798c2a194a166c017005229a2161c43f08760f6486a813a822710f421d8113152e0f3455a84e327022a9a15ec2c3057a0b344e34369887e18542e242c985f21cac1b442bd85920af45084373805610ec22e845f00f2187a1b4c6ff0dca2b0a098c379146e04c450f435d887e521a1a5c01700520cbc06e433b8876117a197c02b08760c3603b845e85e7121423e87870ac50b4e53582cf13b906f61698a6b037a2882169c2d314660e1450442d3871a092a151d13d1f4d0a760b195548533271c51081fb13dd09a61ad89ea84730b144f1423784d21f941ae421b843626bc29f89a88437150c2a28a9c8407276c0a989c283db121423e85d50ac5079e313821b0c39020621f843d0101079621e946c837b0bfc1c8824a835f1b4419d95670e15061e2ea8ba2823b10fc21d85f50bf6435453e40ed8c920b2c3534071887a1bcc1ed406589ca13cc5aa402b80560d740768065123a01c43e289390dca202418893d681a710fc21d855880e300ac1ae80ed123a1ecc4a1402b8056019421f843d0f421f5c3e6823900e21744069833b023a0bdc3788187037a250c5c983d5035e10141b781e30f4e1b3438e878111de23440f6829c83c70c64a0f41bd8ba210fc2fa85cb07b106be434911310da234411c83d501a60cec03887a10e161aac3328780830f047411c806501da06f208ec02b00ca1f344a180d300e2174411c802b00ca1f343d083d5023a0cbc1a58723122a2e4c2fd81ae823b034c03887a1023a24540c388ef11a217ec93e418784720f54069833b00e2174401580650f9a1e845c989190bf61e0493e89bf0d5a23341c288b1121a17641d481e4823b08e41ea80d300e2174401580650fae1e8448a833b087e0dc44df85f526120f62069c02b00ca1f5c49c4071805601943eb80711271020617b86f10d9901c60698081126a1c0c0c3811d047200ac03287cd087e10f44a18915120e0f543548b7105f21cac36686ed00e104760c3811d0e0600ac03287cd090e10fc21e847d0436183433b8bd90eaa078c48a8931040624320f1c23900ca0ea41698b711ec1047611c802b00ca1f343d080ed023a0cbc10d834b1286245432e83cf03cd06f608e8a8b065d061e01580650f9a08e438186f1087e10f417b86cd0e560a6438e87a10876061c46691131286105c3c0844f1221061e03287030de210fc21e82f70d9a1d4c11c833b0f421c2c36a82511249020601580650f9a0202069c02b00ca1f342fa8081857e24d2015c0ed123a00ac00b801f00524f640f1808100ca06f42978925087e10f41ae875f0ea6034c48a818706e2246417c86cd0e0a1bfc1868928830f019404087530ebe1d9c0c341bd81020194242847511fa14cc377823706ba1d9c3a980d3122a0e1c0c3cd63030d04c61c289ea81a7019404087530ebe10fc21e82f70d9a1c1437f84e9090a11d40698a6c81030204098802b0052005c00f93d901da247423a809f013a01943e4835d295606f448a80d3151601f45b241bd81da24743e4835d00ca005c23a809f013a0efc0de8ba10dca0a8a0dec065002e11d404f809d077e0d2c1b881bc854703b448e8065087e10f46ab8f610d9a0dc43958918826303b448e8065002e11d4040809f013a0efc15d926d0a564f9c3bb8ae90dca24543d0894315761de41ea89190e3a04c2040c0ed00ca10fc21e80810576247429586ff0dca08dc1ae87cb12862f641ea86cd0f4e1d5438e872b123204c448a834921290a7603f893082630dc44558fa71f5e21a434093fa810303b448e80ed046e0d74a55808100ca0a8c1df81311ec206f67d3869b1f5e01843d3413180ca020415180ed046e0d74a5581bd03560a7417987a7069601941df89190e5604c455d836912061b9449883d3130a) (ReplayFast.packedGroup 6 0x223434081531f864ca400e802b0876164c2bc85851e5a3ef47dd81dd2899054e02e849b02a5060e032802b00ee017421d8fc11d02126c04987ff100221d4446815388862d4c25a40db80ca00ac03b898d01b603b621d806501da117c7dc805d02a639e49818cfb0ffd054e21d8fb9003a00ac24380af01623cbc7b5853b18c621f47e4881506a63ffc7e7410b85ee007410187e681b703b403f8065005610ec1b9845f0e06042c058805d01b615bc0a9849b106d054e21d81138d363da2085c2610876042c73b80db094215bcaba410b84c2017424d810b088e21e444784b50ade036a085c001093610ec06d856f083640ba06dc2f7090a11d4089811d01b503b6130805d00ca00ac21d8fc11f9a126c22f807701c63a040768443088e1334000851d09d103b687a887681c710ec7e0801d0056121c05780b11e6e3dcc631868f1fbe0d4c7f540c185863f9202ec0c100ba1744032807f06e50306071848708ea196401580e3003a017410a816706861f9c23a84870ca6054c14b87e10f0a10ec3c388a50ade1c740ed80ed03aa03047d3810b012e55d473540c183aa017423a848701c6194c0a98297003a08540b383430fc21e1c21f86f5087a425c01587e70496077ca33802b01c6007402e821502ce0d0c3f3843f08ea121c32986f5087a1f8484b81d50496077c04b8153052e1e1c3c280650ade0d1c18983170b9618640ed843b0346030416b845f030601640f140c181c600743f387e104a600ac0608059035e252c07181e506ee257c16981b31e21092e4b9897106ee263a0eac05d08ea121c071865302a60a5c00e821502ce0d0c3f087870f0a10fc37a843d212e019401587e70ade0d1c18983150b9618640ed8485002e00a421d813d0272037c0ea845f1b5201640c181e3044b0b5c159421580ba11d42438065003a005c01483b70772555419780df0056017400e848503aa36a405e41e581c6174452783bf1389078e33380e30ba227041ed83bf142106be07185d1136e269c1df89948217038c085801d0f42262c4b981af131d054e23a84870ca61bd400e8319081208940b340e380ba0bdc00e80e30eca078c3d340e380ba0bdc3788809021603b42e8848708fa0b1c3388fe51fd6038c03f8a8b0c3d038e3328a0c80bb042c076801d005610fc21e829901c6054c6c88d9500ba1d5404b815d1f5e3bb44ec826882a7038c0f282990ba20074015848708fa1d8c3ae876503f61e9c404934f1b3a52ac0a9808283cb019400b802906aa08520a9c1dd05ba108a071c02b0532054c04b805d00ca005c014821508ea121c32980710056025c00e87e7070a0ecc149405d853204f408580ed0ba201940158017005236446ca82c71d023f94125861f00ba382c03b80e30de601c40f28ac3068213a202ec5d102160b1c7f280ed053204f4125861f08763f0421f8017005201140188d011006257402e810301c61bcc2e6424b88763f04032802b045201e470580450062259c6804153821603b400e87a1140a279c50486d70e9e0b1c93e815311aa0dbc12585cf113a0cf486f89fe867b30945c142c78bea10d416341db8bea019401581db17320b84165c07904990a661a580648487121c23a86ef0de6194a11bc43b08ba0192085c10b0c82019421f80170052173403f86f3042b0cbc071410b8ba2042a101c6f1101208da0fec0650eda00aa08ec01d087a1bbc08e84ca83f71b2c08941d9890e11f41cd410b86e60192076c26101da202c08584c9037b098423a801704d6090c7d7410b81da0984405801d087e10f41378d911b2a1d549d840f5803a10fc21e8d8d1b123f943aa82851f5903b6130848708ea03b432c833d01db09840ec8203087e0d7461285cd00fe03d436780ed06de06f45c1838081db03b40fd8a3081db0b2c1148261003a1e8421d81fb067e1bec0858a33144a235446788d70c92231444390b51f823ebc7b980ed152a1d3402281fd083e0a6490f8bcb0d8e102a101c0650056080c30c876c84070ea410a801d0f420e4403f820287230d744ee839100fe270a1d4c48708ea098432c833d84d60b3e00e87651ac6359c3d3421584c207640edc5f52a5907662fa843483af0d1482a418783ae14da041c22d08322872032c08314e201940418a7116ae00743d087dd0fa21f5c5298a87150a0f540ec88bf13920b3c0ed8a7d0cca17f498988f1030e213a0edc609057d076600e87d7150a1f44543871f0fba294c1ea848708ea11f43298a7b0c8a07647f2821503b62724167840f142619dc3348fea842b2a1c243847d14fa19c43328fea83b317d42fb82bf14f901960328a80823b1d4c561410183121982041c3a903b2040410a8515003a1e842428475002e007c19e811d05c62b0c45f871d0ea6020c4e48a8501b20354511853712ee1b7429a87d10726294c54383d515d50ea60ec8215003a121c21d91df067a0f8c1718ac31f820d0453984d11fbe16641794341803a10f423e843b09b2137407e878720f9079e1d4895e820304040ecc6f30dd2079a080c215067a0b8c00e8487087a10ec56181d90f0e1364539810123be0f8c0ffcfc109a23f7a080c215087e10f40ec90971476007419e82e315861d4c54287a1090a11d408e87d302021f4452989c916560b3c51186dd2151076619e82e315862a1c0ec82bf03fe182408e41ff842a)) (q (ReplayFast.packedGroup 6 0x19400e8475087a10ec014841508ba2b0c30a83c91fbe16642658fd7098a2a6c015c6d9152100a60128071002e1b3c00f8065003a121c23a87e303da0d3c7ef83790e31009600b86cf003e1bfc20a8ac30a7a019400e847508760094268845d1f8218541e44025802e007c032843d087601c426c845d1552185436c8aa0802f007c032801d090e11d421e847d087601c400b87d108ba185430786530ce200a429e84d9004a3f047f584d11546199455540258052007400f8017090e1f4423e8065087611743078671004a1344a9b8fc28053007400f8017090e1f4423e80650876117430786710e1a10f40158029099616647f086811f9100a6014801f00ca10ec22e861500e20cbc01581e709ce0eaa015c01d003e005c24387d108fa019421d845d0c1e19c423a80710c2a194c2b78fc11fd63f34252822d25fe12d2014c01d003e005c24387d108fa019421d845d0c1e19c423a80710c2a194c19d856f004a3f047ef8feb1f9a12942cc859d01c612d47eb8f371d022234445814d100221d4a20808e804b007400f8017090e1f4423e8065087600ac22e860f0ce21c3430a80710dfe121421e8257004a498426c84dd20fa167418f832715861cdc1e780831f863ce47e78fd9231626c2012c01f00ca10ec22e861500e2009200bc02900e2007c032801d090e11d411b86150e1a194c03c807700fe005c0608fdf004a01c402e84eb09c6079c06c81c90101030623a8487003e019411b80710c2a194c0158485087603042688fc100ba13ac2b8857d03ce3eec0c38f2c8183007400f82370e1a1bfc032861500f201dc03f8ac30e3a183c2fa80710f422aa454e8aa1154615c432285ab0e8e16fc43388e280ff00a421d82f71ae6360c26880d280ef01e400f86ff003a121407d82f3158601dc6cc4079803e1bfc00e843d087613641e985d48053007c032802b087601e430d8462804b2aa43228aa0802f007400f86ff0e1a2b0c179801700ca185423a848700e2194c242843d004a11f4014811b01a60304265807f01ba05dc9e2829a81a7289c55082011399030623a848700e2194c21d808107c207fa040caaf09c62a4203fc071090a11d421e84cb01aa14da03bc071003e0194243847505ee0c7c18886b90e32196c30a86531b220f8402e8683154213ac0dd83090232079a038c01f00ca0074015848708fa1f2c3ec86e500e2196c03b860f0ce201fc17b831b063a36640418225023501fe00f8065003a1f5c3e585d50dfe00ac21d811d061a13d203bc01d003e1f5c3e585d50dca1bfc03b871909ea0c4408e407780ca00ac03b846480e3007c37282c90dfe019400e83690ea20b3c32880810261017655c8645155d007e032848708ea10ec03f8071003e194c305845c803f01c400f801d0fce0174032832f12b22b3c00f8071003a1f8412984ed154501c600f807f00ba0b3c0388a6301820bdc17c8a2f06e22922060c05d00e20304558807f003a1d74242847d0f4e20243828f0f15a62a8c29f8d84818301740388acf00fe00743208355082a2a4c3d3870509ca2a8a038c07f003a190438184150f4d007e03f801d003e1f6c3b180710e060302038c01d003e1f3c03f87630fb600ac03882dd010607ec0ec87a680e3007400f87cf00ba2b4c03f87650ec61f6c03880c183f61e9a038c02b090a11f43828f0f084636140e8821a803f01fc032802b090e11d41c280710ca6030406980db003e0b2c1f9401f80e211d4243807f003a194c06080d307d21c041c2843f002e009400f8029087617b43318785063a2b0c121829901ea00aa06dc07108ea121c03f801d0ca6030406983e90faa1c041c2802b090a10fc21d8d8901b617b43c28ac3048614c47ea838d01eb07742008a3f0599036e03f807101820fa41c2805d005610fc21e8ad1145e036c1b7839306fa2b844c38a4903ba425c12182cc81b70174567801d0f4201fc0608a2f24fa233c853833515a21b4417840d380fe190402e8065003a1e8421f843d0bea170c3059097159e2b445178a490e420df4ab4407180ca0cbc03f807101830d0c24384750cb20eb40b3407180fe00742438475002e00a415b86530fbe01c406e407f80ba019406d80c100fe18640698a011582191c0de407f8182036c02e806501ea182c4eb80650c16280403f83ba81eb030406d8487087e11f421d861f01ea095c7e0811b0216054c0c18f730276039c81b4183803a00ac243847d05ba107c33b8faf1fd609ac506866913c5054e1a181cd003a121423a843f087640e43ea813b1ee645e47d7920704d614c44fa815313f504ee13182391379042e06d80f504ae030430f801d087e10ec3f09039057a0b9c7b940f581b6030430f92d3003a121c21f843d08fa10ec07a810b1b223f043aa811b283e0c5407385f28217036c06092d3003a10fc21e813b05ee1bc497b8755212a042c1a3835504de25244fa84f3140904ee06d811a81eb1c94040811a8183036c00e843f087607f421a813b018203d46c683a304ae17b415f87850101054e28c8fd681eb017406d8a010586030407a84c881db10843f340db80ca10ec22f80ed04c200ac21d80db027a025c0c181531cee126c0d18879111e12d452c869b016a396a0d1c0ed0056036c04b843b04c204f40c181531cee017429d4153827a019401580770876024c3ff880110ea) (q (ReplayFast.packedGroup 6 0x1a3c7b6430b8bba18da17cc04b289e4f942598e9a85ef164c9df94de85eb0fec8ec42f389664d3c835812085e32cbc7e982b31dce33cc0c08b2c85cb0f0c76442d3830e3d82167c6a320410b361d094d5224901ae0358f2c8277222c259904d10ea4a449a9817f099a4814244813b12890b2e0258035093634aa164c57908350b1e259849b0122106c3ff856f29210b0e239847916b63afa15fc78b0b4e237a15ec17f053e464a00bc0170e3503de00b80f6856f005ca8d40ff802e03fa159c01724550a6600b8552852f005c60e4269802e47f212bc0172739094e00b87268497005c9824243802e494a10ac01720c9048600b848e805b005c01640d38f16168a035c49b00d6048406942038d263cd2090c6b11e721a5c79d81210096126c4068877111a4a4482a8447088a12d42a0829f0ba240fc799412182420f1475d406b9e6e090c069821504963ce431a92bf0c6a012c24d806b096a222c82693e5252211fc259817f22f63ccc8f48eba80d73cc403585730405092e699884123fd090e069849b1e224f1c3ff804b1455034e0698e4c847321042b34237853e120a116c26b2329085606982151c9a3cdc79080350506012c04887ff209a4a440bf90091d7647a4799821b1e72089631a92048437012c06d421581a6393479b8f211e6200d41418151271220044468f310936106c6998c6100d63ce4101cf3303fa3cea100c5d12395078e931867483bb20fc43a825b28c614ea0e6ccd923d103d615081fa81a703048408f2d01820734aa080c101a600dc0e6926d1e623c8479b80f5006e49b479b82730872128475f888d10824a1c99184f706b2495207acf2108721284a198eba8183030405880d381ea3792060cf11039a02fc01b80c11a92034c0688f36818307340f180c11e46034c00b82650542022460e8f4103ba07ee1ad95612425030606081e3839a3c8413b82a111b220344208259005253120eec0711d75073678881cd1a8a07720e6c1cd03c607ec78e8f130936514c100888b209a21d494890550a7605fc14f85d1283640b433941fb802e1254789804b03f618d4915806900de537c1e6817f11161744826905528364bb414f902d25f907ee789849b03f6080655984b483f73c7c9df8f12839b07340eec1fb0d3607fc7a141cd83c6077400b8495245607347918f411e7e3184446888b108241340ae80c9054209949ae817f292a09620e6c017092a48ac0e686350942080463089ab09690806445904d27ca4a4423f943c83bb077406081ff91b207b6826888b1d7d079e75e888a83c7078c75d81ed1e263c5c7b08439093613f40a481e71e32018c7bb81fd27363c720fec63506a5018e39f858b00c64ca20fdc69b1ea507b679688d9101a210415082631e42531412c41e7831a0f620f1cebb03c64fdc7898f1f1e2e10e4318927b09fa4a7a0f1cf2d03c609941ad81e58542558446c41e38d1e3caa0efd1bf231d07763478f5483b71cd41b541c989f215cc29141b3825a50ca07ac1b303923cb407a849b0d2e3cec0e88db31e650746022850110e616640e880fa839306cc07a81c91e59046608c81d98066011421c888b01020756445805f10ea1bf486e41d182fe133405390f124dd07366d98f4e83931974349849b1e62353c6a58182837b1c0ca5b41b381ea1a0479c41af85162e9a07ac0f51e5a4b5472641678f1604c207ac16701ea3cda0d1c10b25e503d62d480f4830f09ac06d4183a67e017e0198045093610e4446888b111e413443a895d20aa4a4486e926f00be084c1ee80ef04660c3c42d8821116e17642d6887f268213f40c741679e5a03d40b38f37011200cc24d828f092a4c3431a8f3102a612d4630858b1e660d4c79d4153802e0114445888f27ca04c44ae847f096619ac392805f0452054a0b3cf311e5a126c99f888b209a49ec79c415385ce1f3c172413ba48215b2098c045209a21d49b7946321b9046624d933e81eb3cb407a81311e3a0464724803125964c0a098c0f51e5a1a6c1318119157e3952097c50125e9046608c812580b2047605f908081eb3c44796811920c61fe4416822f00661a8c07a8f3b0c6a305c8ef82612a7104667968f111e62126c08c411b9e221a8479a4119948a418a085c26101b503d679c80f38d1e3c42071d2bb18c1036e15581252329036635b851281ab1d448f040d38d363d0a060c68f1e89020e0aa879c81030bd43f4407f8096190a03cc4ff031a153c44f88a710322054097800723d101de0c684ab028e413a038c17725e6141c032c0c90076495409a9277034e20ec07992110616037202ed2dd074e5232015c4d7255500a600b81610a0e0324914927720124204249803b24a614dc2ad81d32519009600b83ef183a215200fc43909f2458200ec22f046a3e5a00bc071002e1b3c032801f004a19041b4801d0b7a2b2200ec0170d9e019400f80250c820da40158257003a1bfc243848508fa1b6436e8743159a28b417b83491586337439b867115820e943328fb0803b005c3678065003e00943208369003a121423a843d0fa21f2c01584cb165600a436c86dd145900ae00b802b15921b7c54d402b802e1b6c0154029802e2b243708a32804b007400f80290fa2009403880170d9e01942438475087e01747ef86530c2a172a02ec0170d9e01da014c02500e2005c367801f0dfe) (ReplayFast.packedGroup 6 0x1fc24d84390c5e0d541a38f6e86ab18bc53c8ec9255e410a1a3ca9f18c1087e8ce821e80db01b434d8dee80db012c04684410bea01fc24d84390d3636cc7c78a791d9e00cc039806c867712cc1a3421b8a160482085c08d088217d403f83550676042c8d984951fd5042e19d83550216086c718433b86aa023422085f500fe05a419d9219016655041ae8fae86e30914898902b0036013caab921101ba17cc2e694e086bb012c0c3433b811a11042fa807f06ba05a4057833b056a49ec155880d209a2b948fd888b0a2e537a1aec35502160d7219dc355011a11042fa807f06e246cc24a833a86e30d54085821b1c450da60d191b31c090d7610d947886ab55e404684410bea01fc340810b093610e47ec803b02d202cc96084772a8238341ae8111210e495493b92928217023422085f500fe042c1aa868103aa3f621aecfb128663bba0eac0b32a82365c0d5849b08723ec40ea943318c23bbc53c8fe086ab042c19ec6810679042e1aa835d008a023422085f500fe05a401d868f1ee602cc085809a86bb0d547f5421b8076023422085f500fe05a436188f304c20d5410d8df703fe38921aac03b011a11042fa807f02d223cc13086c303560d5402280da86ab365c4aa8f9503aa3afa1a7c045125e418a1a5c68f0d463fba1a4c3f525410d1e285863d02410d0676b92ef1f350cf634d8f7486771a3c7c9432b892a3f920d1c4951fad01fe03f800d00d6164c24d84b50346222a192c32b064a067c7b141a3a09a33cc9488131a7be38e2092c77d0ce5033e0c38e6a80cf4024723400d80fe01ac092800d00ce124c631916925c6381c445904d19e63ba40b282bf0345019e006806b00ce164c6318fdd1fbe033c703803720f635247b78fab07f601c477481411195033e31a8c631b0a022424d8033020e451c48987f702fe060409893e51dd211fc0b29425026a009439880cf21ae477a006c06b001a12cc2809169111a222c420904d11be33cc948859902fe09bc9918359284e1a5c778400d892602241258629052e0034705832f05723dca197c34111b100360358089052e126c019804b0872041c8a389130ff200340bf818101863bb40b286bc85eb2064420812a85a712cc2808f0f09260224125863d02ee131c97c42bf81624dfa0d1c0d11edd049603f81250d0201ac9718e0d006e45a4445904d19e64154777927f01620d12092c07f009604940d18fea80df012ca278e290b261404037817f03024bb46f1412580fe0afc09285a900960bd401b8d490d1e0b4a17ac68f1bd10afe0358125057e41ec70642bf9c1a164c01b8f751a923ec41fd834500523bbc0a093a683bb160440b416385ea3ddc1ff8f60824b4bcc147812482a73fa43518f708277193c2f0407f80d6054c03f816303ba0afc09d82f998c639f209dc04b0c8604ec28684b305f20a7c197878b191a18a4137833c865f169c9e68ebe85f307b482a413b98c63afc09d8e40857f01ac0b181dd02a601fc0258643057e0be475f826f0c5e1b1c446817f1082541412f42f98d6a18bc1978ea8857f1ad472341dd82a601fc03581dd18c645a474d888b0966413443a8cf325224d4c71f817f099a143415f856c85e326d482a41dd82a601fc59a816382a601fc740407384de01ca03fc2f103ba0be4035816300fe3bac34d8f71063e3eb4142833b1fba1a5c3408fe91fce1e2c317833c867f1a6c7b8416385e201ac0ee82f90d360d1c0b18349050a1d140a7833b067e02c41a1c34308ee4f0a19fc62f0d2e55e47bb833f1edd058e0b1831f04de18bc1978f6f1d7e22344458841209a4c8c948835929810d2635a826f0c5e3ec41978fab067e52c21a3c06b0096190c76483471db20a1435a862f1dde1a5c778833f065e3ba21a3c245016201ac025864305160bbc34b841f1de10d0e0ae80c924522bda18fc0b1063d0d0613182a123750bc603582f103b90c7e14581630dd50bc60258c6307861b1c0bf831e83bb01ac17886970d0209bc3178fd903ba318c7e941dd9fb61e2c0ee8470866b0d4c80e42f18096513c80e93731116413467982f125210be603582f925c60cd4705433f8f160cf675f81dd11150ceea75926b22910cd6035804b0c863764317832f1c0e1434a1e86c6865f126c21c84f9253e53aa18fd3cb1dd90c6e3a2900e84870574064927704850be603592e322d2012c445904d246233cc9488e1f2886377a17bc1310fed0bc6a218f0683af18cc43f415383ae0bc40a9907b00d60c6c83d837b1d05054e0eb82f102a601ac9718dca82a701ac17b82f9092a0a3c8e8930d0dda019c31a808900d61704189815318c6381a17cd2e31c110bde03592e305ee38320a9c495051e4c3431a808926ea00cc0a942f789364efc45e42f183ae01ac178907b00960be417b8ea085e3075c03582f11b9e00cc8d291471d361fdc9de82251d410bc603582f11faa1254147930d23a21bb40338635011217041898e0525323f4a178c06b1c0a00cc7ec82f1228d0be631a82f9289e222c74d94df03fa165c75143138966094c17942f1a77a1fda0ebc1d706260bc218dc49b117a222c31a8c6306334f9418bc4b31cf90c4e0358635093622f44458b3f18c60c469f284b31edd0bc60eb8e7b00d6164c24a8f6d1a8a3ea41788c6316a20acc7e941d7861a01ac24d88bd111641340eb430d9fb2)))) (q (q (ReplayFast.packedGroup 6 0xd40e3849b08820dec0ff93470d36106c7f08fef1fd6164c280806b02da36a21bdc36904f200d40e3849b0b623f621bcc34501510dce3a887e086d3071c006835486bb167c3b18b5d11ee1364281853086ab1a3c741434f84aa126c2c284b5111610e447a432b8c6a477a0ffc49b0591071e0e3800d069e0cac5b68f731b6600d431a8f6f03fe0b1a195c34f050e36cc1958f6f006a0b1a195c32b069f071c006844100fe396c34d8e81069e39f40fe86a31d090d3e006944b0d4638e4742850702b636a2169c2c71c0d07fe13092250cf1071e0ff82d30096126c7b693c70ffe41340e380a883ff07fc16984411b663dbc01a8ebf00df22344008b4925ca01bc764434182a215d219ac63519190cae24d892285ef4b849e342dba35a3232169c00d1cb600340ff8e7a824b21dc44f8124857b012c826887501520af494841258892151c2e8812483cf0cec16d41e18b76382a0e9c1e718c107361178ed2807b012c0e6400d807a00ec00681d3035e00a20e9c341007a003419a805da012032428381772102124c01d81cb03a6037429b805d245101be53c806a801b0234220800d0656078400682d31b6601ba169c1bb007600f4800859b05a655e2037c1e1007600f48008f6e801b01bc006803d25e6098401d849b08820bdc0358341035e3ebc7769265068f203440c884102550d0600681e11ee50bde0f0800d007a00ec8008f72848f091c7bb406f80de0bdc19ac08d08820cae349807e86230bd4406406f88820bdc03581e1001a00f4840806f01622e7c76a406f801a01bc01e42f783c200f401d914d200206ec6eb81e1001a37d4025803d08721a0431786971bee4a247bb8df1048f166416941e192aa1a6c046824703c104ae0c0835b028204aa123c00d007a453470541e1888207820ecc59b05a5003601e800d03b20b0c123820125e609840228845046a00cc24d92b6858705dc01d86c31ee1091e01e817700761b0c6a48f61005202240468441229a01ac03f8ec90d0e33cc7ba880d052e2064a2e8f6e840305dc01d86c31bd10766220808d03b20786350807e83b3003401e914d12aa06163508e08801b00f40bb803b1a9200a43618089011a11042fa800d229a061402281d91d923d840c3944b1eea0a5c7b741d9807a05dc01d86c3088202342fa800d229a0d3c0c2c64100c237a4682887b01cf1a8c70740c18ec644dc43d403d807a1a4c06080e71fad046611a9058818300f4073803b0882125408c86c324da41ec960815d0182126c7028ee7006606040b3c2352381046601e80e702171a847b6403d81ce00f47ea40e78216061408c869301ce042c343818508823fac6ca816702d2057403581d587863bb20b3c0b1093611049bf847308f24f9444588bd265201ac2b7811107ae07d208cc6930d423dca073c0e702160614025803d08820464035944f0d8e0f0c971817f1c0e4bbc6ec4119809600ec24d844102d202cc04d826108c210d45a785bb0402382a073c04b02161a1c0c2811901ce1a4c630869d1bea3e647bb88450fee059c7d140e7911e257491380e682331a84085c03d011a110403f811903aa05a40578111007611049a4810a83ab46cc19580d11ee10466046844100fe00f408c92c10656382434082c303a90466046844100fe061401e81ab03b237cc7ce8681023107660f08db311b64ca42c5869b205238ac812878b05ee418a0c2c18503b2012c0c28687092a126c220907b236601ac45e944f0d8e0f0c445817f209a23641a086350621076624a803b08820764361926d2582057406083c325c637620ecc6a11a8a3d84135804b0d0e126c0ec82011bed076634e8f770096126c31a81fd03b231846f88201846a00cc95b884483b3222c447904d27ca2574948847f244e05fc9768df1031a375a0c2c495007a00ec046844100fe05a48d992c111e609847b8804b03b206144aa80db1c59076624d858b27f106164aa88d91c5e41340fe888b18c2389a085c45d1499039e3498df480e700ec36180bf266100f604684410bea01fc03991b3092a11e423980af007a042c0b4811127ca222ca6f856f269e07d41eb8ebf1f261a8c6d98335204501ce04684410bea01fc01e807302164b0423c8169243219740d58e0b1b26363c0d1805f265231842c58fdf06a63fb2039c10b011a11042fa807f02d206ac01d807301ce35144798261030a37a46fc88d905422034826884111160964630835b1c0e29e46ec41858cba076463093290b1606144aa8f6e830b18d425981fd27ca3ddc3fb906281cf01cc01e80e703fe37d2073c10b011a11042fa807f035619742fa811880e700f404684410bea01fc1b480730fee418c7b64073a09a071c82a406d89660cec18987750bba4a1201ec10b011a11042fa807f02d200ec24d864100da46cc08880af08e611e40399541048a4d3c898902b07ae006c01e955703ea484406e85cd0ade4f9c25a861f0402222a039c08d088217d403f806d236611e423980af022205a40c2810b0076126c9f2888b096a1a6c34b856f269e039c7bb81f507d2109c8d1842120ae091a036c10b011a11042fa807f00da01cc161c2c3258101ce04684410bea01fc0b4810b00da02ccaa092c108e611e423b849b27ca039c445902d096a49542b78e050096126c21c8ee7006601cc71b406d80da1a6c04684410bea) (ReplayFast.packedGroup 6 0xcc1178a152386442a1dcc491056600341dc8e910777453403843b989220acc1dc8071001a318c72743b98a0e129c248800d1b4e056c6d48e9909a215ec13188d9065e0a84406881108de2104451854904b205fc1ac924c868f18d42488303068e0ee4044824b001a0eec1e4c9551c290eee1d283ba878b0eec1dfc26301e90eee0068ee4877300344aa8dcc868f0c0c00683b7229a00dc6a48fa7068e086494888111146099419782a108de07ec8628eba868f003418183b7006e35247d3863509220224125914d1df63d2413b834707190ede0068e7887670a44912421983120862181cb6d06050e9602583a4875b0a4c60b43ab828e44d21d4c04b001a0e9e79792311f910556064815524110bce19d82f2874b527c8f443a3806a48ba039c073073700347e3439396924b9475d41678066059a0fec3d703d501ce0068fcb03fa01ca1c2d35b1dc907f602584a704da00d4688407383fa00340398c891cf101ce1c2804b094e003473c8f2f1a8a01cc3a4813d1dca0e460c0835703bd0e36025800d246233cc77d438583fa003483d8e78870705bc90c41fd83fa0c0e0068f6a83fb00347e3800d1f960aec31a800d03fa0c0c9e387ff10ea45dc9028fc883fb012c00684950d3e3f440fe8fc921e6318c8bb8ee51e5e21f46d387fd108a380a1c0c69f1fa10dee9d5835286bb144c2da84bf0059020e0bf808286a722e428986b70b95032e06580c90a250d3e04580c900590cc63e6930a860700347498e5f001a012c25388d3101e21e48bb8e9103fa0c0a18cd2150ce9036612980d90ee90c06a1a8f6085e30bc41808e16862f1c4c3848c7c86071a7c74c430185e208c46f642f1845e08d47c442ed845e17ba05cc41d01710b4e3408fd885971a4c7b842bda5c2023a10dc4890579062e0bf818120123bb20bcc1790315081e34e8fda83e704441a741d782a2051c9538faa83a31a8458741838d423f9a067c6811d0501fe3ca8429295604bc439944d032e1c44a6c93a30bca40fa03dce5b0d4239fa037c4fd28e1011631c821a801b01bc022800d00f61a4c8308db300fe033c7588ea71d3e060c16540cf9b66011403d92270fee413482a829f093621d49cb85d100de00341788635062e19d203fc04500f62974913407b80de003424d80cf03a2161425a888b00f618d46d9831880f70b4c03f804503a2126c2c284b5111621d4826888d105a01bc0068439088236cc948905523024d4c29d8d971d5205fc14f83dd1a6a134c26785d30bae01ec0358b771c8e14342fb85fd03ae45ec73a826b040e0c0418141d789f6075a03dc17f1d52161405a869d1d6a10a42ce81f305da01ec5a6407f83a2126c2c284b51116033c037800d00fe375431a8db3240a374217cc16b23990746037800d1b96033c0e8806f008a003403f8ea10d3a3a8c0fe8db31d35074616982f1008a1a74248806f001a110474281fd05f239f4035857909a20742178c06f008a00343438e8285a701bc022800d04271a8472d41d1816a0d72067c06f008a00340e880cf0d0e3ac475f8db311163a9c8268875252241549a9853b02fe0a7c26685d104261e2c165c69d1d65084e259856d091219ea0e8c06f008a00340678e9f0d0e1a747588eb30706060e439812f02fe133487c9290819f1a4c0224081816a084a03fc687008901be165804480bf1d8c23d404585e201bc220808100fe06ac02280cf0306003424d8d1d1a3239ec741805f03fa12d42c58e848307016400684410b36060c22f8e831d0a0a5c2c88a74830707f474140cf8102110403f81ab00de011417880cf001a126c68e8d19030639ea067c00d09363a0474181d105a50116178806f0882020403f8331008a003424d8d391cf50116022800d270a033a198c081001a5512178c06f010200346de8e7c818305b4060406f85e21104040807f00de00341988dd31d5602d41a98e9d1d7e36cc4458ea5209a49ec1128eac86a70034040804b088201fc1bd859b270a39c40c38ead0c6a0d4c14b8eaf0b2224aa1bdc00d1b663a92198c081001a372c0378081088201fc178837b066200342208e81205e39eca838ebf1cd6222c0c382251d050dee0378441010201fc05a82f1001a3a0481783312a0e166c73581871d0618d414b8353125616447424331801a36cc73e42f18102003473f8081001a372c220808100fe01bc00682f1053e5324169c6971d090b1e8e69152842705b41eb8b3084130a3499b41c7a3224b92077d0930ce9020613680810882071c035408184da0b1c320803500de0aec24d84390122106c40387ff100220c48268875009634cc29d935320aa4a4404086fd042603bc1ee85910d4a230c45a830f0f060824198820a858f0b4c01a8fe5050e4c0c34087ff1fce413443a849b08364a4416393530a823f72169c06f25aa00d4136849b0122106c3ff93bd209a21d482a929126a60a7c2a082d3299216447f782c71fc50b4e24d841b01221ffc826929110ea4d4c2a093bd05a638321b4c16d10f50d3e097887302da54940cb84dc83ff1df495041c7806a126ca7c406f86d2071c7ba800d1cb600d424d844103fe3db41a785851ede01bc25a41ff801a396c01a849b088207fc7b7837b2a6201aa1bdc00d1cb61a047b98035270a19e49068d3283ff003472d803504da07fa1b4c68f06d24f1c400888d04f2)) (q (ReplayFast.packedGroup 6 0x5443ff880511320bcc7728ebd1f920cd414f80c285e746247e4912d2361075e73c8fa71f8e00d40a893890ffe09c47728ebd09063f240a9c29f0669009e00881d726360144013858f018e07440a940c78ede05cc9c28b330656167c21093610fc61f9c2e585c90f1a4c8406281ee804f00440eb802716664c6c33c807b018e0a5c2cd8293182e27dc2c88fe90d423dda063c0c71ee23bac97d8fdd057b4e3c9e340c7875a0742039c6a11edd009e008864100c2075c010c4b10c6a4d3c05a8051007204440b69131154a08ec9048021004e031c039420782b200e4088919929ee446c06492110326064418386bf27fa1acc19641d785ee075c320806100224c6c15e8901040d0af698d84b10c6a02d4146820924024d3c07b82ad022e090402982f283af0bdc00882bd03ad08de11b833483af4c6c31a89011f523b9c7ea803512fe05143ff8ebd1fa6075c11b8c8c857b0bdc00883030cf24c6c47682079eda1a847ea41d7840e075c15e42f785ee004498d807a85e704341884053896218d49a78321032e135c2f4866d00a615b40108477280a1dac1794311816a1684a81430380a209c217bc01105ee12c431a934f051a48043208061016a03dc120931b1cfe043434e8e84821b0a349c9952302d6043217bc2f704d639aa17bce7b0b0a4c6c73f8e6b0962014431a82f71cfa29e471c84fd02921a747428c8d08f60a7c39c948b26790bde2c28e6b094218d427c82711c7205240c6835b231e207440c87ef113e197c12c42718072044455281548023000c7dc827105ee000c0088e771ed200d49e387ff06220c0c7de4311892218d410a8ee30542120c9c28fa4860735dc32080610d463f1443d813d02b63af4771427180063ee4001801104e10bde0018fb90006004473b8fbb05ee3da2138cfbf0d423da2008c00305762f6413883031f7202d431a84910022128473b826d11ca3ef2181c0031f7209c40018e77016a09b401a809110022234001845d123e3d9c14b8fbc84e3000c7dc8e77044b00d413680911002223475f8fba83cb05240e9412586b603ba07bc2af08260baa077c265029211b4a458862818700d42418ee480fb18d4259834d024101ce088803907ae07ac07b834923c501763b28884804b0a7c33d4011848a4554259824b269e00640088023154a01f4087811729b24172001c05d00060a3c01292f300e50096001849500ba0a3c986808923a21bb415d8bd90c6a1704189907b001a079402e8c890007003473c8003004a030c9d687ff209a21d402e8635257e129c025929120aa05fc14f8551075212cc28680ee8187017400180250c6a0a3401a8a7901861d9424093e52599030e025815900ba18d495f80732a0e003421c80351c0609b404887ff20a241343f4829f2522030c0bf90d9026a11fc89992a0804b017431a8003257e0a34012812483cb3cbc70192991f910496039805d05762f6431a84a70096049401a83930ffe413443a929120aa07940bf829f09664cbc2a886750ba211242668565091611dc284834683cb4a4410c800d071a3d22092c00d1e8e0e8c77c402580ba18d400192bf00e60034a838fc7004a08943ff8e0300622d247724025801a4eb43ff904d070a4a42001c3b7004a00347d38003024a504c02584a7006a0a0c9c4904f03ca1ffc0bf904d20aa0a7c0ef41e583ca1ffc82683a883bf12cc28692a1205a273a092ca79001a3e9c0ef95170249077e0a88fc6824b00340f287ff1002413482a829f0096129c7e48fc709f215c42688124804b00941db403d8b065052012c025001a3e9c01e814b1e5d00f60068fa70506012c0128491000618d4045824b001a07943ff904d074d009600180250ffe00344bf8fa6804b012c283815b1b52022c31a8491024212648268875252241540bf829f249a00941b24003801a3b9401e800304e20eda001c00d1f4e000c7488e8f094606341ad81490096077a001c00d1f4e545c00142a3822e021a01ec635092200f412584b300ba4d3c0068fa704e20d6c13582a30ff6393c0c0831119e50a8e22080810f2a117c4e58a3884e300347d381452a2e079411287fe83cb00d404a403d801a3b940068fa7007a09c4001403d801a0e947484003801a05147e4803d1d7a000c8ed40f1829238f202ec00d1ed601741818391073601cc22081e501e2003431a8495042a351415140f1892a18d404484b3024214249a7833b1a8a00ec0b48ceb21ae311c03686f10dde1b9422f80e101ca187431394f301e10796181839103ca1d241818d4507220eea0f2c00d00ba0c0c6a28fa7092a0e4403984410c6a422c13283bb062a0d640f24315819205a401d941b24aa072c23f85110a1e4d44675815524220c5436685dd06310eee0068fa7078a0f221c8c05d00e618d418184951a8a46cc1c8815d056636c437c80650a22143c9a890d7188e1ee4166439180ba0c0c24a91b31a8a0e6c00682a3854600341dd8ee50096129c00683908777003479743b98ae2086460c430386060eda1a3c33b21ae474202ec4910606003431a83471cbe02241258f8707720eec6f68033234a017478a43b9801a0d1c31a84910606397c044824b1f0e012c76691e9101a203c40c8879077228546f643b9a29a00dc78a8d4928ba3e9a1a3c491060600341a382b307720f2400683cd079f017403843cd9b9a) (q (ReplayFast.packedGroup 6 0xa0c7e3807b006a4b9402e8fc90b1220144138807106205346bf8d7b00a2030c837820b05fe005600a955703f1005600a9363020604540df94d902fe077a02ec8051132209c3ff8883029a0624255805d27c101ee01280111e5d01ce4128823103241349a2402580a60094044803720f64c6c00880731666352414b811b00f63dc47758fad1fba3c240a085811d7a208ca17407b8d42022414b80371a922ccc83d8f6f1ec203bc76440738942009483d80532636004403d80731faa3dc42c6808f1dd606043518fe91a1634f47d6408f8b1a4c6c83d8f71092a096c1598fdd1f5a06240a79111104e22444d840738022014c012807b20f601cc35082e51ed901ce012907b0022014c03d84950c6a02248b284b1092a0acc66b808f111641344418073094213dc0c4935d0a960a7c0ff408f9d7e042a03dd31b1e6a41ec3508f10804b1284029802516664c6c063807b03720a5c0478eeb030204fc01a826d264e02543f787ff209a41249ae812b05423eb42c78f70811f023c2c786a1016d06e603d80c70942014c0128b33263606e478480351fba3bac87e813f000e413a0dcc053004a01ec06384a116661a840dc858f1ede3b248748ad7027e14820dccb33011f464401a897f2a9a023a03dc053263639fc029802500f6031c5998e39037239ac2c78212837306040a0826b06b60bd4406882526ba542414f83351d0901ee0298025018e06e402980252636163c03d41b9966638e473e80ef1cd5031e029931b002206e479a80c700a6009400880350d42078c34e823683c700440f1423796663aec79d82371e4106e60298011263606e479a4207a71e54d20dcc0c700a6009459980111d761a840dc81451e42078e2c78f10837300d404787ff1d7a3cca063c0111c99030e01c834e804b031c25080252a6639ea012c0c71cde031c0298025018612c402886351d7e0f0c4458e39209a36940bf935d053e00e40f1834e8187030c7e985811cf603ee01a84a125b5030e2588e6f0942014473e8ebf03120f0c4458e39110606e42668039069e498c22c4025818e12840128fa91cf60a0c1794025818e39bc0088053018e030c25084b100a239ac75f814f1116224c5bb904d105638e4286820701f6045c159863504e205fc2b0802526b909c62868b13205a35ba07dc0fb0aca104474242078942031c0298ebf16ee38e425880510022169c0b0c78b12ea045e01c81168187058406384a119ae39ec0618fa882c3031c25092b1018e128475f888d1116224c44b8883105639ac73e814f031201748254117a4c60d3a063c0111e6200444808e4c818700d4048c2830835014e0638011012200dc83d8495011219040308053000618d406182911a16096c5d391d1261a169c7b485c30b820c4c0d08fbb1f7a098c1dc40c3802201ac048907b0112030c08b829702c209c41038faa84e3022414b806b000609c48b4888d1032210409580291de909c6035820783120a844cb935c82c3024483d8206822f12540018f6900d63e947dd8a4105420fec0a793a71dc60acc0b08fbc8123000c0088635022e0c0c00182f700d609c4248876f1cee00d404887ff209a3da435182a11f8a4d7441a81891f7909c617b827086074afc138826d1ced09c60358fbb1cee00d4250858d083505860c493a5246a4d72029c053018f000c7dc405384e200440358053018e000c0b086a11dee0604150935d101a20049e38d451d1505860358003016e3b2c0b08181052e06846a280bd08ba2c12138c01100a6031c001825b04e20bde13682631cb909c6250825b00d6000c1388e8b05e700d4a7c42718d42081a12dc0370539081e0018f6880a7031c00880030186014c7d38f791fea3cf41fd823105420b44425884910022064420904d0256096412d92ad1de60d6423491f301563a1c0bf941a80a7000c0638053002201ac08b82071efe3ed477b83fb02820a846aa42078112081c14b86a11ec23df40778eca840f1a840b0cf7b07863b2a08bc003022d030e1358bb680a7014c00880c70c6a125410a806b00061174014815d0b46335c5f080c31ffa053c7da40c38c4a053c3508f7a80a7000c02980c2818f0044001907b018e05842c78fb900d6081c104c26d0219081e71d83c31d110586063907b0022000c02981611d0e3e9c7798f3d2b1a075e01a8f2882c3000c83d811780a600440358e77021b00d4a6840ef82823af473940c7a0f6004400180c702be3ee4146858f000601ac22e8e7704da2ea40a68fba818f41ec00180531f72030e00180c9094239dc01a82250836124428381610ade1fc202ed25b0371014e1368e6c80232d0400840279f4e0d5c7b58fd11f8e3b9415080ee80430d7428984bb0d65004601380112636014402980210b1e031c13840218022014c013931b00420eb413840218022014c15d8bd90041014e061802700224c6c73c8fcb00ba3f44029869f1ed5014e98d8fcb1fa21c247e385871af635fc05a828d0412480407b82ad20fe090408b826d00a6168463e405d804e39e401a8d7b1f8e35fc0618011263601747e4810d1ed609e404887ff040e5454772410d816a0a34900810d01ee0902061c02700224c6c06181d704e33f2c1c08f6a83af014473c8fa71f8e3f440a885870e7e4e244028899281e09c477240c3802201440138fa703ae39e47b58fc7278e) (ReplayFast.packedGroup 6 0x4ca03ac0330c82018400c8089096218d49a78495051e486ca0282530cae1bb43ba807d0e7201d428984bb097201ec8fc85e311c20a7c15789750c2a0cc403c407b8032022424a921b0c8201842588635269e0a3ca0282530cae1bb43ba807d0e7201d41bd4079915a23aa03ac635269e1904030850f275e435c2d78675053e128401f80a9101a203c44b895d108a3f740e48fd480e709e4039405f86de00fc019826d1eca201c3ff880320a220c43f4895d053e0aa4153805f04520ba405c82e680bf09b401992b9040a016c19980e90fd5006600c80031f72017c00c8e7880bf017c00c801123f20a7c1608e0280e7201c3ff87ef209a00fc829405f803239e400c80111c0609b400c8fcb006a165201ec00300223802011c189029600f200cc0110032000c70080190022008c6e54025800e02b2011c4b10032009428a864100c2004400186350cba00d402f85f50bc625d453280b7004602ec18c893300ea08342ed836f0ede22cc49d8de9110e1a8c3a64023a3f20a7c599858f0045017e00c801100be01ca03ac26d123501ce0c28de880bf00d401280190c820184008858f00be09b44308e0680bf2ccc071829f004702946ec401980be00640018e768033017c012864100c2004431a84b1166601cc2fa91f90bc625d4532877d016e006401187f308b2133484c80750b1e035c7358e7d1c7212741ad807880eb0a7c01980030c6a197405d8319126623fc48b820d042e1bf42ed8905116e08cc4dd88ea80e701cc012805f093a2ccc0198e7f046a53b471c407380be00940088073049a02ec1768905052e255473140738b1e19040308e7f1cfa39ac11a80ef04d616e482c405f804a01cc02f8003006601d403d8f6880eb12742c7857900ea106a02fc003004a01cc008805f017609b47de829712120a4c9c281b500d5017e2c7805f00eb0a0c7d2405f9f7a18d424882151eca200444687ff2092201c3f7858f1f4a3b8c09584a100d6017c9a38fc480e701d4039407b807e47d2039c02500e6004405d84b10c82018400186350cba01ec2fa91f90bc625d453280b7003224cc3f989170562116437e820d042e42642ed890511fe22dc11989bb04da214a05bc635269e124409082570d5e0caa03dc02500e6004405d824d00f6042c482822f003a02dc1368f1b12124e14149410b852e3f7203dc26d046a20bc2dc832b03a101ce0398075893a00cc03d4073802219040308073052e006401180d701de16e4320806100e60a5c00c802301ae163c03a82352571038e0778297003214042588635269e124495086750f2217a407187690de61194298855522e103be14b8023003212c431a934f0922194c3b48757254a038e36684d508ca45c206bc4b10c6a4d3c8fc85e3055e25d419084590f2208f4a6c84d521ae187c185870e80eb140425882971666124431a826d1eca1ffc400904d111a128401f93291652029c2b7829f02fe15a419a86750aca40b4ab9844b14fe28e43e18f0c80e7163c15d8fab12fe200c4ae8033295a25fc400888d100625743ff904d0066190432e84a1007e2ca4885917f014e0a7c107823323f236fc6dd8075133d01763508f60804b00440398e0500ba54ec012407b8af24b6a012c05d00e600d401284b1002218d4250803f01ae17d411a884524a2470489d869d0fee257409e817f04c20a0c826888f16524ca414f856f036219d42f58fd3066a07447ab8fb3083a01ea06bcfd3007e47d47b684b101ae3f542f189750f16264206bc4a1006a4ca420d888b111e06b41308283209a2574594910b053e08a48fc82e71ea210747db40c7859e3e42052c4831bf101ee0f7933905cd01ce2c280fb00bb39ec012805d0c6a128401f80731cfa01ec73f8ec7011f0a7c58c407b807e211434e87f71d0a413406b833480e700fc2508635293a39fc763829f04f602a202ec0111b95014e0719282804b000c73b8003044900560c68573258900460298015166600440448297004a00dc6a48fa720f63dac7e483bf1dc900460128053263601740088fca80bb01ec029801516660094772813f1cf10046029801500ba0a5c03d931b002201cc2c780bd016e08c448282a121ca243a039c053002a01ec59980251f4e3b9473c826d03ad017602980151666009402e858f1dca39e47e482bd1ed501760298015166600947d38ee51cf2081c7e4401580f60094029931b096218d400a8089092a41ec8b28f6b1f963f1c27b823100ba3b9410e814326363f2c1fd80731f92162434f93a702a63f42039c143030212ac2bb80732871017683d8f6b092a18d412d82b31f4e3f240a7827707f606242558577038220a4411884d1106197c1684015804a014c98d8fcb00f6009400a8e791dca3f1c0c0814d006a4b943ff880500ba4134824882711323f249a18007014a162414f940f03820cd43df8fd0802b014c25880251cf23f1c03d8051006a4b9402e8fc9002a3dac34f81611fa1005601280531f8e01ec73c80110b124c6c00a828d04da023c2dc94fd0caa3f442d3876b062d023e012863500a612c4136807b1f8e053402880c302be41bc65e8bae802b009431a805309623f1c03d8e79006a4b9402e8fc90b1220144138807106205346bf8d7b00a23e9c141808f018641bc00a85b905fe4f9c102822924c6314a047c0250c6a014c2588e791f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x68a062d137220902de137864c813f00fc8e3407d858a2cf203cd52117c501d62bc8f6e80db086479981811dd101a60348581288d018e1c58fa680bb1f9c06987e080ab40b4a0089ca807b1c149f7402786e647843f040218042327c658402180420e241be8ca0804332641bb8c9a803300647d3401d87ea0fc433b4019a98e03c474740158f1616743f240119982093c1d887b71985000e00c8d450006007400a8011007a3de2008c0151f4e000c00e826b0032022400882971fe6125496f828f261a491c10c89d91de60684ab1401180323514001801d002a00447088027004100f600e8015000600444aa8e10804f006414780c7003a00540018ef31f4e09ac1ad8da300321254147930d00f232244ec8ff30342086460a402192aa3de200ec019011218d4258801d0042009c2f1897514ca00f405b40278032351400a80110032007401082f1049a18d48f58089052e125490d8fa7004e377470a8ded031a076c8908c0b054230b487183f1018a1aca013c0150022006400e80210c6a47ac04484952436076c7d382f1049a119403e89551d99008615d8bd9013d007600c8d4500320084013801d096218d42f18a650112125490d850d00ea00f618e8c66804f00547d380190112125490d84b1004218d49a791f9053e0aec14791d117b201542e185c1275e3b947e4826b03f5008600c8d450032005401e832900ba008406c802680430064044849524360174008803d00760054178824d09620dec03181690041018e7e481a1017e086457d405d80ba01b400c405d80221d2400c403d8032351400c82bb17b2022424a84b1051e4c3412991d1243601e40738352802b18d400a8019076600f404482970022000c02e8dfb1c26018c6f58277019603d46ed40cb802a00640448297079d018e04482971c2618d41d9849525be491c14780632619017600a8019007a000c2d489551ed100f600c8089002a0a5c3208061092a18d4258921b0a06017401e934f04d20caa02ec0191a8a03bc00c80890c6a00548f580110c82018404f80e3052e032c02e40ef80320054008820101c7038c00c80890c6a00548f5864100c2027c14b86a1046a00cc87484a12381038e00c801512aa0b0a04fc089092a486c25882970c6a0a3c986934f182e44e42f4920e80eb027c00e402180424d62036c4952116022490d86350192143c2888169007612c405c941b0396448c1d040158032351400a4055892a18d404484b3024214249a78346807b12c431a85e3241d005600a80550079018e0d082191bb637ec13589d92ac5015600a864100c2006400180e300f203f400c864100c2038c03c84950c6a022425981210a1213dc19d82b3002a000c02a934f21ae311c036875d00ea25540318eca80eb25547b040558032190403080e300f21254044833b05660054008800300aa093423080751ed208bc13b8c2880eb09841b5895500e901e624a8635011212cc090833b051e4d3c03c40e3802a000c07180fd000603bc0298f6881fb25547bd40ef92aa3df2071c003002a3eec00c8495051e4c3439c8003002a3e9407380e3258201aa071c4a1029e163407192c71de903a601f944e81cf006414780c681c727f456340759ef63b2c1ad8149049a3dfc11a8b8f1636025c61340559ec21a847da4015802201d400c849501c60acc00e801500ba12541598089243613dc32080611c0a37a406c86a11bc2015471740e3802201d400c80e3003a005402e80e7019709dc35080ca81cf37bc6eb81e51be100760448495243612c431a801c81c701d400c864100c2038c04fc089092a486c2878511096218d42f1934f241e435c04f8c4681c7005403a80111bd2006423280e7096211441ce8089092a486c32080610c6a0c642f493af0eba4d64a9186f52249035e2d18bad1699032e71380f51bc102e6816940106cd027e3ae80b9275d017602e8dfe80fb0d6c619407b807612544798b4b013d01e603e80d6802b01d403c80150032022424a921b09ee12c43208061002218d40ed80d9003a093423280cb2ae6310461981d100f63c342c587ab18760a6462240d9896218d49a78089092a486c284833b066a1e2c33882230bd20ac436683e50eba1f843738c46819708bc7108235039a0c04031cf7700ab0524031401580f201d400c8089092a486c25880110c6a00ec00a80bf02d20084623801d06f5008612980d90a26032c3ae84b92a2500560448495243612c431a8015003b47e42f180e304420c6200ac089092a486c2588635049a0dec62382530042015418c844d163e388411a81cd002a0072010c4b10041038e25885e312ea1164397855e81af195c8609404818f00ec0ae88f2814b0c9c26d86b280f312c431a934f0032022424a921b0a1e01d43208061014a031c2f48078818f12c418c832716421aca052c019096218d49a78089092a486c03a864100c2311c05c80a5275d02e625885e90b6e07dc18c40a58dde0b3203dc1d1018d01e69d786f50de6449203ac019002201d4320806100f204f404484b10c6a4d3c24a828f2436501412986570dda1dd403e815d1c0e38140e98dd880eb0064320806100f204f403a4079811212c431a934f092a0a3c90d940504a6195c376877500fa48643618961001e01e428983530976516203cc6ed09624d3c9d785af26422994454948101fa) (ReplayFast.packedGroup 6 0x18ac9bd4047831213e48a4814f112a226c826888326f620ac91880470156152c31681c100924c741ef83f8803f00bc021807d1ed6007c0628f6d00ea37a424e84b511164134954898327be3b22062cde918c222344458841209a05a401d92a913063b240bf92ed283611dc1ac80a304c24c8a00fc02f008601f47b5914d018a05bc90e8473003e03fc165401f9eda12747b4862f0096007a062c0670596116c05dc0af02d2044452640a1801a397204fc47308fe0ef203ec043005e01f47b58e5b1bd209d4076407d9ed600347b480538d263dc498d9578808700bc029851501423fb47e6809f0196010c0bd807d007602740c680be80fb45344aa8e0a808700bc02980a11fda027c7e68faf01763cdc02181dd1dd9010e7e6800d1f82027c02180bf00f902ee7d780bb077e3bb205dc14b1fd9027e7e6809f1e6e1604740800d1f821274463868f0d423fac7f2931b2b06382a04fc09f1f9a00347e080c50d1e1a847f58fe5263602ec0d440c5a62a05cc2cf87671f9a00347e08daf0a0e03341af91d50d1e1a847f58fe50d66031204fc27d1f9a3a0424e818d1c16027c7b240a180a60594085811d0d36014c0858165005e3f4470180a11dca4aa40c2880e835305cc2cf8767084207c482387e307ea06a20d3c06b1f4a050477141658d36014c01781a702ca3ee434a81b72af10596797818909564a4440888a3036205920dbd31b1f9506c679783af00e23b920d3c02f0956014c8a68165924639e2050c4930a0e0ef40a5407d892649fc0b2801301424b743bd883b034e0c9c1248295073e06dc03e41a7834e1b24a7983f100f906b62518880829705c4249859f0a0e46ba026c59f22ba01348984053805e052c02941a3918e3d92029cfcd1fae068c0298e0a83473f340c6c00d1f82010e3508fe52636010a0c2c95d250505e6000906882971a6c0a541638d263f520b0c4b128b1052e0a58e03236a00ba0acc1a115f9052e085802f1f8e056479784ab0295056634a95791f964c6c7dc857109f200dc0888cbf21e605fc8cc8ee482a71a5434190032636401a07fc45b16764ed493180fe829706248d48dc6827b003473b410b8d36042c0178e791f72128c4914133897612f409c410b8d36042c095931b2aed04ae34a8fca821700bc08591b51b9903b642f8f6480af167c0b9842101da4c549ea81f4805b015c016411b9fe206cc77940ed8b3e1d9c076411592463a3a031c3c100c5013e0688e86809b013c02689b8821712ac49140fd8b763f7207ad4b3109503be250892281cf0444325402f9ede00bc7ef40ad9e6606d4703402f8d363f22011c06f24ce1492008c003002203f47e44011802200bc00180ee8023039c2d4802f0022039c0568fa7004639e2056cd7f015903be7b5868d1f9d039e008802f00063f1c27c8fcf0efe160c2548189055625e2008c0111e5e00be35180e7005e0044001868b01de39a478f857f0f4206249628df7006e35247b0843102c601c40bb81a11dae05045be40ef8b52000c34e868b1d5a15fc0778189258a375412280f51cea0ffc0068e8d258a375401c864b0206070c8b440f59a6e02b2077c5a91cad039e008802f00061a2c24e8e831fb23ce47ba818920f638348b98811104e07a46a28fb0805f1a2c017801100063ce47ba80e71f62008e011814b2715039e0018d9d015b0a3406c402f8d16004434e80031e723dd47ec8fe7001a06240a68fc321da383412281c7000200bc91c81030c95019e0068f688023019c0568003201a00443468f86815b039c05680670022000c7c68003095612546a28fa707fa09dc8d98e1b007e08bc56f40ad815a039e346801100ce3daa056c0670022000c7c68e97000601de9e387ff209a201c3f7827909560a8412c921301560d640418f0080cf000c008868b0d463dd2008cc89000601dc07780671d2e349c00880f501cd004607780671d22000c74b807700223e9c6e6803f0af612ac31882ab04d646f4056817f201238f2033c0ef000601dc008810b00ce34b47548fab01e203d46e8406780061a2c2bf8d3700ce03d46ea4067a58a05fc0c6806682171a743458eac81eb02d4122811102da0f5c898919703d6088420340f1807e061a077c00300ee004407a8fa71f923f3c14180f101de52d422d8fb922ee480c43b40ef81ea000c07740f1800603c207ac00300ee004407a8003274201dc008857f0d1600d40488fb081eb3eac7f0828312fe201c3f7919480231e843b792bf02e60a3420e94070e5a47dc008407781ea01dc73c40e78d0a3a4a03bc0f51f9203d47e3807701ce3e9a07ac00301ea1a2c74140f5800601dc07a80fd8d163f8207ac68b1fb23ec4073c97f20e20d0203bc0770f42541c07340ad895a063499d93d1015901de03b800301e901de0018077083a03f203bc00300ee03f63458fe11f623f647068e830e7e054401982fc80ef0a3400187a10d16365c7f08fd91b3638347418033007e01dc7778159078e017c13689ed0f66282a07ace7901df380c8f38fce81cf039c07a841d0006433c07740f5883a0a34073800301e9039e00180e700060a3420e865527561e5c83a801081cf039c07840f5a14a546486840f19f961a147e740ef8b4232ea03ecb0315b601f2073c6a303a21a2c7cf40558e660152071d431288903669e9817881a712bc19040cb8926)) (q (ReplayFast.packedGroup 6 0x61602f806f0d2612840598157030a3f7427c95411f5a1d1401d92c10192443423b817f245205f64c1893d02f906168c486971fd103a60ab80b3083a0a2c98382ef01ee11dca52406f8066017c037819700060614074406f806601bc0cbd2e91e7101be02f8033094200fc978862f04de065c799806f00da068475d815325123c84145899880df3ccc2b985150b463afc9be888d020600ec064815d268201bc03289f8832f1a4c79a806b0bc63afc44686971082519479d419386b6211a0c2c0031e6e06140ea4191a05a19c20c2c50d287a27920c1cfa502f7054c77140e99fbe03a479b415384e606ca0a8c0b32a81020e6448fea80bf017c6e5814b010503ae82694488107017c6e58e8300063a0425081c50c5e03ac73e857309f212d4446888b26f621048268e4d04be4aa44c18359010638e2075c00d1cee3a0c0018e810d2639fc2f18ebf111a1a5c42094651d09017e02f80eb1bf205449c488070fde054c1168e0c82a705449c488051132201c3f780031c161d140e48e070d2e00347078e01286e1a4c14f94971c1103ae075849f0aad03ae02f8153000603ac7d84153a9463ebc075d2e112fd017e02f80eb1c1a04ae01a91cf23e103ae00194a31c15017e0a581530256000c1468d9b1b2e3ce420e803f09420dbc02f826d13da3d9482883d10ffe200c14f82a7209a257417380a70452016c19c80ea825707140954179a9863f920b7c29f207d0596aa38e8282a72e74973414b83da45b20a2c17f233104ae9708f6482371a1c3408fe4822b1a4c73f410baa7a3faa04bcc5d1772025c59e40ed8f42007a073c4af08b64ed4028811681c7053c2bb8189165a46da070c1730a0223a42cd84b31e1e1d6a06ac051276a52ec1c7915e818315e47f04085810a431c0e7407d801a3eea038c00d1f7901be90887f501bd013e0bf91bc809300e4073401980de012400c804f00061a2c7ba406f9ed6013e00c86a300321a34027804980de3dcc0248697003101be02486a3003101267b58fcd0d320062015c7771b8a1dc200cc04900560064057806f00a2422c858849508b63ddc34d948280df00347e2404980562d04024807d00570064015806f00063ddc3478fee80df01bc00c802b0c820184001804900ce01c4076409f8d0e3dc2038c051095e00f42ce807080df01bc0288049095e00f400c802b0c8201840018039022201dc22d8b3b0c9622ec9da84d709aa08fc060903c80df006401580030d1e00347e1402b809203847bb859d1aae044400c802b02d61084a5581ef032e0664006806f01aa3e4c7c08767013e4aac69880e281ab04442ce816b084207bc0cc81972956355c08584af25560b2a037cf730a2a04442ce816b084207bc0cc81972956355c03384af01aa4aac00a9430805703847b9806f0092038400c8f7702160144257803d1aae3db428093690d2600ac7b8410b801a3dec0958f8280df03847b980e10092006453c8b071cb63d8413a8093100a22642c2806f1d9103fe0068fc081c300640c6869b003101f62ce80af022205a40fa842101c1006600c8b411fa201242ce8019015e01f400c80e1815e00dc0b48b88803300647b5407188b62cec03893b48183177c30880c08033006473c40d5895e00e408881ef032e4aac9f680e10dd22c9a038c4d709aa177c2f389b901aa0e5200cc019000601c47e740c193721e3c013404f80063f3a00cc0191ed5008e3a2843909fa4abc42b8877112a008a00cc0191d2a515c74a9455009e3a5203ec4210229006600c90190d06406c03e931b0d2a405200cc019018201c480b40c1803255da015c02b167500667e6810b0092006406084211a621d9c0a940c19f4e01248c480c1100e428c77240c18fde01248c4811a803300642108d310ece030200cc0191f4e0a0407f80928033462400c812b807207ca07fc8070fde0a048c480ff29963bca085c04902164c6c0958fcc82370d5c12e410ba312042c7fb8bbb1dfd042e8c4828102161084698873917563bcc27e81470126201444c83ab0a4a130c088816b28b62dca08ac11108d5042e140851523123e9c00c810b1de6024c40387ef02360a8484f410b8a2a462400c828101ff1e2c2ce84a721de024c0bf87ff04361d82060d0051f0a3fc4253811480fb3ddc80c8ffb17563a62024c01f1682012203ac57900e901260248e5b0092007c001835500f901d6268825500e901f60248e7880eb10e427c934110ee227c22186650a8d012600f86410092018403a807d1eee167c06080fe80fb012400f80030c82018403a807d0d1e02ae7f78d9d06d101f6024807d003d01d602480ab02163dbc7b68d59001a3da401c81110c9608fc01a807510e23b2203ac111007201d2085c0ab0092007c07fc00301db3dc43438f748157007c00180ab00e23f82055c049003e000c03e868f022200e40068d9d1f863f64325823f278e1ffca8a80751ddd01f600180778d1e060a03ace5929ee064c0c889e08093007c7b5804900e30a9431882670472475c40681788093000c03b900c805f00bc7d481451dcd00be0a88bb2803f007c0218f72803f01240218f6d005e01f400f8f6b1e2201c476484ff093a2b5ca27888d00124a1a024c02f0086007c0248f6b1e2206243408f7505964c6c4f28de8809313e40338f1525163de2023c4ab0aee13e48a48047112a) (q (ReplayFast.packedGroup 6 0x38340958dca80df128413a82f280bf060491f40138016017c009800300de03fc01d807d035e4004035800d00523e94250803f014e3b8a037c0130006017c0058bd900de032c7eb84a101563f949608f370316059a037c00b00be004c03780ad09264b049788202815b017c5ec800b002601bc055c0030153178c24984b10112420401d817725e606bc17082d71d8e06f433984890c7a131c5c892f915d21f3409b406f80de3cc42509371111641348b99265159605fc77392ef1fa501be01f84a1258201bc13086931faa3b4414f8c650151029e95e8b231019004e02f800b0026029c01d8177035e1b0c7d780f11fd5029e0658fd7051e12846a292c1018e2d447988a411dce041c03fc181246e4992009c2d309264b0401f92f100263ce2037c03b0166467a02fc0ab0062017c001806f014e01fc09a40a7a5d23cda03fc06f0016017c05580a70182178c13a807f094200c420d8579015901fe7b281b50ffe1a5c8268f3b02de2ca2037c00b00be02ac053800d00062f640378fc100fe03863498fbe80ff1284001800d1f8200c403f812d1f7901fe0018fc10b3601fc34b8fc480df002c02f80ab014e000c5ec806f01c203ac7ef8f67111e25740bc40eb80063f9407583050d3a3fb43b3847a81d7000c7b287ff0d3a41340168fec81c3017c00184a101562f640708fed0b3e01fc0948fde81c31284018817c80df03840758275007e1284018806f00621a4c20d85911fd1038607080eb84ea3d94400888d1ece12847b287ff209a45cc0bf8801111a1a5c25a88531fc615bc0818429224d0386280859b09623c3c3ca85e301a608f4250800304de3d943ff904d165245cc14f817f1da23b1c8a8863b09aa038416c829b2a19029e01884a1007e029c25080031fae09d434b841b1fb615e40378fd281831a4c250803126060a1c3ff81b50836413434b857922e63d7c9678f58805b1284594802d22e502ae0058e7b015639342509169111641348b99265026102ae005805f1cf612840018e8117b21a4c73f86971d0a09bc2cf807f1cfa15e4994888d11162104826932322e64aa40b6835902fe509471c40218ec6008202fc00b17b203ac02f814b0062065a053d2eb1e61017e5ec800b01d6051405380ab021612840c1938502e61074060805e83073f9c01f8fb1046a0a0c89d40ab97b2002c0a540a797b2002c0a280eb02962f640538feb094200c40be80aa814f128401894a7050e1a5c20d8fef0ade10a40b680a682fb164496d414ba3ce03aa0a2c0eb23ce3f62075ce7b1d0603ac726803f2892203c4ae8a8e81d73a0c0a2814b1cfe00fc42280eb0fed052e68f816d10f655220a2d5451d0504d6974806a825300c47b38579025104b62bc942c80bf00c420d84b504c2222c447904d12ba2ca4a87805e8253106c130888f12ba222c82680311652442c14f822905ce2c5417440218852167c3f187e70f3e4f9c01040c5818a1a1ca9440c580223aba053c80312ba1ffc826803f107a45fa033d2d322ce188202fc03f107a4e42005c00b1bd2017c0058066801f13f4139800e80bf002c01f84a11d7e2234445888f10022064826895d014e05fc0968003026a017c7888397246204a202fc00b1d7e2234400803f0942222c826812d000604d47b980a702fe03147b7805f0bc6087a02fc00b0006017c7b941358346396a096c00b094200fc75f888b209a0de2094cf6f25de3b2202fc03f09423e8475f888b209a017c054401f8d2e007a07cc50d0966090a074c697008d037ea8882b681b718ac155826f234200248de409d81be553ca3b88c880df18bc13a915723ae1ffc14f904d247a0b6a02fc0a7005b0a7c0bf82da801f064c18d400b80be003c016800b093e02746ec806f1c160e0c0418df8813b055c90c86811c15002e6f2849f0c62027427e818102862ce44068819255e002c094409d8d02382c3a48dd8810713f4318918504d61fbc0968858805b052c007401384de036a007c05f001e383400184a11c16004c0168dd900df05440a98df8805b2f6402f800f1c1a004c0018e0b0112055c0378df90e8a020c0f08e0900764b04064847308ee11e40668139205a19c411185e324c600b2041c0b706b234bc960406f8006382c68280e900dd004e6f2800d1c02000c705862f0d2e383c04185e3136222344458841002650dc0b78e06811f000c041ce0b00df1a4c704401389f24dea007c05f00de003c04184a100263bbc0a881531f61004e059815700263ec43a2803b258229e406484771fc2443491484f902fe05f2009c15701664d241458013260e432c23b826f1fc204d448584f902fe4a1c4068982801f017c03780b300662f64001800f001a3f04258808f013a3bb40a88faf00aa05241ad816915cd0276001809d1fbe3afc2b9888b26fa4134081803b028a260a047c003007e128401981791fca1fdc11a949d209a470434e8fdf015205fc7f6829f05b5003e02f806f17b212840068185001e023c0c1803f25823b4414f8b36811f00fc25080b3083a0a2c04782ea801f0034007803f094202cc317826f00764b04064910d08e611dc23c817f24aa4b248de400f82ae4d2414580e9001e4c1c6bb8473007902760ab80b3096606542868f630d7a4c7c0748013205a02742b684790ce2178c07c418580be01bc34984a1030a3bac0a881531f59) (ReplayFast.packedGroup 6 0x34001812b00923f0a010c021003e000c09589011fb1008600f8001003202d4001812b1fce1a74a508fee8023004400f80031e720044000801f1c9a41ec07940118002007c00c907b0006015c00880211d06000400c8245003e41ec024804e8043000400f801920f601ba008c01f00ae000400c80712a0e007c0088001003241ec0018e7d1d0a39ac2bc802080e3007c02b8001003241ec05a800329420312037c01f0006059202bc001003e006483d80f10942000c73d8e830d0e39fca838e6b0106042a027c4a11cee39ec03a8e7c805f00dc9a4401f803e00040c6801f009e3cdc2c9802f01f63a02029c4af08aa3ae4229404f803e00bc74084a1006a013c7eb8585038a106a027c01f1ee6000405a800d1f823654030804f1fbe014c7d7806f1fda06a4042805680df00041a8931b05bd014e2bc801f005e3a0401a84a10121013e00f8f7300023654040402f803e00bc0c68000805f007c00080371ee602c40178f37001a3f0426084351fca014402783c31dda0c7c7d7814f02ba030c57892630bee2bca027c01f00023dcc05893b8805f007c00080371ee602c401784c101fd00be00f8001005e3dcc0288d9500c2046c7f584b1006e2a949a480b1258204440b4913108f20f5c0f592090476007494d4047908208b2017c01f1ee6040c000401f803e03bc000802f00a6011a017c047003e00bc027807100de00d4250841b000209142bc80491e6501c600f802f009e128401a869305923f72035c78d048100be00f804f021a013c023800100a212bc01e801f005e091498d80490d623ce2017c001040603ac000801f14f20204017809310021a4c4468ebf1fa9013e00f808d0389011e0068f69008e007c027806f00d5013e006800126061a5c4038fc50fde023a023c00d01c1007e03e801f010e011c03e8001016200dc26084a100e2013c0d58189001a35c46ba862f04de03047dd80e91f4a0a2c18f8158818300340d58001016200dc0d793a9034e0302027c00d000202c401b84c100d61a5c9a4914d1f763e947e284f9050a532414f862f02a646847718009009e3962038c001016200dc2608070811f50fca644087808e0004067813c810b116c043810f048a02d40ad808501aa441c2f382a280db52a4898404780fa023c08a801f00da032c2d1800101622eb421a8b6112c654ac07e81891616068418f86930d2e361c6c580471f59032e000806d006e01445528001006e4d2425086931f5a3f5414281b301963baa036c01f092600048a680b1057e4ea421a81a100da2c34a958593161614b43228b10811f01f408a801f011e0004058845d01ae000400f8103806e11749a480ba811f0ae4000407d80fa040c34d8001001a3da498d808e820701f4349833e815312bc028803d016200dc15d8309025101f608980a900fa0004058803709820034081806b025a55047d2412d801a000425080b106de1d140a7834302f5040e00080b1006e0aec1849349020652bc34080151f61040e00084a1048a1a5c3378001016204440b483d703ea16740a98a791de101f60008113016200dc05484c1020601f2054c1130206058c0548001016204b434995411f5904b600080b106de1d143498f350942053c0a983431dd502a600080372692058c21a80b101523eb42c285bb16c216743bb8fb30e762daa054c69309421a0434b8fe71fd246240544129822205a49ff81fc822700340008e77022a033e98d80ce81d70aec184803901d5042e53c8e388207040c085869b0002044c98d82ca82270034089410b80020ae408540c1801a3e940608ee28217040c000813d26360452081c33d00020ae406740f1800200640788051095e00f404040f1800200648a6800d1a46020200ac24522aa10a4a64859d295600541568711293503ae05a841d22fa05ac088819927fe006c16340cb82220552060c4a1000d02b63478f68814f16142c98e508003029c34d800081571bc455d40a982a63baa053c0a9014e382a054c0a7000600043478e0c814f2554000409b803625048b8816108c9026663088bd1eb5001e1ad818105ea203495e8007227e097a016c50109660c942cc812f10e61e2c26b84d5033e445c016406581322ed2016c3e70fc5005e0bb813b25e5004e01d815d2786026c23b8064801f124c0b888e92632166c280808909663c3c00b80a705a9002e317800e8003002c0008de88017000401680031ee6007c000802d00063dcc0058f6d00262f6434b8246814f124c044824b0c7612c40b893190b3623a416c801709aa04ba016c013000255e47b9803f1eea061c1134013800200b40018f731cb600c49748f110006004c00f408f8d023dd2016c0011eea479c72d4013a94e1a5c3ff8f77209a00b2000c0130002023c0534001802600040058e0517b2029c001800d01523802053c013001638140008e0d0d020804705400584d648fa000c0130002003470040018026029c04780131b96029c0098bd9001638140558de50006382c13a862f094202b4703858103124c9c3f780c10002001412f928906b2495c6ec40c180064cb470540ad8026178c0018e0b0c5e0dfc34b829f207e383a055c4a10006382c0b682750c5e178c2588d0526060dfc40387ff053e1fbc4418ed10cea19cc12f848d091218f43be8359098e495c87f85331bb2381c2b79460814f)))) (q (q (ReplayFast.packedGroup 6 0x22483d80b10132550431580cf029e1d14030804f0126012c9928023012201dc28692ef02ba03240ce819b2452037c1558bc4800b001401040118256007c00b8045002200fc00c8062803f003400bc01119120112008c0110cba005c8698042802300440608067003e029a008c025013206ac0468011002e024427c80b3095a4b04aa08477019e054c02f943d00ed019e0128099003206ac0468011002e024427c8085016204440b483d703d605fc02f4017802e009403380a7007e018e2568c8900f6098493a4017802e019c2d98062802f019c053803f00de01c400b80c080e30544012406f819e06ac012808d002212b404c8a7902a601da034c5bb006608d44194067804a00dc8a680af0cba00649a4907b015204440b480bb06e21172030d07b013219f4004405f895a036a02bc4390359014e00180ec80870aec021404f81621412023c32301a500960958044803f00fc00bc4ad0195003600c80a6800b004402280050356003484092f3017e0a2c014400d83560474256803b25e606bc130828f019e003406b8074801b12b4315800700ed001600680370926022432e82b90556011c01280052792098400b80cf1a9218c491f832f02fe062406294270186116c2578361003e4ed42ef863e802f0dbc01440058556009400280cf1a92039c02f8074800b0aac32e82b5092602241b7826507f64bcc14a800500e20354318923f065e005c0c48069003e01ba002c36f035606040a080051312025a012c4ad0182352431880cf2a96210c3f7881b102600a403380ef03020504012404785721974abc400d80f206ac006824d01d6119405f8b1e801b01e400680371a92124c04481ab0cba033c023806100ae036413b82a5009e014c00b8029003e01f415a81a11e120504002404f834a0182023c0371a921a2406784930112355c0568047101a21dc8c0804f002e00a400f80670556484c040400d80f2197400640798b520ae42328435007642049798177035e0b840678029001201e433e814100e90386137846518d9035e318800681970aac8339354800f05040034025804a049a013c03322d64882008c021010e0044013804502e2124c97992c104c2032c15580d7095a00fc93940d781ae0384024887b0d1a0132065c0cb0b66124c96080bc8197124c960804900c71a0c06540018002018a077c001066d03ae00082f081d300041ab40e780021ca2070c0011a0d03660008daa81af000468440d580023502067c0011f4d032e0008e18818b00047fb40c38002402a060c0011f1502f60008f6a815b00046ad40a78002380a050c0011af1027e0008d7c813300047e6409380023ee2048c0011f91023e0008fd0810f00047974085800235fa041c0011f9d02060008f8680fb000477e407780023b9203ac0011dfd01c60008d3e80df000477d406980023bca033c0011d9901860008f8880af00046d6405380023fd2027c0011ef101360008e1c809300046f64045800239e2013c019048a01240008019016a09148a68d251a4e3a1c0b68111010201341eb81eb1d223a640bf854c804300047e3401180023f1c00080111c9e3d2c84092f304c200846f380bf051e3d342dd8118804300040bb8493057e1a2478a401180420042006c2110d120032010c001229a124c96080211f1216cc70b4021a29a124c96092f304c2008401f884524061fe2008c0010022397c00c85b31b99004600084ad1d2600446e6803f22d62112008c0b50021008600086891bd9007e25785010241004600090811cf100360008f890cfa3e2a004cfcb00030084000400595fe304a000c005003e000c7418005003e000c0138fd9002200247ba8077069600347f081890b02000401b81ab094202641e18052804f004400f8003000a00247ba8077069600347f08001006e35247d883bf00523bba006c001003e000c0068fc308b6014424a80891b3a3dd43208061095e2cec22a8045068a13542ef90d704c653bc36682910e1a1d747d88627188e0fec114862901ea0b42010c2090021002600882090002007c83d800500063a0a002c04f004e001400881ab0b4600843478069001a007c0018001061a3dbc05681890202014422d8009135a274c0d084cd022e115a027c0210d1e027a013c12b0d1e1a2c0108f770d0e0044006801f0c8201840008d59015a3dc472d84af092a2cec26a94ef04c248fc0c080e71d9100860958001003e41ec00881ab000a029c34584a11cf63a14037813d08b6014401085a31cfa06240808009135a274c0d084cd242e115c06185df03f10086000805108b6091400f907b1a3e190403084af1676115426b84d50bbe179c21280210f1e009c304870d29fa019c9058e6b0ea2142c39b808306c638e2002c12b009e015c3478011003e00047b78e5b031200dc6a480051ec1013e000801f20f6013a02bc12b003e1244345868f0002015c83d8f770b321d8c88a40578d161a3c3438011035600040278f77017a399405085990b26116c5a6404f8d161a1c0088e7f009e3a12029c8931dde20ac14e93a51f61013e000801f20f604f422d80511a3e190403080531cfa062491f826104d6036473540218002091422d8051003e190403084af1676115426b84d50bbe109419687110c4e0ed401340118042004400f800302563ce2010c001003200440108245003e) (ReplayFast.packedGroup 5 0xc3c45b882110da004c0498439094e4a448bb91750246063a009c359057606ac22085e31d8e176c244950b00ee03a41ad841d02d6100c5ed8a61023e1fa2005c00100160032008c6990099002e02280a7000202140888039057606ec05a800b0012091489891550036456c8d182ef05f20a6a005c099022202d42fa85bb00160084036803504ea021415d81bb016a08a4a15883310621cec3a28807011e033c04a842922fa051c8b18076801717d405a811102da492c1a8808e8003021c00b8003000a0004041400785424a8c12e4001800e0004053803f020e08bc497805a800f000400380992636034404940078132000434a8008800302f4000801100764bcc0d78261019e00a404c807701d218bc003818102824c8c233910e800302f401080990b12000400880b1003a004caa080770016033a00ec589000a020c0589541019e12cc01b800b00ee032428693c302ba4bbc92a847924ee066c81680b904460944aa786ba802300440224001813200445ec8017008a008c0108589014e041c0008093094e007c03b92ef02fe2e2a000c0a7004216240118001004a05d42328107010a0e7400e80770302050c5bf8b750f52232200ec17500760a2c004808525de032404e9557211e0382000c0230042162405381070002024c2538b1d003a01da000c03b0966008404285e3008e00940ba828b2a82028c23c89e91da219c453282dd29b21e44183800107960db401586ef22490096067814f0e8a002c13980770a1a03e40ae80c9068648a403240238042162405385a3012212ac91d8acb09f2053c40680cf05164a1c13789f8803b00cc28684a7020e12cc8a389130fee05fc43a917b174a508a00bc0050105004604c8017002200e45ec80050106021421a8009050e4c0c2dd8041100e1ffc3f7904d004600840128077027e33cc75e8093012212c41a8808f005a04bc439878b08f2135c3d4801d04460cb2012d4cf24ad008e9818805104e201c41887ff001216ec14380bd000a020c28a8589029a15ac14487390e761d04067808f0046107c03b805d0192057c9f680dd27aa0392011c14d209200d40c0936d038242a41054017813202f40088005048a0234041931b006a4c0c049922f0ffe012c03b904d0116032482a929124620a7c0bf809120121af4a11849702be0cec14d8b8305cd004604c80a7020e2222002c011004a02340028023002e00946a280cf07f60a942c480e3029e4e9c0488077018e4bbc130817f247d005e00b865d2af20262011c0bd002f04ac0088017007e12b401340118022021a00fc14300fd005e00280a705762f6400884ad0cba00e40228087010a)) (q (ReplayFast.packedGroup 4 0x40ab86c1003a024401084f90c5e015c04984b10136178c960847708f2064409c401d82ae0aec0dd80b30516107407b82ef260e11cc23b8479019a4d3c11e40138022004c04884ab007e46ac05e40138026007c002800102a20072009c01f0022016400280010046004a012caed0179004e02c84650025008e0ab8465086a05440678009004216ec3a28be319a61ddc2148cb906ea0e1c65280ab1939007e008805908ca0014009801989264b040004013886a09340758c3d0b760022008c0050022004c0538001003200bc00ec0cf0037008404880770956054a009c011000a000400e84770026029c0ab8019015e091401780370cde033c00d85a112de1ddcaa88020803709148aa80cd276610a4a6482ad29b251d4388801b027248a4206401380020014009845d014e006401780ba803b00040ab921d014d004e00080050022029c25881570032369c05782fb006e014423b8479007a2a9406694d900261684883832d0bd61acc052867b10aa04ca009d18d00d619da008c00500024534360800b00a60042003c35b000d002e00c8048800b002c0228005013202f40188073272900160058045013200040189157100625743ff8875209a201c3f782750142027c01f81ab000a214c5418109020a2ab4a1b822b00124c8c14f82a910b6) (q (ReplayFast.packedGroup 3 0x2240008a79001e003400480070041002600680cf00020014008800b001e05a453c84b300421d1405e807725820524074806902a60024253809300aa27a400c400d80162554006400f85c60762006c005007600049a480bc800f033c03b81490e8a09fc07482a1000e0494007817f011e218c2ce878b07322c4c1fb81e68017000400582bb0019003e150948a80170004002800b016606ec00884b302a2003c067803b14f205a4009805500421d14053807701d200540a480198eee2f5a009c0cf00421d1400480e90b7602da008c011007e00140098019004a024200cc01d003e033c00c801a803f0544000401d80b2) (ReplayFast.packedGroup 0 0xb80030132002c01f8011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35242 : (runProg 6 (evenMask 217) (s35242,get4 s35242 0) p35242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 50] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s35242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7803 u104 104),(R u1 Z3 1)⟩,⟨(R u18 Z898 18),Z4352,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1626,Z5185,Z1626,Z1626⟩,⟨(R u56 Z2658 56),(R (R Z6839 u34 34) u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z190,Z3663,Z190,Z190⟩,⟨Z1111,(R Z4580 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1896 101),Z5493,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2862 56),(R (R Z6998 u34 34) u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z560,(R Z3983 u8 8),Z560,Z560⟩,⟨(R u18 Z1318 18),(R Z4771 u8 8),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u101 Z2304 101),Z5986,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7375 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u7 Z726 7),Z4164,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1509,Z5065,Z1509,Z1509⟩,⟨Z2444,(R (R Z6546 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3233,Z7657,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7839,(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4428,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z5283,Z1648,Z1648⟩,⟨(R Z2696 u120 120),Z6870,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z297,Z3753,Z297,Z297⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4628,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5656,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2878 56),Z7025,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z628,(R (R Z4012 u8 8) u36 36),Z628,Z628⟩,⟨(R u91 Z1387 91),(R Z4796 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z6066,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7434 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4207,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1529,Z5088,Z1529,Z1529⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6568 u34 34) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3264,Z7684,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1032,Z4486,Z1032,Z1032⟩,⟨Z1765,(R Z5379 u36 36),Z1765,Z1765⟩,⟨Z2753,Z6927,Z2753,Z2753⟩⟩,⟨⟨(R Z405 u104 104),Z3826,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u56 Z1205 56),Z4676,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2112,Z5750,Z2112,Z2112⟩,⟨(R u121 Z2939 121),Z7303,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z674,(R Z4046 u8 8),Z674,Z674⟩,⟨(R u27 Z1404 27),(R Z4838 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,(R Z6264 u104 104),Z2389,Z2389⟩,⟨Z3175,Z7456,Z3175,Z3175⟩⟩,⟨⟨(R Z801 u8 8),Z4260,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1547,Z5110,Z1547,Z1547⟩,⟨Z2568,Z6676,Z2568,Z2568⟩,⟨Z3280,(R (R Z7738 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3596,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1095,Z4535,Z1095,Z1095⟩,⟨(R (R Z1867 u98 98) u104 104),Z5431,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u56 Z2808 56),Z6976,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u74 Z508 74),Z3875,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1239,(R Z4752 u8 8),Z1239,Z1239⟩,⟨Z2222,Z5808,Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z7351,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4122,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1483,(R Z4883 u8 8),Z1483,Z1483⟩,⟨Z2427,(R (R Z6493 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3197,(R (R Z7633 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z819,Z4314,Z819,Z819⟩,⟨(R u27 Z1572 27),(R Z5150 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2624,Z6775,Z2624,Z2624⟩,⟨(R Z3312 u120 120),(R (R Z7761 u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R Z7807 u104 104),(R u1 Z11 1)⟩,⟨(R u18 (R Z906 u17 17) 18),Z4364,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1631,Z5192,Z1631,Z1631⟩,⟨Z2675,(R (R Z6844 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3670,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1115,Z4592,Z1115,Z1115⟩,⟨(R u101 Z1901 101),Z5521,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2866 56),Z7003,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u44 Z585 44),(R Z3990 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u74 Z1352 74),(R Z4776 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2313 101),(R Z6000 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z7388,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u7 Z733 7),Z4178,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1513,Z5072,Z1513,Z1513⟩,⟨(R u44 Z2448 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3241,(R Z7663 u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3473,Z7850,(R u65 Z32 65)⟩,⟨Z989,Z4444,Z989,Z989⟩,⟨Z1652,(R Z5317 u36 36),Z1652,Z1652⟩,⟨Z2700,Z6875,Z2700,Z2700⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3776,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4644,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u37 Z1972 37),Z5675,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2914 57),Z7029,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4020 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),(R Z4802 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6078,Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z7441,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4224,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1535,(R Z5092 u36 36),Z1535,Z1535⟩,⟨Z2488,Z6590,Z2488,Z2488⟩,⟨Z3268,(R (R Z7691 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1036 u82 82),Z4496,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1791,Z5385,Z1791,Z1791⟩,⟨(R u56 Z2768 56),Z6934,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3841,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨(R u74 Z2162 74),(R Z5755 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2943 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z681,Z4064,Z681,Z681⟩,⟨(R u91 Z1424 91),(R Z4853 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6282,Z2404,Z2404⟩,⟨Z3180,(R Z7463 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z806,(R Z4276 u36 36),Z806,Z806⟩,⟨Z1551,Z5115,Z1551,Z1551⟩,⟨(R (R Z2590 u82 82) u98 98),Z6719,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨(R u56 Z3284 56),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z175,Z3614,Z175,Z175⟩,⟨(R u21 Z1099 21),Z4546,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1880 37),Z5445,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2815 56),Z6980,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u27 Z515 27),Z3880,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1250 u120 120),(R (R Z4758 u8 8) u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u44 Z2229 44),Z5816,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4132,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1496,(R Z4891 u8 8),Z1496,Z1496⟩,⟨Z2432,Z6510,Z2432,Z2432⟩,⟨Z3201,(R (R Z7643 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z823,Z4322,Z823,Z823⟩,⟨(R u91 Z1586 91),Z5159,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R (R Z6819 u34 34) u98 98),Z2632,Z2632⟩,⟨Z3317,(R (R Z7765 u34 34) u98 98),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,(R Z7812 u104 104),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4380,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,Z5205,Z1636,Z1636⟩,⟨Z2682,(R Z6848 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3692,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1141,Z4600,Z1141,Z1141⟩,⟨(R u101 Z1939 101),Z5579,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2870 56),(R Z7011 u104 104),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3996 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1378 91),(R Z4782 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z6038,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,(R (R Z7424 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z751,Z4186,Z751,Z751⟩,⟨Z1518,(R Z5078 u36 36),Z1518,Z1518⟩,⟨(R u44 Z2452 44),(R (R Z6558 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,Z7674,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1002 18),Z4460,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1656,Z5338,Z1656,Z1656⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6881,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z391,Z3784,Z391,Z391⟩,⟨(R (R Z1195 u71 71) u85 85),Z4656,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1996 101),Z5691,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),Z7034,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,(R Z4028 u8 8),Z647,Z647⟩,⟨(R u27 Z1396 27),(R Z4806 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2376,Z6090,Z2376,Z2376⟩,⟨(R u121 Z3144 121),(R (R Z7447 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z781,Z4230,Z781,Z781⟩,⟨Z1539,Z5097,Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z6654,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3272 56),(R (R Z7695 u34 34) u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u82 82),Z4512,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1812,Z5401,Z1812,Z1812⟩,⟨Z2797,Z6940,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z488 74),Z3860,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1222 u8 8),Z4704,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2175 44),(R Z5776 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z691,Z4092,Z691,Z691⟩,⟨(R u91 Z1428 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,(R Z6318 u104 104),Z2409,Z2409⟩,⟨Z3186,Z7475,Z3186,Z3186⟩⟩,⟨⟨Z811,Z4288,Z811,Z811⟩,⟨(R u27 Z1558 27),Z5129,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6726,Z2594,Z2594⟩,⟨Z3296,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,⟨(R u21 Z1103 21),(R Z4556 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5474,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2853 u120 120),Z6988,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3884,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4762 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2236 44),Z5845,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,⟨Z1501,(R Z4902 u8 8),Z1501,Z1501⟩,⟨(R u44 Z2436 44),(R (R Z6533 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,(R (R Z7648 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z827,(R Z4332 u36 36),Z827,Z827⟩,⟨(R u91 Z1596 91),Z5171,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,Z6824,Z2644,Z2644⟩,⟨Z3331,(R Z7770 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,(R Z7816 u104 104),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4412,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,Z5215,Z1643,Z1643⟩,⟨Z2689,(R Z6860 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z289,Z3746,Z289,Z289⟩,⟨(R Z1145 u85 85),Z4614,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,Z5591,Z1958,Z1958⟩,⟨(R u56 Z2874 56),(R Z7015 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4004 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),(R Z4786 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,(R (R Z6061 u34 34) u98 98),Z2341,Z2341⟩,⟨(R Z3102 u108 108),Z7429,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z760,Z4195,Z760,Z760⟩,⟨Z1524,Z5083,Z1524,Z1524⟩,⟨Z2464,(R (R Z6562 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3259,Z7679,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3510,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1014,(R Z4474 u36 36),Z1014,Z1014⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5374 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z6922 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3810,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4668,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u121 Z2096 121),(R Z5711 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z7296,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,(R Z4040 u8 8),Z669,Z669⟩,⟨(R u27 Z1400 27),(R Z4811 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,Z6098,Z2380,Z2380⟩,⟨Z3158,(R (R Z7451 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z789,Z4250,Z789,Z789⟩,⟨Z1543,Z5104,Z1543,Z1543⟩,⟨Z2541,Z6663,Z2541,Z2541⟩,⟨Z3276,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4526,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨(R Z2803 u120 120),Z6971,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3866,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1232,Z4728,Z1232,Z1232⟩,⟨(R Z2217 u108 108),Z5793,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z700,Z4104,Z700,Z700⟩,⟨Z1447,(R Z4874 u8 8),Z1447,Z1447⟩,⟨Z2416,(R (R Z6456 u34 34) u98 98),Z2416,Z2416⟩,⟨Z3193,Z7479,Z3193,Z3193⟩⟩,⟨⟨Z815,Z4302,Z815,Z815⟩,⟨(R u27 Z1565 27),Z5137,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2616,(R (R Z6769 u34 34) u98 98),Z2616,Z2616⟩,⟨Z3303,(R (R Z7757 u34 34) u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z186,Z3645,Z186,Z186⟩,⟨(R u18 Z1107 18),(R Z4566 u36 36),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1892 101),Z5479,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2857 u120 120),(R (R (R Z6993 u34 34) u98 98) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3976 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4767 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z5872,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4154,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1505,Z5059,Z1505,Z1505⟩,⟨(R u44 Z2440 44),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3209,(R Z7652 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4343,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1618,Z5180,Z1618,Z1618⟩,⟨Z2649,(R (R Z6829 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3352,(R Z7774 u104 104),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7804 u104 104),(R u1 Z5 1)⟩,⟨(R u18 Z901 18),Z4358,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1627,Z5186,Z1627,Z1627⟩,⟨(R u56 Z2660 56),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z191,Z3665,Z191,Z191⟩,⟨(R u18 Z1112 18),(R Z4582 u36 36),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1897 101),Z5507,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2863 56),(R (R Z6999 u34 34) u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z565,(R Z3984 u8 8),Z565,Z565⟩,⟨(R u18 Z1325 18),(R Z4772 u8 8),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u101 Z2307 101),(R (R Z5990 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7383,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,Z4166,Z728,Z728⟩,⟨Z1510,Z5066,Z1510,Z1510⟩,⟨Z2445,(R (R Z6550 u34 34) u98 98),Z2445,Z2445⟩,⟨Z3234,Z7658,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z7841,(R u65 Z29 65)⟩,⟨(R u91 Z980 91),(R Z4432 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5305,Z1649,Z1649⟩,⟨Z2697,Z6871,Z2697,Z2697⟩⟩,⟨⟨Z298,Z3754,Z298,Z298⟩,⟨(R u21 Z1152 21),Z4632,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1969 37),(R Z5663 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),Z7026,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z634,(R Z4014 u8 8),Z634,Z634⟩,⟨(R u91 Z1388 91),(R Z4799 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z6068,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z7435,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,Z4208,Z773,Z773⟩,⟨Z1530,Z5089,Z1530,Z1530⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6570 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3265,Z7685,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1033,Z4488,Z1033,Z1033⟩,⟨(R Z1786 u36 36),(R Z5380 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2755 56),Z6928,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,⟨Z1206,Z4682,Z1206,Z1206⟩,⟨Z2117,Z5751,Z2117,Z2117⟩,⟨(R u121 Z2940 121),Z7304,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,(R Z4048 u8 8),Z675,Z675⟩,⟨(R u91 Z1421 91),(R Z4840 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6270,Z2392,Z2392⟩,⟨Z3176,Z7458,Z3176,Z3176⟩⟩,⟨⟨(R Z802 u8 8),Z4264,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1548,Z5112,Z1548,Z1548⟩,⟨Z2578,Z6684,Z2578,Z2578⟩,⟨(R u56 Z3281 56),(R (R Z7739 u34 34) u98 98),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3598,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4536,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5432,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2810 56),Z6977,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u74 Z509 74),Z3876,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1241,(R Z4753 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2224 44),Z5809,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,⟨Z1489,(R Z4886 u8 8),Z1489,Z1489⟩,⟨Z2429,(R (R Z6494 u34 34) u98 98),Z2429,Z2429⟩,⟨Z3198,Z7637,Z3198,Z3198⟩⟩,⟨⟨Z820,Z4316,Z820,Z820⟩,⟨(R u91 Z1580 91),(R Z5151 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z6776,Z2626,Z2626⟩,⟨(R Z3314 u120 120),(R (R Z7762 u34 34) u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R Z7809 u104 104),(R u1 Z16 1)⟩,⟨(R u18 (R Z908 u17 17) 18),Z4367,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1632,Z5196,Z1632,Z1632⟩,⟨Z2676,(R (R Z6845 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3689,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1135,Z4594,Z1135,Z1135⟩,⟨(R u101 Z1902 101),Z5530,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2867 56),Z7005,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z592 74),(R Z3991 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1355 u82 82),(R Z4777 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2316 101),Z6006,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z7392,Z3074,Z3074⟩⟩,⟨⟨Z737,Z4180,Z737,Z737⟩,⟨Z1514,Z5073,Z1514,Z1514⟩,⟨Z2449,(R (R Z6555 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3245,(R Z7664 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,Z7852,(R u65 Z33 65)⟩,⟨(R u18 Z992 18),Z4446,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1653,Z5318,Z1653,Z1653⟩,⟨(R u37 Z2703 37),Z6878,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3778,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4648,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5677,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u57 Z2915 57),Z7031,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4022 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1392 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,Z6082,Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z7442,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4226,Z777,Z777⟩,⟨Z1536,Z5093,Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R Z6614 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3269 56),(R (R Z7692 u34 34) u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1037 u82 82),Z4504,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1799,Z5387,Z1799,Z1799⟩,⟨Z2771,Z6935,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3854,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u56 Z1214 56),Z4690,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5759 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z7334,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,Z4080,Z685,Z685⟩,⟨(R u91 Z1425 91),(R Z4857 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2406,(R (R Z6309 u34 34) u98 98),Z2406,Z2406⟩,⟨Z3181,(R Z7464 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z808,Z4278,Z808,Z808⟩,⟨Z1552,Z5116,Z1552,Z1552⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6721 u34 34) u98 98),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3291,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z176,Z3615,Z176,Z176⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4548,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u37 Z1882 37),Z5452,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2847,(R (R Z6982 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),Z3881,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u120 120),(R Z4759 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2230 44),Z5820,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4136,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1498 u85 85),(R Z4892 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2433,Z6518,Z2433,Z2433⟩,⟨Z3202,(R (R (R Z7644 u34 34) u98 98) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z824,Z4324,Z824,Z824⟩,⟨(R u91 Z1590 91),Z5162,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,⟨Z3319,(R (R Z7766 u34 34) u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7813 u104 104),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R Z4384 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z5208,Z1640,Z1640⟩,⟨Z2683,Z6851,Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3696,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4604,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1940 101),Z5584,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2871 56),(R Z7012 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3998 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1379 91),(R Z4783 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z6040,Z2325,Z2325⟩,⟨(R Z3099 u108 108),Z7425,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z753,Z4188,Z753,Z753⟩,⟨Z1519,Z5079,Z1519,Z1519⟩,⟨(R u44 Z2453 44),(R (R Z6559 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3253,Z7675,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3496,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1003 18),Z4464,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1657,(R Z5353 u36 36),Z1657,Z1657⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6917,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z393,Z3786,Z393,Z393⟩,⟨(R Z1196 u85 85),Z4662,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z5700,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7035,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,(R Z4030 u8 8),Z665,Z665⟩,⟨(R u27 Z1397 27),(R Z4807 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2377,Z6094,Z2377,Z2377⟩,⟨(R u121 Z3149 121),(R (R Z7448 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,Z4242,Z783,Z783⟩,⟨Z1540,Z5099,Z1540,Z1540⟩,⟨(R u121 Z2529 121),Z6658,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3273 56),(R (R Z7696 u34 34) u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1044 21),(R Z4516 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1813,Z5403,Z1813,Z1813⟩,⟨(R Z2800 u120 120),Z6942,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z3861,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1228,Z4708,Z1228,Z1228⟩,⟨(R u44 Z2179 44),(R Z5777 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2948 57),Z7339,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4096,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1429 91),(R Z4869 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6332,Z2411,Z2411⟩,⟨Z3187,Z7476,Z3187,Z3187⟩⟩,⟨⟨Z812,Z4290,Z812,Z812⟩,⟨(R u27 Z1559 27),Z5132,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2597,Z6727,Z2597,Z2597⟩,⟨Z3297,(R (R Z7754 u34 34) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨(R u21 Z1104 21),(R Z4560 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1889 101),Z5475,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2854 u120 120),Z6989,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4763 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),Z5851,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),(R Z7362 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z713,Z4148,Z713,Z713⟩,⟨Z1502,Z4906,Z1502,Z1502⟩,⟨Z2437,(R (R Z6534 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3206,(R (R Z7649 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z828,Z4334,Z828,Z828⟩,⟨(R u91 Z1597 91),Z5172,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,Z6825,Z2646,Z2646⟩,⟨Z3339,(R Z7771 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7817 u104 104),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4416,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z5233,Z1644,Z1644⟩,⟨Z2693,(R Z6861 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z294,Z3749,Z294,Z294⟩,⟨(R (R Z1146 u82 82) u85 85),Z4616,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),Z5601,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2875 56),Z7022,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z618,(R Z4006 u8 8),Z618,Z618⟩,⟨(R u91 Z1383 91),(R Z4787 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,(R (R Z6062 u34 34) u98 98),Z2342,Z2342⟩,⟨(R Z3103 u108 108),Z7430,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z763,Z4196,Z763,Z763⟩,⟨Z1526,Z5085,Z1526,Z1526⟩,⟨Z2465,(R (R Z6563 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3260,Z7680,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3512,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1021,(R Z4476 u36 36),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),Z6923,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3816,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5735,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z670,(R Z4042 u8 8),Z670,Z670⟩,⟨(R u27 Z1401 27),(R Z4812 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2381,Z6248,Z2381,Z2381⟩,⟨Z3172,(R (R Z7452 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z793,Z4254,Z793,Z793⟩,⟨Z1544,Z5106,Z1544,Z1544⟩,⟨(R u18 Z2554 18),Z6673,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3277,(R (R Z7735 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3579,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4528,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1854,Z5416,Z1854,Z1854⟩,⟨(R Z2805 u120 120),(R (R Z6972 u34 34) u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3868,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1233,Z4730,Z1233,Z1233⟩,⟨(R Z2219 u108 108),Z5796,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),Z7347,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,⟨(R u21 Z1455 21),(R Z4875 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2417,(R Z6464 u104 104),Z2417,Z2417⟩,⟨Z3194,Z7481,Z3194,Z3194⟩⟩,⟨⟨Z816,Z4304,Z816,Z816⟩,⟨(R u27 Z1566 27),Z5143,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2619,Z6770,Z2619,Z2619⟩,⟨Z3306,(R (R Z7758 u34 34) u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z187,Z3647,Z187,Z187⟩,⟨(R u18 Z1108 18),(R Z4568 u36 36),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1893 101),Z5480,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2858,(R (R Z6995 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),(R Z3978 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4768 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),Z5954,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7372 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z717,Z4156,Z717,Z717⟩,⟨Z1506,Z5061,Z1506,Z1506⟩,⟨(R u44 Z2441 44),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3210,Z7654,Z3210,Z3210⟩⟩,⟨⟨(R u18 Z894 18),Z4344,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1620,Z5181,Z1620,Z1620⟩,⟨(R u56 Z2652 56),Z6830,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3353,(R Z7775 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R Z7805 u104 104),(R u1 Z7 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4360,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1628,Z5190,Z1628,Z1628⟩,⟨Z2662,(R (R Z6842 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z192,Z3666,Z192,Z192⟩,⟨(R u18 Z1113 18),(R Z4584 u36 36),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1898 101),Z5508,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2864 56),(R (R Z7000 u34 34) u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u44 Z574 44),(R Z3986 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1330 u10 10),(R (R Z4774 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2310 101),(R (R Z5992 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7384,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u7 Z729 7),Z4168,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1511,Z5067,Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R (R Z6552 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,(R Z7661 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,Z7843,(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4436,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z5312,Z1650,Z1650⟩,⟨(R Z2698 u120 120),Z6872,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3756,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u7 Z1158 7),Z4638,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u37 Z1970 37),(R Z5666 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2881 56),Z7027,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z637,(R Z4016 u8 8),Z637,Z637⟩,⟨(R u91 Z1389 91),(R Z4800 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R Z6070 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),Z7438,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4210,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1531,Z5090,Z1531,Z1531⟩,⟨(R (R Z2486 u104 104) u108 108),Z6578,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3266 56),(R (R Z7688 u34 34) u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1034,Z4490,Z1034,Z1034⟩,⟨(R Z1787 u36 36),(R Z5381 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2764 56),Z6929,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3829,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u56 Z1208 56),Z4684,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2129 44),Z5752,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2941 121),Z7305,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,Z4050,Z679,Z679⟩,⟨(R u91 Z1422 91),(R Z4842 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z6278,Z2401,Z2401⟩,⟨Z3178,Z7459,Z3178,Z3178⟩⟩,⟨⟨(R Z803 u8 8),Z4268,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,Z5113,Z1549,Z1549⟩,⟨(R Z2588 u98 98),Z6694,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u56 Z3282 56),(R (R Z7740 u34 34) u98 98),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z172,Z3603,Z172,Z172⟩,⟨(R u21 Z1097 21),Z4542,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5441,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2811 56),Z6978,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z510 74),Z3877,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1244,(R Z4754 u8 8),Z1244,Z1244⟩,⟨(R u44 Z2226 44),Z5814,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z706,Z4128,Z706,Z706⟩,⟨(R Z1494 u85 85),(R Z4887 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2430,(R (R Z6495 u34 34) u98 98),Z2430,Z2430⟩,⟨Z3199,Z7638,Z3199,Z3199⟩⟩,⟨⟨Z821,Z4318,Z821,Z821⟩,⟨(R u91 Z1584 91),(R Z5154 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R (R Z6783 u34 34) u98 98),Z2627,Z2627⟩,⟨(R Z3315 u120 120),(R (R Z7763 u34 34) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3384,(R Z7810 u104 104),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z936,Z4368,Z936,Z936⟩,⟨Z1634,(R Z5198 u36 36),Z1634,Z1634⟩,⟨Z2677,(R (R Z6846 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1136,Z4596,Z1136,Z1136⟩,⟨(R u101 Z1903 101),Z5536,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2868 56),Z7007,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z593 74),(R Z3992 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1371 27),(R Z4778 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),Z6018,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,Z7394,Z3089,Z3089⟩⟩,⟨⟨(R u7 Z739 7),Z4182,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1515,Z5074,Z1515,Z1515⟩,⟨Z2450,(R (R Z6556 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3246,(R Z7665 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,Z4448,Z995,Z995⟩,⟨Z1654,Z5328,Z1654,Z1654⟩,⟨(R u37 Z2708 37),Z6879,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3780,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5678,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u57 Z2923 57),Z7032,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4024 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),(R Z4804 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z6084,Z2371,Z2371⟩,⟨(R u121 Z3142 121),(R (R Z7444 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,Z4227,Z778,Z778⟩,⟨Z1537,Z5095,Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R Z6616 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3270,(R (R Z7693 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u82 82),Z4506,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1801,Z5388,Z1801,Z1801⟩,⟨(R Z2778 u38 38),(R (R Z6936 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3858,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1216 56),Z4692,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2170,(R Z5772 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z7335 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z686,(R Z4084 u36 36),Z686,Z686⟩,⟨(R u91 Z1426 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2407,(R (R Z6310 u34 34) u98 98),Z2407,Z2407⟩,⟨Z3182,(R Z7465 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z809,Z4284,Z809,Z809⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z6723 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3293,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4550,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u37 Z1883 37),(R Z5467 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2850,Z6983,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z524 27),Z3882,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1252 u120 120),(R Z4760 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2233 44),Z5837,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4140,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1499 u85 85),(R Z4896 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2434,Z6520,Z2434,Z2434⟩,⟨Z3203,(R (R Z7646 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z825,Z4327,Z825,Z825⟩,⟨(R u91 Z1591 91),Z5163,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,(R Z6821 u104 104),Z2641,Z2641⟩,⟨Z3325,(R (R Z7767 u34 34) u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R Z7814 u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4398,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z5210,Z1641,Z1641⟩,⟨Z2687,(R Z6858 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3742,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4610,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1941 101),Z5586,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2872 56),(R Z7013 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4000 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1380 91),(R Z4784 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z6044,Z2329,Z2329⟩,⟨Z3100,(R Z7426 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z754,Z4192,Z754,Z754⟩,⟨Z1520,Z5081,Z1520,Z1520⟩,⟨(R u44 Z2454 44),(R (R Z6560 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3257,Z7676,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3508,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1005 18),Z4468,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1658,Z5354,Z1658,Z1658⟩,⟨(R u101 Z2729 101),Z6920,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z396,Z3787,Z396,Z396⟩,⟨(R (R Z1197 u71 71) u85 85),Z4664,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5705,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2932 121),Z7036,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R Z4032 u8 8),Z666,Z666⟩,⟨(R u27 Z1398 27),(R Z4808 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2378,Z6095,Z2378,Z2378⟩,⟨(R u121 Z3150 121),(R (R Z7449 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z784,Z4246,Z784,Z784⟩,⟨Z1541,Z5100,Z1541,Z1541⟩,⟨(R u121 Z2532 121),Z6660,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3274,Z7701,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1046 21),Z4520,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨(R Z2801 u120 120),Z6943,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z3862,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1229,Z4724,Z1229,Z1229⟩,⟨Z2207,(R Z5780 u36 36),Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z7340,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4098,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1430 91),(R Z4870 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z6338,Z2414,Z2414⟩,⟨Z3188,Z7477,Z3188,Z3188⟩⟩,⟨⟨Z813,Z4292,Z813,Z813⟩,⟨(R u27 Z1560 27),Z5135,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z6729,Z2600,Z2600⟩,⟨Z3300,(R (R Z7755 u34 34) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z184,Z3642,Z184,Z184⟩,⟨(R u21 Z1105 21),(R Z4562 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1890 101),Z5476,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2855 u120 120),Z6990,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3951,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4765 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2242 44),Z5854,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),Z7365,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4150 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1503,(R Z4911 u36 36),Z1503,Z1503⟩,⟨Z2438,(R (R Z6535 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3207,(R (R Z7650 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z829,Z4336,Z829,Z829⟩,⟨(R u91 Z1598 91),Z5176,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,Z6826,Z2647,Z2647⟩,⟨Z3341,(R Z7772 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3447,Z7834,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4420,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,(R Z5248 u36 36),Z1646,Z1646⟩,⟨(R Z2694 u120 120),(R Z6862 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z295,Z3750,Z295,Z295⟩,⟨(R Z1147 u82 82),Z4624,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1960 37),(R Z5611 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2876 56),Z7023,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z621,(R Z4008 u8 8),Z621,Z621⟩,⟨(R u91 Z1384 91),(R Z4788 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,(R (R Z6063 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3105,Z7431,Z3105,Z3105⟩⟩,⟨⟨Z766,Z4200,Z766,Z766⟩,⟨Z1527,Z5086,Z1527,Z1527⟩,⟨Z2471,(R (R Z6564 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3262,Z7682,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z1022,Z4478,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6924 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3817,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1202,Z4672,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5736,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R Z7299 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,(R Z4043 u8 8),Z671,Z671⟩,⟨(R u27 Z1402 27),(R Z4815 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R Z6254 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3173,(R Z7453 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z796,Z4256,Z796,Z796⟩,⟨Z1545,Z5107,Z1545,Z1545⟩,⟨(R u18 Z2559 18),Z6674,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨(R u56 Z3278 56),(R (R Z7736 u34 34) u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3589,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4530,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5420,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2806,Z6973,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z506 74),Z3873,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨(R Z2220 u108 108),Z5799,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7349,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4114,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1470,(R Z4876 u8 8),Z1470,Z1470⟩,⟨Z2418,Z6472,Z2418,Z2418⟩,⟨Z3195,Z7483,Z3195,Z3195⟩⟩,⟨⟨Z817,Z4308,Z817,Z817⟩,⟨(R u27 Z1570 27),Z5146,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,(R Z6771 u104 104),Z2621,Z2621⟩,⟨Z3309,(R (R Z7759 u34 34) u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z188,Z3651,Z188,Z188⟩,⟨Z1109,(R Z4572 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1894 101),Z5491,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2860 56),(R (R Z6996 u34 34) u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3980 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4769 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z5966,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7373 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z721,Z4160,Z721,Z721⟩,⟨Z1507,Z5062,Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3211,Z7655,Z3211,Z3211⟩⟩,⟨⟨(R u18 Z895 18),Z4346,(R u18 Z895 18),(R u18 Z895 18)⟩,⟨Z1621,Z5182,Z1621,Z1621⟩,⟨(R u56 Z2654 56),Z6833,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3359,Z7783,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z7806 u104 104),(R u1 Z9 1)⟩,⟨(R u18 (R Z905 u17 17) 18),Z4362,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1629,Z5191,Z1629,Z1629⟩,⟨(R u56 Z2665 56),(R (R Z6843 u34 34) u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z193,Z3668,Z193,Z193⟩,⟨(R u18 Z1114 18),(R Z4588 u36 36),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1899 101),Z5510,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2865 56),(R Z7001 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u44 Z583 44),(R Z3988 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u74 Z1345 74),(R Z4775 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2311 101),(R Z5998 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7385,Z3052,Z3052⟩⟩,⟨⟨Z731,Z4172,Z731,Z731⟩,⟨Z1512,Z5071,Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R (R Z6553 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,(R Z7662 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7849,(R u65 Z31 65)⟩,⟨Z985,Z4440,Z985,Z985⟩,⟨Z1651,Z5315,Z1651,Z1651⟩,⟨(R Z2699 u120 120),Z6874,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3757,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4640,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5670 u36 36),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2885 56),Z7028,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4018 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),(R Z4801 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R Z6072 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3136 121),Z7440,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4212,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1533,Z5091,Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),Z6582,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3267,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3525,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z4492,Z1035,Z1035⟩,⟨(R Z1788 u36 36),Z5383,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2766 56),Z6930,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3830,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u56 Z1210 56),Z4686,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u74 Z2150 74),(R Z5754 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2942 121),Z7332,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,⟨(R u91 Z1423 91),(R Z4846 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z6280,Z2403,Z2403⟩,⟨Z3179,(R Z7462 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z805,Z4272,Z805,Z805⟩,⟨Z1550,Z5114,Z1550,Z1550⟩,⟨(R Z2589 u82 82),Z6698,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3283,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z174,Z3613,Z174,Z174⟩,⟨(R u21 Z1098 21),Z4544,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1879 37),Z5443,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2813 56),Z6979,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z511 74),Z3879,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1249 u120 120),(R Z4756 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2227 44),Z5815,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z707,Z4130,Z707,Z707⟩,⟨(R Z1495 u85 85),(R Z4888 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2431,(R (R Z6496 u34 34) u98 98),Z2431,Z2431⟩,⟨Z3200,Z7640,Z3200,Z3200⟩⟩,⟨⟨Z822,Z4320,Z822,Z822⟩,⟨(R u91 Z1585 91),(R Z5155 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,(R Z6785 u104 104),Z2630,Z2630⟩,⟨(R Z3316 u120 120),(R (R Z7764 u34 34) u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R Z7811 u104 104),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4376,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,Z5199,Z1635,Z1635⟩,⟨Z2681,(R (R Z6847 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3691,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1137,Z4598,Z1137,Z1137⟩,⟨(R u101 Z1904 101),Z5556,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2869 56),(R Z7010 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z596,(R Z3994 u8 8),Z596,Z596⟩,⟨(R u27 Z1377 27),(R Z4781 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6026,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,Z7423,Z3093,Z3093⟩⟩,⟨⟨Z747,Z4184,Z747,Z747⟩,⟨Z1517,Z5076,Z1517,Z1517⟩,⟨Z2451,(R (R Z6557 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3247,Z7673,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u18 Z1001 18),Z4452,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1655,Z5331,Z1655,Z1655⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6880,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z390,Z3783,Z390,Z390⟩,⟨Z1183,Z4652,Z1183,Z1183⟩,⟨(R u101 Z1995 101),Z5679,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7033,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4026 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1395 27),(R Z4805 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6088,Z2374,Z2374⟩,⟨(R u121 Z3143 121),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4228,Z780,Z780⟩,⟨Z1538,Z5096,Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R Z6618 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,(R (R Z7694 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u82 82),Z4508,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1811,Z5389,Z1811,Z1811⟩,⟨Z2788,(R Z6938 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 Z1219 56),Z4700,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2172 44),(R Z5774 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2946,Z7337,Z2946,Z2946⟩⟩,⟨⟨Z687,Z4088,Z687,Z687⟩,⟨(R u91 Z1427 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2408,(R (R Z6311 u34 34) u98 98),Z2408,Z2408⟩,⟨Z3184,Z7474,Z3184,Z3184⟩⟩,⟨⟨Z810,Z4286,Z810,Z810⟩,⟨(R u27 Z1554 27),(R Z5128 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6725,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3294,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z180,Z3617,Z180,Z180⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4552,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u37 Z1885 37),(R Z5471 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2852,Z6986,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1253 u120 120),(R Z4761 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u44 Z2235 44),Z5841,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z711,Z4142,Z711,Z711⟩,⟨Z1500,(R Z4901 u8 8),Z1500,Z1500⟩,⟨Z2435,Z6522,Z2435,Z2435⟩,⟨Z3204,(R (R Z7647 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z826,Z4328,Z826,Z826⟩,⟨(R u91 Z1592 91),Z5165,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,Z6823,Z2642,Z2642⟩,⟨Z3326,(R (R Z7768 u34 34) u98 98),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R Z7815 u104 104),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4404,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,(R Z5212 u36 36),Z1642,Z1642⟩,⟨Z2688,(R Z6859 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z287,Z3743,Z287,Z287⟩,⟨(R (R Z1144 u82 82) u85 85),Z4612,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5587,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2873 56),(R Z7014 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z608,(R Z4002 u8 8),Z608,Z608⟩,⟨(R u91 Z1381 91),(R Z4785 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2333,Z6058,Z2333,Z2333⟩,⟨(R Z3101 u108 108),Z7428,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z757,Z4194,Z757,Z757⟩,⟨Z1521,Z5082,Z1521,Z1521⟩,⟨Z2455,(R (R Z6561 u34 34) u98 98),Z2455,Z2455⟩,⟨Z3258,Z7678,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4472,Z1008,Z1008⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R u101 Z2732 101),Z6921,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z400 u71 71),Z3792,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4666,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2093 121),Z5707,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7295,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R Z4038 u8 8),Z668,Z668⟩,⟨(R u27 Z1399 27),(R Z4810 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,Z6096,Z2379,Z2379⟩,⟨Z3155,(R (R Z7450 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z787,Z4248,Z787,Z787⟩,⟨Z1542,Z5101,Z1542,Z1542⟩,⟨Z2537,Z6662,Z2537,Z2537⟩,⟨(R u56 Z3275 56),Z7719,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3574,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1051 21),Z4524,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1815,Z5409,Z1815,Z1815⟩,⟨(R Z2802 u120 120),Z6944,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 Z499 74),Z3864,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1230,Z4726,Z1230,Z1230⟩,⟨Z2214,Z5789,Z2214,Z2214⟩,⟨(R u57 Z2950 57),Z7341,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z699,Z4100,Z699,Z699⟩,⟨Z1446,(R Z4871 u8 8),Z1446,Z1446⟩,⟨Z2415,(R (R Z6454 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3192,Z7478,Z3192,Z3192⟩⟩,⟨⟨Z814,Z4296,Z814,Z814⟩,⟨(R u27 Z1564 27),Z5136,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2604,Z6767,Z2604,Z2604⟩,⟨Z3302,(R (R Z7756 u34 34) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z185,Z3644,Z185,Z185⟩,⟨(R u18 Z1106 18),(R Z4564 u36 36),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1891 101),Z5478,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2856 u120 120),(R (R Z6992 u34 34) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3974 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4766 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z5866,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7366,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4152 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1504,Z5021,Z1504,Z1504⟩,⟨Z2439,(R (R Z6536 u34 34) u98 98),Z2439,Z2439⟩,⟨Z3208,(R (R Z7651 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z872 65),Z4342,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z5177,Z1606,Z1606⟩,⟨(R u56 Z2648 56),Z6827,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3351,(R Z7773 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z7836,(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4424,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5282,Z1647,Z1647⟩,⟨(R Z2695 u120 120),Z6869,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z296,Z3752,Z296,Z296⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z5636,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2877 56),Z7024,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z624,(R (R Z4010 u8 8) u36 36),Z624,Z624⟩,⟨(R u91 Z1385 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,(R (R Z6064 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z7432,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4206,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1528,Z5087,Z1528,Z1528⟩,⟨Z2477,(R (R Z6566 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3263,Z7683,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z4480,Z1025,Z1025⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2748 u85 85),Z6926,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3823,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1203,Z4674,Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z5737,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R Z4044 u8 8),Z673,Z673⟩,⟨(R u27 Z1403 27),(R Z4827 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R Z6262 u104 104),Z2388,Z2388⟩,⟨Z3174,Z7455,Z3174,Z3174⟩⟩,⟨⟨(R Z799 u8 8),Z4258,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1546,Z5109,Z1546,Z1546⟩,⟨(R Z2562 u34 34),Z6675,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨(R u56 Z3279 56),(R (R Z7737 u34 34) u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3591,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4532,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5421 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2807 56),(R Z6974 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u74 Z507 74),Z3874,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1238,(R Z4751 u8 8),Z1238,Z1238⟩,⟨(R Z2221 u108 108),Z5805,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),Z7350,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4116,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1476,(R Z4882 u8 8),Z1476,Z1476⟩,⟨Z2420,Z6484,Z2420,Z2420⟩,⟨Z3196,Z7485,Z3196,Z3196⟩⟩,⟨⟨Z818,Z4312,Z818,Z818⟩,⟨(R u27 Z1571 27),(R Z5148 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z6773,Z2623,Z2623⟩,⟨(R Z3311 u120 120),(R (R Z7760 u34 34) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z189,Z3661,Z189,Z189⟩,⟨Z1110,(R Z4578 u36 36),Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z5492,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2861 56),(R (R Z6997 u34 34) u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3982 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R Z4770 u8 8),Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z5970,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7374 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,⟨Z1508,(R Z5063 u36 36),Z1508,Z1508⟩,⟨Z2443,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2443,Z2443⟩,⟨Z3219,Z7656,Z3219,Z3219⟩⟩,⟨⟨(R u18 Z896 18),Z4348,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1622,Z5184,Z1622,Z1622⟩,⟨Z2656,Z6835,Z2656,Z2656⟩,⟨Z3372,Z7789,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35242 ok35242)
