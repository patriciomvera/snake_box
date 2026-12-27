import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s39042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8707746005082144538672) (lf 57349)) (node (lf 15235063971) (lf 1135002772938129454) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705601584) (lf 783718700582027304) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15369543845) (lf 936856482619195460) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152083657146372) (lf 3211631) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 130304812884133) (lf 117657073090646) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679499) (lf 1144046258828066868) (lf 1679499) (lf 1679499)) (node (lf 1648386739695894574) (lf 7305649320498383061004) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 46732801122323) (lf 13087408224) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482931) (lf 131952670801960) (lf 1482931) (lf 1482931)) (node (lf 46734814781461) (lf 891811141905858572) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039993) (lf 7231970431693979353102) (lf 2039993) (lf 2039993))) (node (node (lf 1286173) (lf 1116979578335592478) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 7822122132363240767512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980287645) (lf 999897533902471194) (lf 16980287645) (lf 16980287645)) (node (lf 3211529) (lf 8707601877799440515098) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3293509) (lf 882808889648119868) (lf 1138823)) (node (lf 125906229502117) (lf 864793392365174842) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 98967590010932) (lf 1728707) (lf 1728707)) (node (lf 16175128777) (lf 999913478498795600) (lf 16175128777) (lf 16175128777))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243471) (lf 139651063988320) (lf 4228243471) (lf 4228243471)) (node (lf 15906480325) (lf 1080989267780206656) (lf 15906480325) (lf 15906480325)) (node (lf 2023669) (lf 8707709956493916209164) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 107213927677976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1026916382216585262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 135799082319884) (lf 16443416725) (lf 16443416725)) (node (lf 16846119099) (lf 8707800029585975410702) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861589) (lf 131952670761000) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187757) (lf 711654509474201628) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232909938719) (lf 999897534573559844) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195157) (lf 8191237158922709663770) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 8707800059272789360708) (lf 1409392645)) (node (lf 15503532199) (lf 107215269396544) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 131955623821396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080990369708572840) (lf 5460875833932270125068) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 113810124972175) (lf 102263910064186) (lf 113810124972175) (lf 113810124972175)) (node (lf 167129056133160) (lf 139654084452478) (lf 167129056133160) (lf 167129056133160)) (node (lf 14027448519) (lf 9372081006510169096264) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 1062926486464200716) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 1116994971833925690) (lf 2023591) (lf 2023591)) (node (lf 14430150857) (lf 1062947927880466446) (lf 14430150857) (lf 14430150857)) (node (lf 2089087) (lf 738671711339446292) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 107215270019136) (lf 10671579287) (lf 10671579287)) (node (lf 139100905906333) (lf 9371756723147742019612) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088922192) (lf 936847140595564592) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3490077) (lf 8191147092427720228900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 131954818703432) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7379562416274619760686) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 7674512144379207122956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027202705) (lf 107214061830190) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 1026906486611935260) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360118984) (lf 1112467182681440268) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443547829) (lf 8707556835206096961550) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738724379) (lf 1116999920441557020) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526441) (lf 1144031962760986710) (lf 12953526441) (lf 12953526441)) (node (lf 6376087635) (lf 1112518860265586708) (lf 6376087635) (lf 6376087635)) (node (lf 70926620958785) (lf 8191237155624174780436) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12953313433) (lf 138551552737404) (lf 12953313433) (lf 12953313433)) (node (lf 12953575611) (lf 1144046257217454108) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 891816088298897468) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260715) (lf 891802894763343908) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 8707755012281399296048) (lf 155655)) (node (lf 10773132748219717271556) (lf 878304193998700596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575601) (lf 9371846801737359360040) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 1112518863486812228) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171595) (lf 3342703) (lf 1171595) (lf 1171595)) (node (lf 1062952877965025444) (lf 1144031962425442390) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695883) (lf 1080973874214535226) (lf 1695883) (lf 1695883)) (node (lf 16174948529) (lf 738667313292935180) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801187861) (lf 126456924602470) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 102266125287482) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304852) (lf 936847138179645452) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389615675) (lf 8707709957593427836942) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 107213927809064) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 864785696656195608) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553096568988) (lf 806241101328810020) (lf 138553096568988) (lf 138553096568988)) (node (lf 3195149) (lf 7674638252865355120666) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3227975) (lf 891816088902877244) (lf 1204363)) (node (lf 8412526037914533249156) (lf 131953878720570) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530236715013) (lf 900822191598796858) (lf 55530236715013) (lf 55530236715013)) (node (lf 16712081637) (lf 1062963869255565392) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 4228243471) (lf 1144039659006836836) (lf 4228243471) (lf 4228243471)) (node (lf 15906480269) (lf 1144046259633373248) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 8191237151226128269324) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 878307490654584856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515699) (lf 837768496401563700) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 806234502782550030) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 1062927585975828494) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1548445) (lf 1134999474403246120) (lf 1548445) (lf 1548445)) (node (lf 103916399599773) (lf 7379454319987958022172) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664121374) (lf 98417297588260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408153) (lf 8191246166121964421146) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 1062957272789778500) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 131954483134528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 16107536480) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 6936615359831718608908) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 85771571781660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 1144050657881211000) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 1144050653250650208) (lf 13893165199) (lf 13893165199)) (node (lf 8389566517) (lf 6936642382528994508814) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 878297595318222876) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 131954281414720) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 806234503185203220) (lf 14430052505) (lf 14430052505)) (node (lf 140204511772862) (lf 7674638249566820237332) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10671546511) (lf 117659288035414) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808194401632412) (lf 9371783744745506291740) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504023779) (lf 999895882286219312) (lf 15504023779) (lf 15504023779)) (node (lf 3490079) (lf 7305757420083579682852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3457381) (lf 4764852231) (lf 4764852231)) (node (lf 163831125229602) (lf 1135017070347386952) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646791) (lf 1080973873409228846) (lf 1646791) (lf 1646791)) (node (lf 139104127590573) (lf 6051225687487578062860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 102264246198330) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 1144000076923781148) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360086160) (lf 738667308125552652) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974951) (lf 7231862345302922264590) (lf 974951) (lf 974951))) (node (node (lf 10404224882845128286226) (lf 94568604327966) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638710399003) (lf 139647641436256) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255135771) (lf 806241100657721370) (lf 8255135771) (lf 8255135771)) (node (lf 3227907) (lf 8707754996888236507156) (lf 3227907) (lf 3227907))) (node (node (lf 12953297041) (lf 837765192699297838) (lf 12953297041) (lf 12953297041)) (node (lf 12819325103) (lf 783720903766032414) (lf 12819325103) (lf 12819325103)) (node (lf 13134568224772871192612) (lf 936852084572684348) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211569) (lf 8707863092075386617892) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 936845488106897456) (lf 548883)) (node (lf 10773348927599102173188) (lf 107214464090164) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 869299194305118384) (lf 963865989312331822) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 135802840416324) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 147336437276676) (lf 3424627) (lf 147336437276676) (lf 147336437276676)) (node (lf 8707709976289488437388) (lf 126456924258400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 1144046259230720058) (lf 1794187) (lf 1794187)) (node (lf 958563) (lf 7674638245168773726220) (lf 958563) (lf 958563))) (node (node (lf 83418980840616371656237074) (lf 136352529252472) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568007182266614972436) (lf 117659288076374) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916693) (lf 999897532962947084) (lf 14295916693) (lf 14295916693)) (node (lf 17114833147) (lf 8191237152325639897102) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361549) (lf 878304193193394216) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977629) (lf 9371729699350954491928) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 882795694904606756) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7231970438291049119770) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3195211) (lf 8707863105269526151228) (lf 1597587)) (node (lf 2751782947) (lf 1144016569262653498) (lf 2751782947) (lf 2751782947)) (node (lf 11953940565910645915652) (lf 105564659777600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711983273) (lf 135803645722704) (lf 16711983273) (lf 16711983273))) (node (node (lf 1216014782356905990) (lf 3473789) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 104465417232550) (lf 1135033563021803622) (lf 104465417232550) (lf 104465417232550)) (node (lf 663631) (lf 9371900862525073948744) (lf 663631) (lf 663631)) (node (lf 2056419) (lf 8191246158425383026700) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 131951597019160) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 131953476108340) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 1112496869630050318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599021) (lf 7674539170375017906196) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861581) (lf 95669055479854) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138589) (lf 864785696924631068) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144036915530088654) (lf 846773494955343920) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3522841) (lf 8707800036183045177370) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 8707863110767084290118) (lf 13221601413)) (node (lf 3288670245) (lf 1135014321366990912) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1144040760733057126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 24428519524) (lf 8190993956846249820172) (lf 24428519524) (lf 24428519524))) (node (node (lf 97316511015053) (lf 107212988088350) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030849705) (lf 756690508969213980) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 1144052859924365436) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 8191020979543525720078) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 878307490923020316) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 954873081829687368) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 846758101792555028) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841377) (lf 7231970434992514236436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14966841503) (lf 125357413204068) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 9371846795140289593372) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 96765614153776) (lf 15772442787) (lf 15772442787)) (node (lf 3326245) (lf 846766898489557028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3408231) (lf 13355901063) (lf 13355901063)) (node (lf 163831125229602) (lf 116557561462868) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712329) (lf 1135039059170656302) (lf 1712329) (lf 1712329)) (node (lf 9298240007368015970476) (lf 7305604284502109274124) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 107215269789760) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1116979578671136798) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 806241099718197260) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 8707601871202370748430) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426501148690) (lf 878307491057238046) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8254906427) (lf 136355549151352) (lf 8254906427) (lf 8254906427)) (node (lf 1794203) (lf 882790193923776538) (lf 1794203) (lf 1794203)) (node (lf 3326211) (lf 936830094944108564) (lf 3326211) (lf 3326211))) (node (node (lf 105563720745104) (lf 900815592314437678) (lf 105563720745104) (lf 105563720745104)) (node (lf 17114325167) (lf 1144008873956327454) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 1062952878165819452) (lf 15369789637) (lf 15369789637)) (node (lf 3375413) (lf 7305757426680649449520) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7305793462074738245692) (lf 1138821)) (node (lf 95119098552453) (lf 1116999922052169780) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 1144009974407479342) (lf 680003) (lf 680003)) (node (lf 1108012517094375590) (lf 1062958375723958342) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719399) (lf 136352529055840) (lf 3288719399) (lf 3288719399)) (node (lf 1712333) (lf 131954281021504) (lf 1712333) (lf 1712333)) (node (lf 1007699) (lf 7231970430594467725324) (lf 1007699) (lf 1007699))) (node (node (lf 99516339658901) (lf 139651064135806) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322458773) (lf 139649520631934) (lf 134702322458773) (lf 134702322458773)) (node (lf 2007253) (lf 1112518859728715788) (lf 2007253) (lf 2007253)) (node (lf 17114816747) (lf 8191246159524894654478) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361557) (lf 92368305651752) (lf 10537361557) (lf 10537361557)) (node (lf 11658630518499585720348) (lf 6420178592157042720796) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825498701911) (lf 936847139790258212) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 8707709964190497603610) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3342667) (lf 8191246189211708604484) (lf 106501)) (node (lf 6912598055) (lf 954870336271843392) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 1144019870012129344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16174882985) (lf 129750962896947) (lf 16174882985) (lf 16174882985))) (node (node (lf 87420906365063) (lf 3309953) (lf 87420906365063) (lf 87420906365063)) (node (lf 104465350049934) (lf 136355549569144) (lf 104465350049934) (lf 104465350049934)) (node (lf 5302181903) (lf 9371972920119112007752) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 8707800028486463782924) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 1134990678310223896) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 864793392700719162) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 936826795805245454) (lf 14967038103) (lf 14967038103)) (node (lf 139104664527037) (lf 6936714443421567451156) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52228882915343) (lf 102266125246522) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 7822230220953321111580) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144036915261587614) (lf 882802291974373424) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3277083) (lf 6936768495413189017636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696851353733) (lf 3342687) (lf 999913475076243536) (lf 882795696851353733)) (node (lf 11342766245) (lf 109964249792584) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1135043457082949752) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091627) (lf 6493920523659648335884) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114910844559503) (lf 11543904323) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766697) (lf 864776900026302492) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580936) (lf 108863664611398) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980549861) (lf 6936669404126758780942) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044376608787) (lf 131951865454620) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953526453) (lf 131955623592020) (lf 12953526453) (lf 12953526453)) (node (lf 136353804877976) (lf 936830094340128788) (lf 136353804877976) (lf 136353804877976)) (node (lf 70927023611969) (lf 8707709960891962720276) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10671595673) (lf 16107724972) (lf 10671595673) (lf 10671595673)) (node (lf 4228341807) (lf 1116978477548699676) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520101) (lf 882808889044140092) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522857) (lf 8707745998485074772004) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4899282969) (lf 3260781) (lf 4899282969) (lf 4899282969)) (node (lf 103915728511117) (lf 1117009268907638868) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 864790090944610356) (lf 1695949) (lf 1695949)) (node (lf 201219084435534) (lf 693631317019148300) (lf 201219084435534) (lf 201219084435534))) (node (node (lf 14161240211) (lf 116561319952468) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 810740301567524904) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 1112492471449255948) (lf 14430150867) (lf 14430150867)) (node (lf 13872528070710259515448) (lf 7674638246268285353998) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043492070650799079562) (lf 107212987695134) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 6198808653873847435288) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 891811142845382682) (lf 14698569883) (lf 14698569883)) (node (lf 3514795) (lf 6936714446720102334490) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1026927929101942830) (lf 303139) (lf 303139)) (node (lf 70922862583857) (lf 94569275064360) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443613413) (lf 891820490371940420) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 846773495559323696) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 882802292578353200) (lf 155653)) (node (lf 1351717) (lf 1135014320159031342) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568816) (lf 9297942731852075089960) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 134706081079461) (lf 1112503470323793988) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1188989886728962054) (lf 3260783) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 130303739076749) (lf 117660831187030) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695939) (lf 864793389479493690) (lf 1695939) (lf 1695939)) (node (lf 16175177937) (lf 7674584201973245181964) (lf 16175177937) (lf 16175177937))) (node (node (lf 29139004497941) (lf 125353990381668) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 1144006673993547816) (lf 1532083) (lf 1532083)) (node (lf 64327135043605) (lf 891789700019830796) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 7305757407988951777294) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 1116999920575774750) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 8412417942723020161048) (lf 1548349) (lf 1548349)) (node (lf 16980222109) (lf 1112511164086730778) (lf 16980222109) (lf 16980222109)) (node (lf 3227913) (lf 738675009874329626) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3342661) (lf 7674737350748855124028) (lf 1204359)) (node (lf 6641602578041397330052) (lf 878307492936286266) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 131953476337716) (lf 1859779) (lf 1859779)) (node (lf 16175128745) (lf 1112511167710609488) (lf 16175128745) (lf 16175128745))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516143) (lf 131956697751652) (lf 516143) (lf 516143)) (node (lf 13758931085) (lf 1080990367291850816) (lf 13758931085) (lf 13758931085)) (node (lf 2056437) (lf 846753704350023692) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309074) (lf 783709907374686232) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 131953073455150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 806225706689396750) (lf 16443416773) (lf 16443416773)) (node (lf 9372081034554964132026) (lf 936826796409225230) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286293) (lf 131954482937896) (lf 1286293) (lf 1286293)) (node (lf 139101174472891) (lf 1080950782456741916) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451359) (lf 999889285216452644) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 8707745992987516633114) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 936856483223175236) (lf 2483134469)) (node (lf 11745419427) (lf 1026927930309902400) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 117659287683158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117019166727536808) (lf 5682236762817187397644) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 113811198713999) (lf 105562444947520) (lf 113811198713999) (lf 113811198713999)) (node (lf 167130062790702) (lf 1135043454868357240) (lf 167130062790702) (lf 167130062790702)) (node (lf 14966989007) (lf 136355548954720) (lf 14966989007) (lf 14966989007)) (node (lf 8121131093) (lf 5682263785514463297550) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 94568470110236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 1135009370343440442) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 1112518859862933518) (lf 16711868629) (lf 16711868629)) (node (lf 8658083935) (lf 6936768486617095995412) (lf 8658083935) (lf 8658083935))) (node (node (lf 10671579279) (lf 109962706640968) (lf 10671579279) (lf 10671579279)) (node (lf 7084401006900703232156) (lf 7822257242551085383708) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 193522637217872) (lf 936845487502917680) (lf 193522637217872) (lf 193522637217872)) (node (lf 3359007) (lf 8707655926492527198244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 581639) (lf 3539297) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 1117002668079775816) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1080969475362652206) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823917) (lf 8191020978444014092300) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936845489248256140) (lf 98965711314996) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030833297) (lf 131951865495580) (lf 132503030833297) (lf 132503030833297)) (node (lf 941365585509941392) (lf 806225706555179020) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443416757) (lf 693632416530776078) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673615379) (lf 1144000076588236828) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 16107307104) (lf 16711688377) (lf 16711688377)) (node (lf 8255168603) (lf 98416223846420) (lf 8255168603) (lf 8255168603)) (node (lf 14167680482238152835136) (lf 8707745989688981749780) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 12953313425) (lf 139649520590974) (lf 12953313425) (lf 12953313425)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 1112497972228702268) (lf 64328208785445) (lf 64328208785445)) (node (lf 3309867) (lf 8191291207615796346916) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 891809491833110576) (lf 286727)) (node (lf 10773348927599102173218) (lf 878307492533633076) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953559225) (lf 9371900844932887904296) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 107760730013747) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1144031966183538774) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794243) (lf 9371846811632964010042) (lf 1794243) (lf 1794243)) (node (lf 132506990543024) (lf 6936768482219049484300) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 46732801122309) (lf 16107307147) (lf 46732801122309) (lf 46732801122309)) (node (lf 33538661720085) (lf 105564660170816) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287650685190164) (lf 936825696293617676) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8523833435) (lf 846754803861651470) (lf 8523833435) (lf 8523833435))) (node (node (lf 1279055281468424212) (lf 783718703467708456) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 33539064504349) (lf 131952939302936) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553096503452) (lf 846775147242684452) (lf 138553096503452) (lf 138553096503452)) (node (lf 3244301) (lf 8191147086930162090010) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3293511) (lf 8191291220809935880252) (lf 1335435)) (node (lf 8412526040113556504708) (lf 131954483085370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 1135009372222488634) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175112393) (lf 114357799878707) (lf 16175112393) (lf 16175112393))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318524477583) (lf 1144039662764933220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 8707745985290935238668) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 900803497686532120) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 864790094165835828) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 806241099852414990) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926889492541) (lf 6051225691885624573972) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021037) (lf 7822176177757792567324) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424395685918) (lf 135800692932644) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424537) (lf 8707755000186771390490) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 8191291226307494019142) (lf 4630814725)) (node (lf 1384489) (lf 1116998270033264704) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 136350985551968) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 137454793089250) (lf 7231763265011608305676) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 7600842271574581174410) (lf 85771571191836) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 106114751783085) (lf 1144052856904466556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972559) (lf 1144052852273938528) (lf 14966972559) (lf 14966972559)) (node (lf 7852564565) (lf 7231790287708884205582) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261038683667218452) (lf 878300893853155356) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639541) (lf 1116998270368809024) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 806241100255068180) (lf 16711868569) (lf 16711868569)) (node (lf 1148555360443547838) (lf 8191147083631627206676) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14966579351) (lf 11543863392) (lf 14966579351) (lf 14966579351)) (node (lf 9298010295745849426076) (lf 1080969474154692636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772459235) (lf 1062947930162167856) (lf 15772459235) (lf 15772459235)) (node (lf 3195173) (lf 7674692301558441803812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3506533) (lf 10134610055) (lf 10134610055)) (node (lf 19998818338) (lf 1144024265844047944) (lf 19998818338) (lf 19998818338)) (node (lf 14027399365) (lf 9371846805035894243374) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167116) (lf 6493947545257412608012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 107214867136570) (lf 5570207763) (lf 5570207763)) (node (lf 7084346957107568115856) (lf 94568604368926) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1080978823225868432) (lf 806234502648332300) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974935) (lf 7305649321597894688782) (lf 974935) (lf 974935))) (node (node (lf 10404368998033204142098) (lf 783713205909569566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 1144039659342381156) (lf 4094124059) (lf 4094124059)) (node (lf 1827035) (lf 792718204798894106) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 891794098670321684) (lf 3252619) (lf 3252619))) (node (node (lf 12953264273) (lf 878304193596047406) (lf 12953264273) (lf 12953264273)) (node (lf 12819325087) (lf 864785697058848798) (lf 12819325087) (lf 12819325087)) (node (lf 13134604253569890156580) (lf 1112503469786923068) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244337) (lf 999889285820432420) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 8707863098672456384560) (lf 548899)) (node (lf 95119098552483) (lf 131953476067380) (lf 95119098552483) (lf 95119098552483)) (node (lf 1597507) (lf 95669055127598) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 936857586157355078) (lf 15504007367) (lf 15504007367))) (node (node (lf 17985282052) (lf 3473779) (lf 17985282052) (lf 17985282052)) (node (lf 1433647) (lf 16107266144) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 1080973874617188416) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 8191147079233580695564) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 138551552508028) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 11543904352) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 999876091076919308) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 8707745986390446866446) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861595) (lf 864783496760524840) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 1080969473886257176) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 1112496871106445348) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 7305757414586021543962) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3244363) (lf 999902479959965756) (lf 1597603)) (node (lf 3154452519) (lf 1144021520219095098) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 131954281644096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369576617) (lf 1062971569863491678) (lf 15369576617) (lf 15369576617))) (node (node (lf 1216014783430647814) (lf 3539325) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 96768768655502) (lf 1144040758518464614) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465167) (lf 9371909869724328706120) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 8707754992490189996044) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 131954482806808) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 1116991673299042356) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 891811142040076302) (lf 14967038163) (lf 14967038163)) (node (lf 139105067180221) (lf 8707556838504631844884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 107214062059566) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 131952939335708) (lf 139101174472885) (lf 139101174472885)) (node (lf 1004422578034032798) (lf 1112492473865175088) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162395) (lf 936833393478991898) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 999907977518104646) (lf 11074183301)) (node (lf 3825541157) (lf 1144019867797536832) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 136355549380728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 24428642413) (lf 8707502790911056789516) (lf 24428642413) (lf 24428642413))) (node (node (lf 114908697059469) (lf 92368641548328) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783057) (lf 94568470151196) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 9372081032898448162936) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114405) (lf 8707529813608332689422) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253525) (lf 85771235885084) (lf 1253525) (lf 1253525)) (node (lf 3825541145) (lf 109960827240520) (lf 3825541145) (lf 3825541145)) (node (lf 16711753881) (lf 882803943187972116) (lf 16711753881) (lf 16711753881)) (node (lf 70927023841345) (lf 7305757411287486660628) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 126456924831846) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 963856088607408156) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 135801498239024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375401) (lf 7305793448880598712356) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 116561319559252) (lf 103915728511141) (lf 103915728511141)) (node (lf 647235) (lf 1144046258425413678) (lf 647235) (lf 647235)) (node (lf 9298226494919463764140) (lf 7674539165976971395084) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 109960827592776) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497287824) (lf 1134993977180651550) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107619411) (lf 846753699786547212) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 6936768483318561112078) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 954870333990141982) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 138554572406908) (lf 8254873627) (lf 8254873627)) (node (lf 14967070931) (lf 882803943590625306) (lf 14967070931) (lf 14967070931)) (node (lf 3350935) (lf 8707863083279293595668) (lf 3350935) (lf 3350935))) (node (node (lf 105563720712336) (lf 900827139535339566) (lf 105563720712336) (lf 105563720712336)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 1112518862949941308) (lf 15369789605) (lf 15369789605)) (node (lf 3391797) (lf 7674692308155511570480) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7674728343549600366652) (lf 1204357)) (node (lf 125905692598437) (lf 1135014320561684532) (lf 125905692598437) (lf 125905692598437)) (node (lf 811075) (lf 837768498280611892) (lf 811075) (lf 811075)) (node (lf 16175128805) (lf 1112518863621029958) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 138547794247776) (lf 4228259887) (lf 4228259887)) (node (lf 15906513101) (lf 1116998268757999680) (lf 15906513101) (lf 15906513101)) (node (lf 811091) (lf 7305757406889440149516) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 702645109250031640) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 810743600102408238) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1745045) (lf 76974404296716) (lf 1745045) (lf 1745045)) (node (lf 17114816731) (lf 8707754993589701623822) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537361549) (lf 107213658783784) (lf 10537361549) (lf 10537361549)) (node (lf 11658900734477227950108) (lf 6641539521041959993372) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690001951) (lf 936838890433151012) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 846761400931418138) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3178833) (lf 8707755023276515573828) (lf 172037)) (node (lf 11342766243) (lf 963875882702389312) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172895966150788) (lf 1026930677746794568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711753897) (lf 129754385612908) (lf 16711753897) (lf 16711753897))) (node (node (lf 96216999387271) (lf 9664815171) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 138554572365948) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 1135039060915486792) (lf 778319) (lf 778319)) (node (lf 9224480056518695862450) (lf 936825696897597452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 102264245846074) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 1112503466699915278) (lf 14430036119) (lf 14430036119)) (node (lf 16980549821) (lf 7231862348601457147924) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551816850382935736334) (lf 102266124656698) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103915996946589) (lf 810733701276532764) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 1112496871911751728) (lf 70925010329681) (lf 70925010329681)) (node (lf 3293467) (lf 7231916400593078714404) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1062963869859545168) (lf 1105927)) (node (lf 11879653543) (lf 1035937874786959432) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1144050656337707128) (lf 5436416071) (lf 5436416071)) (node (lf 132507057873069) (lf 6936642381429482881036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879456909) (lf 13087637648) (lf 11879456909) (lf 11879456909)) (node (lf 97318390276241) (lf 900805697045331996) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595473) (lf 129754385539180) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549845) (lf 7231817309306648477710) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 131951864864796) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 117657408634966) (lf 12416622761) (lf 12416622761)) (node (lf 136353804779672) (lf 1112503467102568468) (lf 136353804779672) (lf 136353804779672)) (node (lf 70926889590881) (lf 846758102396534804) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10671595665) (lf 136350985707640) (lf 10671595665) (lf 10671595665)) (node (lf 4228341791) (lf 1134992876326617116) (lf 4228341791) (lf 4228341791)) (node (lf 55531981545509) (lf 1112496872717058108) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162411) (lf 882795695508586532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972293469028356) (lf 3309933) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 130304812916909) (lf 1135023667417153620) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679555) (lf 9371846808334429126708) (lf 1679555) (lf 1679555)) (node (lf 201219084435502) (lf 6493992581253686394892) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 7748434236364146507923) (lf 117657408987222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 837761899331797032) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 882803942651101196) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583224) (lf 8191147080333092323342) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8043618172539944263818) (lf 1026927928028200990) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 6641530511643681980440) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980336853) (lf 1112497969947000858) (lf 16980336853) (lf 16980336853)) (node (lf 3547567) (lf 7231862351899992031258) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 131953073414190) (lf 319523) (lf 319523)) (node (lf 70922862567473) (lf 131952939434024) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676933) (lf 1112497972765573188) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 7305793455477668479024) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7674737344151785357360) (lf 286725)) (node (lf 55528088969251) (lf 1144009972192886830) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664571351088) (lf 9371729708147047514152) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 130307497435301) (lf 999906881429028932) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1188989886728962052) (lf 3285391) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 130304812884109) (lf 131955757768790) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 1080969476167958586) (lf 1794255) (lf 1794255)) (node (lf 16175177905) (lf 8191093036038052151308) (lf 16175177905) (lf 16175177905))) (node (node (lf 46731190542357) (lf 125357412974692) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 95669055520814) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304900) (lf 1112497969007476748) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523849851) (lf 7674692289463813898254) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025429) (lf 1144021518340046878) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 9150287705672744402968) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553096569036) (lf 1062947928685772826) (lf 138553096569036) (lf 138553096569036)) (node (lf 3326217) (lf 6936768489915630878746) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3162439) (lf 8191246184813662093372) (lf 1335431)) (node (lf 8412526040113757855906) (lf 102263910301754) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 1135006073687605300) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 1062963868517138483) (lf 16711999689) (lf 16711999689))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 385039) (lf 1117018065000661092) (lf 385039) (lf 385039)) (node (lf 1941709) (lf 1117024661869101120) (lf 1941709) (lf 1941709)) (node (lf 2007267) (lf 7305793435686459179020) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 837753102903230488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 1135002773273673774) (lf 516153) (lf 516153)) (node (lf 14295802005) (lf 806229005224329230) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 8707863079980758712334) (lf 2072701) (lf 2072701))) (node (node (lf 12684861581) (lf 1116985075893731368) (lf 12684861581) (lf 12684861581)) (node (lf 103916399665325) (lf 9297870667660967264284) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418591) (lf 1112511164757819428) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293461) (lf 882790197950447642) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 8707863109667572662340) (lf 4630618117)) (node (lf 15503515811) (lf 1035935129564659776) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 1144031964640034902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664285675688) (lf 6051171644292049518604) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 6420178585566483398790) (lf 83572548526104) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369129474381430824) (lf 1135043458626453624) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14027448463) (lf 139654083887200) (lf 14027448463) (lf 14027448463)) (node (lf 8121131061) (lf 6051198666989325418510) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 107213927710748) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 900825488254632000) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 98415821193230) (lf 14430150809) (lf 14430150809)) (node (lf 115457138711704186634616894) (lf 7231916391796985692180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095707) (lf 109964250415176) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401697964) (lf 1080966175619760156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 1112503468981616688) (lf 6913040483) (lf 6913040483)) (node (lf 3408159) (lf 792723702961012772) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1543626759) (lf 1543626759)) (node (lf 828759099802173604) (lf 1117002671837872200) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399367) (lf 9298023799943902789678) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 8707529812508821061644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 98965710725172) (lf 1204243) (lf 1204243)) (node (lf 132504104607913) (lf 1116978479159509020) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855378520966094717072) (lf 806229005090111500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 991351) (lf 6493992582353198022670) (lf 991351) (lf 991351))) (node (node (lf 50031738740763) (lf 1144021518205829148) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405299277976) (lf 136349106503776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 135799619190804) (lf 6376087579) (lf 6376087579)) (node (lf 3162371) (lf 882786899415564308) (lf 3162371) (lf 3162371))) (node (node (lf 10537345169) (lf 139651064365182) (lf 10537345169) (lf 10537345169)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 936852081955274803) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326251) (lf 8707800041680603316260) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3326269) (lf 8191291214212866113584) (lf 548871)) (node (lf 10773348921001831055364) (lf 900827139937992756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953559217) (lf 9372062974519473537064) (lf 12953559217) (lf 12953559217)) (node (lf 6913024071) (lf 107764153057348) (lf 6913024071) (lf 6913024071))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 125357412614240) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 131953878368314) (lf 1925315) (lf 1925315)) (node (lf 974965) (lf 7231916387398939181068) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 16107724944) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 109962706681928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745107) (lf 1112503466565697548) (lf 1745107) (lf 1745107)) (node (lf 8523833403) (lf 7305793436785970806798) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279055281468424204) (lf 878297596123529256) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 68723570860085) (lf 7084333434206809341976) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135026967093543068) (lf 882795691481915428) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3260685) (lf 8707655920994969059354) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8707800054874742849596) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1116994971498381370) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 900825490133680192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175112361) (lf 114361222824016) (lf 16175112361) (lf 16175112361))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 131956831510630) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 9372062987713613070400) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 882782501369053196) (lf 2023651) (lf 2023651))) (node (node (lf 1677910035) (lf 83572212629528) (lf 1677910035) (lf 1677910035)) (node (lf 1515687) (lf 900818891184865332) (lf 1515687) (lf 1515687)) (node (lf 47834326425623) (lf 846775145766289422) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227619388) (lf 6493947549655459119124) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537312397) (lf 1144006673658003496) (lf 10537312397) (lf 10537312397)) (node (lf 139100906021021) (lf 810742501396086812) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658223678075989245982) (lf 846773490995847216) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473689) (lf 891797397205205018) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8707800060372300988486) (lf 10000375941)) (node (lf 2751782949) (lf 1116999922857476160) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 138550008840288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 7305550241306580729868) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 107212853870620) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524526737) (lf 702645114417414168) (lf 97318524526737) (lf 97318524526737)) (node (lf 999913480378695822) (lf 1135043461646352504) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7852564533) (lf 7305577264003856629774) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 837755301926486044) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 1135012668878323776) (lf 4362543145) (lf 4362543145)) (node (lf 16711852233) (lf 846758097833058324) (lf 16711852233) (lf 16711852233)) (node (lf 140204243140798) (lf 8707655917696434176020) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095695) (lf 13087637600) (lf 12819095695) (lf 12819095695)) (node (lf 9298023808193998979228) (lf 9371810766343270563868) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772475619) (lf 96765613596720) (lf 15772475619) (lf 15772475619)) (node (lf 3227941) (lf 8191201135623248773156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 19998916654) (lf 1144024264971190339) (lf 19998916654) (lf 19998916654)) (node (lf 14027399365) (lf 131953073061934) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167084) (lf 6936669403027247153164) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812127763) (lf 105562781081664) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 963857191340261406) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 738667312688955404) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 7674584203072756809742) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501156891) (lf 878297595452440606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8254890043) (lf 131956831551590) (lf 8254890043) (lf 8254890043)) (node (lf 1794259) (lf 846775146571595802) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 8191291198819703324692) (lf 3293443) (lf 3293443))) (node (node (lf 86871888822416) (lf 864786795295408174) (lf 86871888822416) (lf 86871888822416)) (node (lf 17114325179) (lf 963864888861179934) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382180388) (lf 999902483382517820) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 1062939680603734052) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 999895882890199088) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 131954483036212) (lf 99517145063587) (lf 99517145063587)) (node (lf 565315) (lf 1026916384095633454) (lf 565315) (lf 565315)) (node (lf 15504007335) (lf 1112503470458011718) (lf 15504007335) (lf 15504007335))) (node (node (lf 17985404941) (lf 3506547) (lf 17985404941) (lf 17985404941)) (node (lf 3288719375) (lf 16107724896) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478226382986) (lf 9371846814931498893376) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 958515) (lf 8707655913298387664908) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371454885892) (lf 139647641542782) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 125355869470820) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 1112511163147206668) (lf 14295916693) (lf 14295916693)) (node (lf 16980599003) (lf 882783600880680974) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286299) (lf 878307491728326696) (lf 1286299) (lf 1286299)) (node (lf 68723839311901) (lf 9371846792941266337816) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701915) (lf 891811143516471332) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 7674692296060883664922) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 1062952874743267388) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 900825487919087680) (lf 6912548903) (lf 6912548903)) (node (lf 7822338331541218279556) (lf 1116998272247857216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081609) (lf 122057804218462) (lf 16712081609) (lf 16712081609))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104465417232526) (lf 1144040762276560998) (lf 104465417232526) (lf 104465417232526)) (node (lf 6375989319) (lf 131954817892424) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 891789700623810572) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 1116976279800709144) (lf 10671562903) (lf 10671562903)) (node (lf 1466535) (lf 1135006071808557108) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 936826793187762190) (lf 14430134471) (lf 14430134471)) (node (lf 16980598973) (lf 693635715065659412) (lf 16980598973) (lf 16980598973))) (node (node (lf 17044242358287) (lf 98967590363188) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557073053) (lf 6862972507520915324956) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530088606) (lf 882802288551682096) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195163) (lf 8707863086577828479002) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 1062958372301406278) (lf 13221666949)) (node (lf 3825606697) (lf 1144021520621748288) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 138554572636284) (lf 1646665) (lf 1646665)) (node (lf 200119438647396) (lf 639588121490604044) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 11879456911) (lf 107213659177000) (lf 11879456911) (lf 11879456911)) (node (lf 132504104607919) (lf 810733704497758236) (lf 132504104607919) (lf 132504104607919)) (node (lf 184723389923400) (lf 98415686901772) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114389) (lf 6051225688587089690638) (lf 16712114389) (lf 16712114389))) (node (node (lf 1515673) (lf 107212853477404) (lf 1515673) (lf 1515673)) (node (lf 8120639529) (lf 131954818285640) (lf 8120639529) (lf 8120639529)) (node (lf 136353804878024) (lf 891811142442729492) (lf 136353804878024) (lf 136353804878024)) (node (lf 70927023808609) (lf 7674692292762348781588) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592719) (lf 16107536523) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 9371909845535072895004) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 882808885621522483) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 7674728330355460833316) (lf 3408169) (lf 3408169)))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 97318390243469) (lf 131955623551060) (lf 97318390243469) (lf 97318390243469)) (node (lf 745551) (lf 837768493180338228) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 8191048000041778364428) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 109964250185800) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827363070096) (lf 1144001176435408926) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839151123) (lf 846775145632071692) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 7231916388498450808846) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 963877533244899358) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 139654084034686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846151899) (lf 882790197346467866) (lf 16846151899) (lf 16846151899)) (node (lf 3416479) (lf 1062930884510711828) (lf 3416479) (lf 3416479))) (node (node (lf 105563586494608) (lf 95666840535086) (lf 105563586494608) (lf 105563586494608)) (node (lf 1581121) (lf 783720904437121064) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 103362683437107) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473717) (lf 8191201142220318539824) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8191237177614407335996) (lf 1335429)) (node (lf 99517145063557) (lf 1144013270727770164) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 864790096044884020) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 108863664685126) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719375) (lf 138551552344160) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 1135012667535917120) (lf 14027432077) (lf 14027432077)) (node (lf 679987) (lf 7674692288364302270476) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 878294296514854936) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 900815592649981998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 98415686975500) (lf 16443416773) (lf 16443416773)) (node (lf 17114816699) (lf 891790800135438350) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684861595) (lf 1026927928699289640) (lf 12684861595) (lf 12684861595)) (node (lf 11658900736126696718364) (lf 7084261378811794538524) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 69825498701855) (lf 1112503468176310308) (lf 69825498701855) (lf 69825498701855)) (node (lf 3358995) (lf 7305793443383040573466) (lf 3358995) (lf 3358995)))) (node (node (node (lf 303109) (lf 3211601) (lf 891820486949388356) (lf 303109)) (node (lf 11745435815) (lf 963877535526600768) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1117002670294368328) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 129750962987116) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 113809185431687) (lf 83572212391960) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622121) (lf 138554572824700) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 1144046260170244168) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 8707863078881247084556) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 1143997877564981272) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 1026922979286351930) (lf 2023615) (lf 2023615)) (node (lf 122609976631495) (lf 999897533097164814) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980484285) (lf 7674584206371291693076) (lf 16980484285) (lf 16980484285))) (node (node (lf 10551960982613777399830) (lf 107214867365946) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905971885) (lf 1080962877084827676) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818512) (lf 891811144321777712) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326235) (lf 7305703376888051138596) (lf 3326235) (lf 3326235)))) (node (node (node (lf 122887) (lf 3440993) (lf 1062971566440939614) (lf 122887)) (node (lf 101716705222821) (lf 1035937878545055816) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436416069) (lf 1144052855360962684) (lf 5436416069) (lf 5436416069)) (node (lf 139104127639781) (lf 7231790286609372577804) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14026940557) (lf 95667176431662) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 954848892573876252) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 639588116323221516) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549813) (lf 7305604285601620901902) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859676187) (lf 131954482839580) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 1117010364996714582) (lf 12416622745) (lf 12416622745)) (node (lf 136353670561944) (lf 999897533499818004) (lf 136353670561944) (lf 136353670561944)) (node (lf 70926889590849) (lf 7305793440084505690132) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12953313437) (lf 136352529481848) (lf 12953313437) (lf 12953313437)) (node (lf 8523341883) (lf 1144000075715575836) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 891816085010481203) (lf 64328745918533) (lf 64328745918533)) (node (lf 3195179) (lf 7674737337554715590692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989885655072772) (lf 3342701) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 130304007577741) (lf 1144030862913814612) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794253) (lf 131953475715124) (lf 1794253) (lf 1794253)) (node (lf 201217473626158) (lf 6936714439023520940044) (lf 201217473626158) (lf 201217473626158))) (node (node (lf 1220629) (lf 117660831580246) (lf 1220629) (lf 1220629)) (node (lf 417827) (lf 963862688898400296) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 1112496869495832588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623416) (lf 8707655914397899292686) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8043618171440365453450) (lf 131951999672350) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 6862891440528599253016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698586269) (lf 936847139119169562) (lf 14698586269) (lf 14698586269)) (node (lf 3383707) (lf 7674584209669826576410) (lf 3383707) (lf 3383707))) (node (node (lf 811043) (lf 131954482987054) (lf 811043) (lf 811043)) (node (lf 11806208975238779568176) (lf 1144008874627416104) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 936856480001851443) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 8191246178216592326704) (lf 548869)) (node (lf 55528894308389) (lf 1144021519413788718) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575613) (lf 7379562412976084877352) (lf 12953575613) (lf 12953575613)) (node (lf 134705543946405) (lf 1062957276212330564) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 1117010368419266646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 900822186498523194) (lf 1925327) (lf 1925327)) (node (lf 132507057660081) (lf 8707601870102859120652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 126453502009446) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 98967590404148) (lf 1466515) (lf 1466515)) (node (lf 1531270608053633044) (lf 936825693676134412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389615707) (lf 8191201123528620867598) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025421) (lf 94569275416616) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 9371648634557661675544) (lf 35738222026781) (lf 35738222026781)) (node (lf 119860996178076) (lf 98416626499610) (lf 119860996178076) (lf 119860996178076)) (node (lf 3178765) (lf 7231916395095520575514) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3211591) (lf 8707755018878469062716) (lf 1597575)) (node (lf 8412490009117514285188) (lf 107214866743354) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 864793394579767354) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999657) (lf 1062963873282097232) (lf 16711999657) (lf 16711999657))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154436111) (lf 1135032463510175844) (lf 3154436111) (lf 3154436111)) (node (lf 1679501) (lf 1135039060378615872) (lf 1679501) (lf 1679501)) (node (lf 2007251) (lf 7674728317161321299980) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 864774700667502616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123072213014) (lf 1144009972528431150) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416725) (lf 1112473779885522958) (lf 16443416725) (lf 16443416725)) (node (lf 70926889607277) (lf 999877191192526862) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1286285) (lf 1116999921246863400) (lf 1286285) (lf 1286285)) (node (lf 139100906021045) (lf 9371657643955939688476) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186958) (lf 1062947929356861476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3375385) (lf 7674737332057157451802) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 999906878006476868) (lf 2483200005)) (node (lf 15503581351) (lf 131954281373760) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 125355869110368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 6493893502061884063756) (lf 15906726115) (lf 15906726115))) (node (node (lf 7600770206283894702214) (lf 107212585435160) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 167130062790696) (lf 1144050654123114616) (lf 167130062790696) (lf 167130062790696)) (node (lf 14966972615) (lf 1135043453861691488) (lf 14966972615) (lf 14966972615)) (node (lf 8389566565) (lf 6493920524759159963662) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 783712106397941788) (lf 1677910037) (lf 1677910037)) (node (lf 3825639465) (lf 105562780729408) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 806229005626982420) (lf 16711868617) (lf 16711868617)) (node (lf 140204511772894) (lf 7305703368091958116372) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14966579355) (lf 116561320181844) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401697948) (lf 9297996768450533867548) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6778806307) (lf 999897535378866224) (lf 6778806307) (lf 6778806307)) (node (lf 3440927) (lf 7231970443788607258660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3391845) (lf 2617368583) (lf 2617368583)) (node (lf 3959808035) (lf 1135017066589290568) (lf 3959808035) (lf 3959808035)) (node (lf 14027399367) (lf 900815589428756526) (lf 14027399367) (lf 14027399367)) (node (lf 132507057627309) (lf 666609719254876172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 107214464483380) (lf 1543675923) (lf 1543675923)) (node (lf 132503030800529) (lf 1134992877669023772) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080978823360118928) (lf 1112473779751305228) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1040503) (lf 6936714440123032567822) (lf 1040503) (lf 1040503))) (node (node (lf 50031738707987) (lf 878294296917508126) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 138548129792096) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 806234503587856410) (lf 6107586587) (lf 6107586587)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 12953297049) (lf 878300895061114926) (lf 12953297049) (lf 12953297049)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 936852088599216188) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178801) (lf 936838891037130788) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8707800048277673082928) (lf 286739)) (node (lf 10773348927598900822020) (lf 98965375418420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 900815594529030190) (lf 12953526449) (lf 12953526449)) (node (lf 6912794663) (lf 107760730431556) (lf 6912794663) (lf 6912794663))) (node (node (lf 147336437276676) (lf 3391859) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877763625100) (lf 126453166162016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 1135009369001033786) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 7305703363693911605260) (lf 1007733) (lf 1007733))) (node (node (lf 83418980732527781374738436) (lf 136349106659448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 116559776448596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 999876089398845452) (lf 14295916741) (lf 14295916741)) (node (lf 8255135803) (lf 7674728318260832927758) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361557) (lf 878300894658461736) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 783709904489005080) (lf 68723570860061) (lf 68723570860061)) (node (lf 138552693850268) (lf 882803944261713956) (lf 138552693850268) (lf 138552693850268)) (node (lf 3293453) (lf 792718205402873882) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3162443) (lf 936852085176664124) (lf 1335443)) (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 954868685662224448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711983305) (lf 114357800198224) (lf 16711983305) (lf 16711983305))) (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 1117019164512288870) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376005711) (lf 9372081002112122585152) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7674737324360576057356) (lf 2023635) (lf 2023635))) (node (node (lf 2080579607) (lf 107212585041944) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 954862086713409588) (lf 1515671) (lf 1515671)) (node (lf 52232641372183) (lf 882803942785318926) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 7231817312605183361044) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684861589) (lf 1144021519011135528) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138605) (lf 837764099160358940) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 846775148047990832) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490073) (lf 8191291202118238208026) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 936857582734803014) (lf 11074117765)) (node (lf 3288670247) (lf 1135012668542779456) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 139649520484448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200119438647396) (lf 7674485122781442850828) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 9731956877) (lf 86871083409438) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849709) (lf 810731505474502680) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1144050660901109880) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 7674512145478718750734) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253527) (lf 864776899690758172) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 1144019868133081152) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 846775146168942612) (lf 14295834777) (lf 14295834777)) (node (lf 70927023841401) (lf 792714906867990548) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14966579343) (lf 125355869429860) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 1080973872201269276) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 98418102894640) (lf 15504007331) (lf 15504007331)) (node (lf 3309861) (lf 8707709969688055742500) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (node (lf 19998916642) (lf 1144024269602144328) (lf 19998916642) (lf 19998916642)) (node (lf 1646789) (lf 1116988373153349678) (lf 1646789) (lf 1646789)) (node (lf 8855504637150434525356) (lf 7231817308207136849932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82814444134824463330082835) (lf 105562780491840) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8855234388183685070992) (lf 86871083057182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107603027) (lf 1112479277309526028) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 8191093037137563779086) (lf 2089207) (lf 2089207))) (node (node (lf 10404369013426366930962) (lf 864777999202385950) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341787) (lf 1144040758854008934) (lf 4228341787) (lf 4228341787)) (node (lf 2056411) (lf 1112492472388780058) (lf 2056411) (lf 2056411)) (node (lf 3318163) (lf 8707800032884510294036) (lf 3318163) (lf 3318163))) (node (node (lf 105563720745112) (lf 878307492130979886) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819226783) (lf 94568603975710) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 1112511166368432188) (lf 15906676963) (lf 15906676963)) (node (lf 3326257) (lf 7231970450385677025328) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1062946277673500720) (lf 1106053)) (node (lf 99517413531813) (lf 1116991672963498036) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 1116988376643207214) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 999907980940656710) (lf 15503777959) (lf 15503777959))) (node (node (lf 147336437276676) (lf 3539315) (lf 147336437276676) (lf 147336437276676)) (node (lf 401455) (lf 136348770959456) (lf 401455) (lf 401455)) (node (lf 14027432133) (lf 1080980471687053376) (lf 14027432133) (lf 14027432133)) (node (lf 974947) (lf 792710508821479436) (lf 974947) (lf 974947))) (node (node (lf 83418980840616371656237060) (lf 139647641436227) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915996881045) (lf 16107536528) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745093) (lf 1062947927746248716) (lf 1745093) (lf 1745093)) (node (lf 16980598971) (lf 7674737325460087685134) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 963877533915988008) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 6198817663272125448220) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034719) (lf 936838887815667748) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244303) (lf 8191201130125690634266) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3293515) (lf 7674737355146901635140) (lf 1089541)) (node (lf 3154436131) (lf 900827140743299136) (lf 3154436131) (lf 3154436131)) (node (lf 8412634141899923931268) (lf 1135012670757371968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081577) (lf 135804585246814) (lf 16712081577) (lf 16712081577))) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855780697969049742) (lf 136355549110392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647239) (lf 1144024264971386952) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 8191291194421656813580) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 1144013271063314484) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 936847138313863182) (lf 14967038151) (lf 14967038151)) (node (lf 16980549869) (lf 6493992585651732906004) (lf 16980549869) (lf 16980549869))) (node (node (lf 34636696870927) (lf 107214464712756) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472877) (lf 6862999529118679597084) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144036915530023070) (lf 882803945067020336) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 1062934183045595162) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 8707863116264642429008) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 109960491696200) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 139654084264062) (lf 44535120453701) (lf 44535120453701)) (node (lf 200119438647396) (lf 6051198665889813790732) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 14026940559) (lf 11543904395) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849681) (lf 837755302262030364) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580942) (lf 98418102820912) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114357) (lf 6493947546356924235790) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1144024266179592264) (lf 8120639513) (lf 8120639513)) (node (lf 117661972889752) (lf 936847138716516372) (lf 117661972889752) (lf 117661972889752)) (node (lf 70927023808577) (lf 8191201126827155750932) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140077751713934) (lf 16107536451) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 131951865102364) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 882808893070671932) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457321) (lf 8191237164420267802660) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2751668231) (lf 3244397) (lf 2751668231) (lf 2751668231)) (node (lf 130304007577765) (lf 131955624009812) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459019842) (lf 8412553066105004310580) (lf 181425459019842) (lf 181425459019842)) (node (lf 8523669551) (lf 8707556834106585333772) (lf 8523669551) (lf 8523669551))) (node (node (lf 10403111059) (lf 116557897359444) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 94569275457576) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 846753703746043916) (lf 6107586579) (lf 6107586579)) (node (lf 1693423836756623476) (lf 7305703364793423233038) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6862900449933387776138) (lf 86870747512862) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 1144050654458658936) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 1112496870435356698) (lf 14967070875) (lf 14967070875)) (node (lf 3449251) (lf 6493992588950267789338) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 107214061436974) (lf 1335331) (lf 1335331)) (node (lf 35738356260913) (lf 900814494748966952) (lf 35738356260913) (lf 35738356260913)) (node (lf 125909316706469) (lf 103362683920444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522869) (lf 8707709976285125509168) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 8707746011679214305340) (lf 1597573)) (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 900818893063913524) (lf 1630403) (lf 1630403)) (node (lf 16712081639) (lf 135802974634054) (lf 16712081639) (lf 16712081639))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 139647305891936) (lf 3154436111) (lf 3154436111)) (node (lf 1679557) (lf 1144019866924875840) (lf 1679557) (lf 1679557)) (node (lf 111830139851395718072385586) (lf 8191201122429109239820) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6641530511650192507012) (lf 94568201674776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 95667176079406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 76974404853772) (lf 14295802005) (lf 14295802005)) (node (lf 16846250171) (lf 8191291195521168441358) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312397) (lf 1035935127954047016) (lf 10537312397) (lf 10537312397)) (node (lf 106115557187765) (lf 7895918118056491204636) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451415) (lf 999889283538378788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 7674728324857902694426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3244369) (lf 8191291225207982391364) (lf 565253)) (node (lf 11342766215) (lf 105562445185088) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 1144024268058640456) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664420122792) (lf 135805524770924) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 96217938927759) (lf 85771235647516) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381430824) (lf 139654083993726) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 647183) (lf 9372062992111659581512) (lf 647183) (lf 647183)) (node (lf 8389599349) (lf 999876091680899084) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 1144021517937393688) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 131953878761530) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 1112511163281424398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 8191093040436098662420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777367054) (lf 105564660129856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971869) (lf 9150395794262824747036) (lf 139100905971869) (lf 139100905971869)) (node (lf 193522637217886) (lf 936845484885434416) (lf 193522637217886) (lf 193522637217886)) (node (lf 3391773) (lf 7674638258362913259556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 131954818244680) (lf 11879653541) (lf 11879653541)) (node (lf 114912455614661) (lf 7379508373079091216430) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 7305577262904345001996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559501) (lf 95667175841838) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766673) (lf 85771571429404) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178546321) (lf 806222408020246540) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443547861) (lf 7674539167076483022862) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437539397651) (lf 1116978478823964700) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 1135024763506229334) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1062947928283119636) (lf 1794139) (lf 1794139)) (node (lf 70926889394241) (lf 7674728321559367811092) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10671562897) (lf 138550008963196) (lf 10671562897) (lf 10671562897)) (node (lf 4228243487) (lf 1117024659453181980) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918501) (lf 891816092325429308) (lf 64328745918501) (lf 64328745918501)) (node (lf 3244331) (lf 8707755005684329529380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989886728814596) (lf 3162479) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 103915460010125) (lf 1144030866671910996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925325) (lf 1135006070466150452) (lf 1925325) (lf 1925325)) (node (lf 201219084238894) (lf 7231862344203410636812) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 46730922074131) (lf 9664815200) (lf 46730922074131) (lf 46730922074131)) (node (lf 417811) (lf 92368641196072) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 891789696731340812) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 792711608333107214) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539877081226) (lf 131954482855966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 7379400274593406222360) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980336797) (lf 1112503467505221658) (lf 16980336797) (lf 16980336797)) (node (lf 3178761) (lf 8191093043734633545754) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1116999921649516590) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664705601592) (lf 7084333443002902364200) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 936856486645727300) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 8191237171017337569328) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p39042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c47f498b8fae222c4514987892212043ad8755149e43844ef81810b16261c4c582df12170b84485498b93aa0ba446b498781164334015801921c61c4439f90e9130e247c4dc89d5136a088c081838b0cc2262c79c50e9810e00ac00c82870cd208a2871c087157e2aec4f149dfa1c6277a870c30106b20c7a527d0e1149d277e04389df0b0225644a18abb8cca0a324efc087005600644ef8abb050e0a343318228a1c7438c2c089df05c22aea871c95905c2250a870c7550ec2294c4df8a470e22199439f50d78cc21cfa3f9c30f0fe61dd444e86fa958726fc3b089ca955b1244240858b15360ed45474aa9946a227254dca4f15361d7451f4a4f8eb61d845274a8f93961d6c4ef4a7d8a36049a4d0c6ef13411de6276877910961422483c3f3120d29d63bd88168f5722843d54a6787c20de2483c08b011204fc4834a6394ae052a52fc7a7029522363be888d0d3d296e39f81a90b0d295e51a87a89027204c51ac8af0fe5280638e874a93f71df43fc832690df22dc43749f182960c9c84187a6939f213c83449a187ce1c444d0874a938712442408586935b1ad41a149a987ce248a3a6c6ef0e9926965408a8f087e295a4d0c491091207842d9497d8dc20c82495c71112471bbc3a448d38dde234a479c47109c1234e1f8874c856b248c15a88d311e51ebe3bc87ae91e727ec46e82e31361234e49188d311e62ada483c5af03ad23de18186ef0e3a1aea479c90f05c6276a469c92312fa23cc46982e3130d23ce491897d0042122431a861f089e00b4249802b0c52174c2408019086e1bfc3768491005223cc495854b0aa213f447b8a57120e28d417490d6920f1d7c3ac8a6714d61c44481c74911f70ccc35d48f7811224d447d88f7120e240c21f8427054a3c3249ac491090224d24c5c9cf040e26d2495c92b21d60b8c48f48f380f223cc17189c2863b0c0418e497d85762684119897d0a9a154452f8079126125f64858491090229d44be8a5f00f224d4498497d8dfe1c0437686250aa6151c5498aad12622a14374813113161df442690690b22166c2cc897d157e0fcc3a6498b86a61e9c3e9814b04ae03f4083820314260c861808320926b07942c34923856a438424884890902438c2388923134a298c4878079126a2a5c0f581df03ca292c857875f0dde2b0c38887470b66249e2a2858692471a0c2388489090218a430f86ff09c6249c4d4829713e2262c50089f500f21d7c49149a9810e24e41458297136124e6043802b003208a411383bd0519248e4f681eb1245249e49380210912113c2408019005a10dc27189a914b629f44d68711127243a253ec75913ea19dc54749ad935a2acc5548079127a152c2a88a8914fa10fc2138ffa94b7021c015801921da08a41138a5b051943b6043828b130e26fc03c81eb123d296e1de83b3137d26a652d89f114ae26a4874867714d543a637684910912120438887470e92161c0e885430b6526a60f48a350eb229ac388893983521cfa493c489090243a427181e503d2249c4d4807914ce295c3af8a34924f24b449c875f124d43ae03c88c49353264c4d4875f133143a624884810b15439e3af8ac2a1cb0a2c1d78228a1c712242408089010e00b4010801901c6243c46988dd0c52187c31a84371206241c22788f300f223142a5855111f623dc21f84271e1a0a547fd50e1a1c212242408089010e242c27080e2a1c30224043847121b7038c48542d38eb2291a15ac08905660b4c15a86f1048e0ae41f190db05ae187c48742d381120acc16982d7121e435e31a88f285a7022416982b2856b022415982b521ae0b4e55b86ed12160b4c86dca4721b62a4a86fc7d321bb22dc42650db8ebe1d6455d8abf07e243663888748a1af0b5c314890e856b115432082d7059e235a159c2b306720ad286ac153034607d2869c1ff049143462b88178a19f07140e0817d06060dec355834286370c0418d50cd86061c5c1bf50cb86060de2408c3d308060c9c8418810a19311dc04b907fa0fe20ba666cca5199a1d4c66750c7834614942c350c5834e014405050c3833e021c02680a0a18312ac25d84b11e2e3c7c20f90bf8a6e113285ec087050612a402780a2a17721dc85cc899103d42de19c8410a16b129c02681ad014141960289064a16722843fe444f883e113a858c08700a2128c05150af958e2a5c3ac8a4aa15b09d405150ab81120322854c0430126429e16090a58f1222ac3f4506f810e41ba851c8a90fb51dce3b9882c8ed7024c3c5876b103e10b2850c4150bc210b284fc4150bc2012c216476f8ede1f8a343c68709cd42760258415085a083c84dc8210f9f215c3e750998e6e1aea3eec8ab0fb9425e14e80b2a12b02cc839d0730fb941b6021906d0125424e025825108b24246031807ea11f0a5c135508d8a62213e34f884f211722bc447508991522092843c7cb11561e02842c30d064e1fc4841c8b70ff142063ed907f91521e1a83ec069016541ee3c3907991521e4a83bc8a90f6541d63da907391561e52838c87b10ae1e3a837c49d014541b6106906b8f161f3644c87cc89d7131406444e989d211e4275485f90c2217a834c4ed0a61090637882410685419e1f6871d06f941962518436a0c70f542015061848e186209bc53f026e157282fc26304b60d0a109c213043200d237bc6e50ded) (ReplayFast.packedGroup 6 0x3bfc46281b9202a16dc3fb80871d2e0acc45f48cf81d205aa462c08905662312461c963012522ee45d80ed119d22f6455881c917722ec0458f8f01123bfc0dc90150366021c74b8491091226044c385b70fee23a41b58ff903423d3c02080910f22203c41c88bd1166237245ec0ad128d20460448eff01163e3c0da8dd1010e3a5c6e6829f015a24941b58ff903423d3c0208811012241fc4a348119186204445e4925924a2044510494782ca11da45fc8bf128e2534056816508ee41fc04a4811869e2042462c0ed01123bfc152896a81db253c4c381d9118a0774476834f130206cc0448eff1ba2022c7c780871d2e373401c805d01da22a44afc787012103b63c987b312be02bc23a829f02d603b4408499382d641dc3c3496f92de02424c3c8c91303022c7c780871d2e1244240818103063d3c4bbc51b0b0d25be21589638f22203c411494f81163e3c0438e97003200a44a7818103063d3c0ef851b0241257e05880b500ce01944084959810e3a5c2488481008a010480190c71e9d253e0d9894e92a720a444c8796929f022477f84bf054a02d43ca88ab0f12021c04a8e96916702241594817902e20644594801916e200237ec6e50df924d61d390cc925b00a400c81530241240e2f786ba8fe72aa4187474994c60c3a169c74905a6240c117874905a6254c37686d10c4e00b4249802b0c621fca48ac6ef07ce4362169c2d3076e1d244ea48fb8a6e16ca426c50d0d751d26169873b005a124c015822f0c5a188c2e98637109a0cc41b087491261213611786390c6e213437786f31262156c0f58914909b0084244822f0c72188c227862d0c6e0b4c248802b0032213447d893105ca0edc1158265067e24540f581e30aba156c2db84f90a7d245648a890e91f700b4249802b045e18b431187f38ba61d2638887490fe623ea426c02d092600ac117862d0c46174c31b82d30922120418083b3077e24c438886bb0a1a161a3f9c7110922122487789870e910b4e11782d306020d6c36e831f0922120428d87778346161a169c22f092612442448481005a00ac0148777125a18ec31b84e1109a2a4c16987f313a921363688711109a13f429990ee8fe7021c16c87f3050d24b6117893512a60d8455b892d07ce104416c894e92a72a4c55b8761148d253e49a89d4927b1b6486b49358eee12442408587127a08bc4a78777126a079448788ff0ec223b24a7c36107ce0b94208493d8eee08bc49889c303ce24d631c855c926326d485747778b021dda496ca930eaa2afa481ca9305a70b4c55f47f38112021c12f90da8eef1b6c04590cd045e124c016802b0eee1fcc388873f0a1a213455b866513b5213637786270c62174c48147f3845e1244244802900321fcc857854d0aa2150c08f85b10c6e189c49a893115251fce1178491091200b401087f3109a15342a88543089a16c431b8627126a24c45128a0f12a624b44d2838b02063d4a49ac489004200b42268a31143a258c5448a6b127a2acc1c58103087e3d4a498c931150a284c4ac8a29020616641c58f56909b0d84248848901162a5c5168a1712be2b1c1c58ab705ca10441f289810b6e16740ad8f968fe700a400c8a7c8eef08bc36d87f3010e1ddc3888731109a2a4c172828d139521360438755157e0b9414689e28eef1b6c3f9822f0e7e26a43bb8755157e0b9487147f3936a1c4439f8a4f0eef2a4c33289ca856b1b9436190690df643a4426422f953e1fcc15a86e502aa054c4d089b5126a266451f8355152608bc4b787770d2a1af436186c5129e29c450781df0a8a0c844bb8a8104060f54099889f84ae0c9c84187d28eef25bc1aa86e501161bec44f88ff0eee07940ef881512a625dc1ea83fd07060e1c8668a2492df0af44fa8abb1395253e49a88fe845f02241178233158627d249ac2b513421d8447682b50ec226843f98a9f136a253c2a28934929f264c1aa87110dde1b942488489147623b40f281df129e25bc2d9859b02661d2c1e783ed07e228844f682fb02b608cc529c1bd064e42cc3e349b5936a294a4d0c7f303d62a7c15a90f31342245647f8755122943ce3f981e7124f12442408926953f0ad454d87f309221204423c1e70b151fde1f68a9e8ef71dec3fb430f85f20c3a3bac775108d43be37790ee908f211c28450f1915e211a877c7110e8d43b618083b306b21b7418f50eb85c60a2a874c8b711352b0e1f882b88faf222c3eb4abb81120b3c1594a9f81161fe6181871d07011df619387f90efa226c37d4a5394a61d8454f4aad9142227a4c3c3f30a6616ca485c08905aa0aca3f9c49109021fcc2c381a3056a1bd43f98559090212442c28587130e2ab40f488d7010e242c146873721c243a2556c087136a2ab44e58a9f120e2aec0f94aad810e00ac00c8761149e26fc36e86d90e6e08a4147498787720f0456149398f5e2292191c30106451fce15a851b0a32261c0d48aad0e7a1fcc0f781f5127226d63aa8757147d24e615a86f5010e26d44e58a9f120e2a4c2ad82e3051618ac49c49b5856a1bd40438761137e291c52982e3120e0a2c49c862b0ab51fce1c182b50dca0ecc1db8943136a247c08182f906961b143f94a678606299a4efc7110e7d261e04389871396277c54d858103ea2aee54982e31575277e043802b003243844ef8287051a08a43318a9293bf)) (q (ReplayFast.packedGroup 6 0x1c6c3a54b4ba14a0b1a5a3c47115652a4e01c8a928fb744943ed4ac3a216162a1bec30307d60df2447c98913820af44d947ef813623c23f6cb4f168e1d545a547c986060df2055c4b701551ece30082288f47203c3f74729911e1a7a239c16f001e09ba118c04d032e03cc09341b5804a089a057c8610f9102b62ea8650815744c47d49027015e1c9415d849920521ca40558e9b034e447481284bd15863c0a055c4991bba3784239911f1e0612f4812856b223a16140c081a3032a13fc04a8f531f261e3c3c3878b0082285c0748857115222643f687650f661e8c87a810f022a02b405581b7036a0d241608015040e08c4842511f8956447c25d9024a267009c24a487590ea22ac41e51319f5212c481147a191561e82042c8990f06020e0428001010544be0a281f2a1e711c42744fa99f5243cc25d9050a257035c890c46b15653ea605790f30e563ea288bc055087543ce88b8499015e1c942b5858b034e44840578725222e12642b5858509fe162c8978f1b1d66060404a878711521ecc3c788570fda068c0ca8f691f56010407490f5225643ca897c72b097e3c72895c389072644ac08a912d91321e8a895c4750f161edc04a8e71225303a40b75127955a2172892c8a9103521464508850a24708f415851218956445c0578725223f12642b585850ad6073c06b85b30a822aca1bdc30306f52b0e2538087034e2aec0678ac2a23b15ac2c5511b80b601f288cc38904d9445e05784b1209a4456395904ea22312c425d904aa20b215c3f68809852e0b0a057c2bb096202bc8139023215e3a6c24e80dd10112b1e43986529013021c4044ab38932138a057cab3015e037424e8087057620260d38ac6815f12c4826865310e622a43ed879310123c5c559805d015d43a60a28120815f3c5c25e904b010e4414874826d015e3e9c1b381b3032215dc0bd50f3815a0b0a559c809156622ac3f490f305860a5488851138afe1252888cf1b215e3932887c571218f127c863510d8db61aea885c71706f5442624a910788461aea882c2951e2d298e4558a62a0ff0a541614fa98976414a531c8750ca5293e85188729013022425882bb1012033c5279023093a441c5278809019e12c4811849d21863d4c8138a630366070c7c990f50f7a194c407887c949f2024067808909620aec2558a4f0302441406780892106070c7d38185216a3d9a527c4b11012033c7d481b30386293c24e90c32212194c7d58f6921ea1ecc45487e720fe4152884c809019e12c47d481b30386293c24e90c310ea22ac3f4910920ff033c04483fb05860a4c83f84eaa21321cc45487b31ed63eb487ac475119d293e23a904d149e3e9a7d4c80914c712ac84148099012409c8578e9a901312c440481812212298c0e184bb1d62061c7d44a638962202453180d7030202242558ab3019622ac14987e921ea07c2884c0890956073c55988ab0fd2298c06b80cb03e20a4c87ac3f50585298e82690af1d5d202623a88090366070c87a86531d66298c7d550f590f643d442b8e710f1e0252404c80921e70fec879510783022b1a882c49d158f0284561c0a5009e0a2243cc29304d5202604484ab156622ac3f482c3058e0a4c0668017004a2b1c12582bb10f221ec442885710121e3c04a825115863a02563c653158d440e4428808a203203c3c850ff828a01f287ec187012943ee28b8586949f293c32950f98fd20b0a87bc7db11521f9a87ac475149f293c43950f3a0aa42bc75a50838112420a874c36b04d9439e2b585b6a1c707ac2ae50db8db61cfa86cc41d094601443008436a1af022c859c0f321a142be01c8a4aa107033c063907f802e2aea563c089204e0aec2558eb3156622ac3f482c3058e0a4c12580cd0046005c012803904a2024c7ef878f10ae202c5618181030e43447d54ac3873a0c2455fc28d04452aee2538089019e2ade0d380a095671e2443a86531d662a7e01c8092953728a44204a978de61bbc2d84a9381221e1c3c488a911561ecc3c0816b001201fa544c1a903e92a160c188ce950300e403f4a71862608a2535c1e50ab91ee644287b894c702543c38a4f91521ecc1b5816c949728c40494a478a3e048251fc27305d528ee1838305006928c68388652945b1c943294a2990ae1fb2512c1cf0b6525be022896e9443015424f8525086928760e481cd0685285e0208097142741c43284a0f90ae21ea2dcc4a3014d10e602b84388b6b16e424285b49403121c24785b293eb1bbc1f68a008e971bbc3a549ed87561c5c39f49d5860204641ae831e86f30c0c1bc49c382a607ba4dac1f920d9269603e89a18f2622a43bf448989122a6c8738a9693330cbc19581d6930f20e423b4981917a20f24b5c04512b3024c4a7c4d3129b1e44407884286f30fac1bc494783d2162a492c36307ce1042462c47109c52306049878b00fe22fe44c8782917722ac43a437585f6056c1ba48b585f60dd2408c8b71169122654d8a4a82bb15940dc816a81db124404580870912022474b8f8f1dfe22ec07688c5037240542db87f712b205740c081e503d206a44088ff906d6023e047878f0fc7215c3f1826c82bb256407684890922022c7c780891dfe23140dc90150b6e1fdc0438e97117e056c0ae88c101261e3c3c88857101e1f8c41c826d015a11da45fc49101da12240458f8f0112) (q (ReplayFast.packedGroup 6 0x215e42b88b89017215c405476991321da2414c89910511d9e45487668ecb22a43b24853915221fa41bc8a910a51a7e44b869e906b225434f483391221a7a418c8930d3d11de41a8476905f20cc23b47fd906211da3cec83708ed1d9e4178476864f1ff419340ef8f3a03ba00ac76700291dc63b880148edb1db400a47698ed200523b2c765002943460c880a108fa05e283ec4b920f916e604385b88873107421c50b5811643420bdc08b02f505de045817682fb022c0be417f811605fa229c41f08a5112e20f844a818b022406240cd811203323a3c6ef0e8d0e06181838086ff0c0c1bf4179811605e227ec42109f9029604380a4814f021c053409f810e027a21ac41d086903ee18380fa863f0c0418f50618de2418230cc6f10c31114620f8450889b107c22645d38846174a219c41d086510ee20e843a886f107421b40cb8112032a063c089018d13ae04484ea8147021c05140a1810e028229fc6f30a7d419620e9178944310745104993810e42d240fc41d20c91e0e7f9902d0f063a7425381a722ba2adc80d8037009e10547e585e10ca221cc43b88a9113220bc40f84770862157c442c4ff0b0d1e0e3c190231fe637ac6f391850112035403784c92156031c15581b30386073c50e8f952056103c2b2918903ea05447aa88838072264a42ac883110a21524c9c183132546260c081a31eaa01044c9c0e91326025a8c2d1851e09461e45e8780a30b00e48c1c05d01261e1c3c9c8a90f26460615280b2a2df10548b7842aa2ff15c441c517980ae127c2918607087544fe2b7913ea2cf107c2308a20a1f71e243ca4839893e43ea412c56b0f23131c47d47839fe61e0c782902d22ce3a746f58de7104a1e440c0883901923d526eec0891bb9032606a808921aa054c28d840f03da287403682ab019221ee23c84850b0d20e60c08deb1bce060c8be8f948f23018c8b38e9d0072406c22c91671d3a45e420b80970f1e1e4442b880f10f6208c41c842b09fe11dc329855f0e4a16228bec0d50112070c86881f1004603dc204840f018a45ee1558342910f215c4435179a2ce3a7420b81951f2a025c3c8880f107220b4220852908ee157c2b2902b144b132c51251778be217fc35d5171883a145c21d4825a05a459c74e882522e145d63a1867ea2e340b48b391711d3945ce265856b144945c624f841d08de145c51084331eaa175450b4773802a11043b98770a2cf105c8ae8ab722ce406a3c4c8ab0f1145be082807c8f07105c7f9902d0f06406c8b78e9d156e459e01b804f22cd45be3c1901b008a40b420b8de51bd211648a69165222f22ac88b516d80a6089a8b2c069082e1e043ca882700fa01fc05880b3088204c41ef823322d1453602285e10ed5445e0228788a1bf1e043ca807d01622b860a281b303d91e0e054902d0f063fcc8ae88251d391e263c48092904b127c20e81810a2e163c2c385710ade3e5439f81830db2445c7aa481d8a2e155a3c1c4170f063bcc782881d1c92457455b8f01006e013c22d91651dcd20768ac8f048f07105c034914d08aa11bc5708ff31fde454c74584a7034e453c41e883b107e22ac4548899103a20943c184410a523fbc22a803f00fa10ac0a284ff0ab2161c2c786ff0ade1cfa570d14d08de2b848b6845500d2105c26a883d107620fc45588a9113220743c988250f0641f40588441088608e41ef90df006e2adc01f8e98956f021c06d84a7156d437e3758133036611548b8842d0856178427690df22de036c679807d113e01fa8b7c45522dd437e3758133034e06540d18e6d1cb601f403f81b90292095c86f8530a2e33a6406d81a722df01f40a281eca2db115426a883d22d722ac3c4809495c34534237901b22d63a7404380db094e069c0508ae3009e18ac7e585e115c145ae6f28de908aa01a420b804501221e443c38789101e22a44558823105a1e4c3c0842d0882110c83e80b10bc208e41ef813322d32a0403e889f86a6227a8afc7250baa195a8aec49f010e036c862514da2ba3fcc8a68fef08ae454c74581a70d162f3a8aec069229a457c8ae516788b23f2c8b2c5e122c710b48b0d0bb0ca1457620b916101b63a6474e8457229e00fc41e883b107e22ac454889922b945868b08e9d2036069c22c8adaa2c3105c22d8adb09aa069c0d1883d107620fc74c8e5b115622a444c804922bb2074412878322ba10aa8afd15920360114048878911561e043c8880f105a01a420b845912de4576220807d09fe45528a9c457008a454c26a5159807245623c2c80f0f0945668a9914ea29b45340349158a2b7127c04390c4a2b3127c20e84170a2e10d401b80511d3a116c8a7883b107e22a444c88250f0611048abc07d22ab14a40a28556a2a720f48a8d1250121453e22d84d4a29b127c20e84170a2e10d421980370baa02448a487910e4a203c2c288390abe11da8a5c5bb09ad4526048878f228f215c43d8656a28b1b6439f5143883a127c28b80570869422e0318a808ff70c9c34f908b0ff545061308342845b0a34112c22d003a089289fc56d0d75444625b9110a27b09b489dc76f0f751ffe19388190ffd1ed645587b4a273013c11451378da21cfa89ac41d092e10d2898c781224b22ac3c4511f88421252859c41d00ae10da833c30320cd3ea65208a550eaa29326f0c56b0b0d37760e190b2969f) (ReplayFast.packedGroup 6 0x181421d470fa046018c20b825b1d3a00e40c0813d0c9a37946f484b7240a406c22c80970f1e1e2c880876f117e42e4215842d235e3fcc849870ea35f04f413b8fcb03f246ba902d02304b63a7401c8181027a12849028ff3050e0a5c02b8605012e10dc21d878f0f16115427f876f117e44b4845826b0496003c0fb82290612047408a8f54a40b060474e9023096e018c20b825b007204f413b8fcb03f246bc04b52018fbe03a43b451af8f1e1e1c3b7876504de1d9c0b381951f2922be85581db0199096e74e88af2036096c7f99201235e3c12481c5f9120546be74e91af204601bc2648089083e060401c80972202105409e9205094a068c0ca84951eaa3e543248ddd019a481c4c384bb205616dc904c3f11245481e2b2902b0a6e2802902c06f083e060474e8039012e440420a855f130e12ec815920388d2222a900ce9d115e406c12d8ff3030200e404b91ff8f0e47f683c91e8a35f060401c80970f1642e445f878f0ede440420a813d0c9a37946f48459212610ac216870f8d9612dc14b908f130e09b40fe84ef0e1e179c434883084b7060401c80972202105412d902323fa3c1406a914d039e070c8d7902b1f2a15944c351fd830247ee01c809723e71e1c83c90cf897e433a12dc1810072025c3c590b90f0e41e409e8de71bd6116421685d523d63c14342825b23df11e445cc4870cdd22be74e8039030247cc7e581f923de04f425088af1eaa01542fd88b8915f3a7445791f31f9607e401c818123fa121c8fd8f0500de03548a690ab0366073c0e1829320563e54135856501d21f843dc816aa3fb3a7445791f31f9607e409e84a1083a00e40c085fb0ce647ec78280890992444a8fdc2a523f3025c8fbd08104d522be8f98fcb03f200e40c088af23df3fcc04b878f0ede423a457c13d0302408c8f78f051bce37ac457848704b7035434291f704c6096c50e80c7019601ac1568342a3ef035417a82ef0812077420782ab23eb031c0358342915f22bc09e51f380ae04f48f8c4a10c0a45c28f7c039012e1e1c8f6d07923d70a9483e51e9897e2b0a8f3c7b908ed479620a806308b21dc4411842aa3c7461c21551e1899616da870c4a50d0a097c2fe867505ea089439b90e0a3bf22bc28ec6490c8e143e287851d0d75458e220842b2112206a816c5fd044d233e34285fd0cdd22be25086850bf619ba43cc04f04ea027a40bc5e103f21954527826a8e0b1dc4411413d827a46bc09e84ab102e3a7484188ae827b40b440b8e9d0e0a3c14067813d0f06406c8b181cf2056070c7ca856503662aec4c98037009e3d547e585e101d210540fc8477130e20bc3dc87d1217205ac1078109086104f68b187051e0a073c81581c31f2a159440b8e9d019e06cc46787b90f761dbc23b8013082e408c03784c910f242aa09cc139027a00d28eed0790161233e0c08191033e3e544678f54a3b707148ecc8a902f9475e3928654a3ab02dc839826aa3a718048e8c051094e45c28e7c1f904d5473629b844aa25f0fd489751cb852a471c8e4c7950165471e3ee82950ffa4716009826aa387159407491c183f21dc44c351bfa30e10b28dec295212a46128ddc459085546e63b38872a2c7205c74e87051e0a033c81680871576420c4488037009e132480d8fcb204610542f0845922c546de8d8826aa36b0a948d9c1f90bc209ac5278650a3631f944c34783894601440504705a05a1e0c14e8ac30f2a1e6445d86530ca21b1c38251af897612fc81581cf1e0946b63948870a357063c8d0518d854a09aa303c18f231917de2fb86070d7546a653a869ea34f221c33e51a58cfa221c41551a38c161d0433c51a181e605e245bc039012122be25f8f04902f205c45788b71e0a073c8ce519f893e015445cc525087522de25f8816915f205c45b8f0511723fcc0558817095622bc8cec4bb205522de45b8816a33746540fa51998aca220a8cbc05d016146560a681510685464e02e80b2a32316843b34817953e1e0c816878f141e194c32886c7052e1c164438a2905860b0433f83d7069a1d4c38283ff102e1cb28c7c4c900de03328c6c0f30241462e2b6856f0bee1aea8c4c2950169461614a826ca30316dc8bcc71d07da0dea8b4c1b902ba00240585159853a19fa8a7c469089d4536264806f018d442e3c39079219f01748c050c5882e1d9a860c295217f02cc856c00b04d541a614a907c9bbb06cc0e788830aca40aa561c05d212d22e625580d5018e01bc25b9022916f12ac25c84bd204640ac457c56b11f522ae01c916891530c0c56148a18116433a44cc4bf21811dae022876a826f1bcc09b4897895a456244ac4ad229d224e20a914c9123129c862488b898e42fa43fc08721591846374861088571054215442f882a10ba218c415086110b620a842c8a631bac29848618dd641a237cc6e50df11bee37286fa8e8b1b9c3a24447882e111a222c4170889110e20b8442861b0be4186431185f20c42220c417088120ce0c78ddc90330c0c88547d990321f623d8c8190f61203e4508832864f22841934771901e1dc2406c80f10191f9640787e48fa3203c3e847bd901e1ef23cdc80f0f351ff645587fc802b22ac00a47cb91561f2a425c86110951f0643087c090d3222c4344729915e1ca2433c8af10cd200e45788028f7f22bc3df40ef916e03ba3e1c8b70f85)))) (q (q (ReplayFast.packedGroup 6 0x4abe414883ea55b22ec32852ab90821352954c0390ca241c68388092a54f253404951e1839e4782952c04101254a8e83c87e68fb7012c3ed90a0a54322f4215529f852e09b294ec79b130d4a6e2fd8288a5071b84941529981e20d0a8d3d1a70f394a5e005807ea3cf479c0b7509388b200fc84947c98e2e1f2294ac5d5103d426e84d820ca37f12dc3fe5093a12617848df5293809a128c81552918ffe229a947c57509294a3602585e108614a2e03484b901614a2629d844ca1d300fc215807d09fe43a2943c4150ff94a162b581ad12ed4a0e110831ca05711bc815528188de2882931c51f24c53d560be8f5502f149fe25f9096a4f7129c93d527d86961be293dc19b014149e60fc8014a4ef162c2c386db0e261aea93ac06f2407107c90152738b0e49c627f842a87db1c741f68922a4df0fac0be526d854a425684a8ddca4d709f40515269854a3774839907ca4cf19f44438798a4cb145c931c4610869498602884a30a2e11bc21a525f8bc21942884c731231a44228bdc0c722f642aa92ec35d063d496e1f4837aa4b3109c52152578d16191292ac515231945ee1f7917aa4a70664079817ca4a3132c24a524f8ad616128b5d16b0f01493621a84370be2143a922c56502d511162218445096a14c2921c06b00da0d0a41ac5670ad214244258834a423463424a520190d221228b6c6d70e020c72815c51f0869408e0d980b0a03701cc1a14ff3a1ea02c27e5c53309f9149e25287370a4e16327cac58d02fa3d561f588189e0b017403e425ba422024209ec045012504a614a91ce810304f412d81292482490c78280cf1576005c815808120462246264914d2156113c0e6861705610206815813d04b604a49238fcb0952033c0fc80871122406c20a90c31eaa2aec00d924524823fcc031916d010242d47ca9201211d492e3b7876ca05711a422a8129010e033c448901b082a04f4254825b2046018c040908303da12142a78586810304f412d8129248e3f2c25480cf03f2430c7aa92411fe6094492281b3039e070c8158f9501d215943b680150ed21f3c3c087b704120204081816aa48704f412d8129248e3f2c92192499bd61e52923c4a90506013c0535245827a04a4254825b006e00f405382831f95490e09e825b025249048f48ff2a48312a406d827d014948fe30b84509143228485a51db8ae2476c85a523d8372220a91dc6850bfa09dc31f82250dae0c7a91cc4bd037202d291bc11f0dc60482919c3e3082148b6049921192c610b28c6c6492133191c35d4e9d81d2060c0ae4deb8fba37760fc918c82533a740948ddd2421379e25d919a9bbb022412d813d1bce37ac2528ddd083e1324037844f089a184c29a9099227e1cdc28c858ea133129424a858b0c924262870d13f0d76192424a4ddd827a37747f9803904b6379c6f59023082e018c8b6922d2036484c7e585fd096e43842af919ba43a2a7a6eecdeb1bce04f406a825b1bba13240379233229a42ac7e581b3039a073c0e481c305260aac0fc834320563e54135840f0aca1f843dc8a8523363d526eec13d2046105c031916d245a377480d522f8baa10b2914c4a1245d484674e8f0502524844914813d094a017412d8de71bd61a1490d8a9f0f0e41e491b85870b16143428c87310d76191c309866f0c8218f416d82d90aa207d291bc56b0ae240ac7ca920b897a482a91ac2010c26174a919c5fd094a1a1413b825f119e19d43228225091e1924323873706be1aec18f850d0a6a03d427e5231805e089a917c6052165484674e8f052422408a8b6c4a508b245b480d522d827a12948b6c5fb0a2e10ca4a9d16d063d18964a9907c825311a431241238252006c091522b953e44c454052299fe6489e90791e8a44b01bc26480d5229a42ac1558a1d081e05540fa5219894a180c2fa9218a42b070c06646259d3a4854782846f0c4a406a911c4a50cd6488639b911f8e6244fc88f86baa43f014c113802f024118968118063082e115401c8ddd1fe618949098fca8c4b37ac6f3813d04b6486c2529023096e1154870848f0abe15ac2b685711f2a487c7aa80530a36054c2c781210e6e00bc078913f0ba614fc3128558a43f12dc20b8183219148763b38786a1c312942c585870e6e1cc427f850d08561aec40d8647040242242e9860b088537766f58de7027a096c01c80d5019245f47aa8f9501d2060c8708fcb1bba025c0f687870f1605143b288bf21720204102842ca43712942fc85ef243344fc2c585870e62213290bc3e91031438613b90e0a42b408c9088e9ca427424c8988a9ea42347ac907c795241b449454f520b837202c28fdd1f3153d47c602b91f0a33b1dbc3d250bf8f1e1e1c3b79079217d44363b2895ea10b17ec8e8425b834e096a6f4c35b0dc60c7a6f2c0db04fa42c2387c41f0942118c2fd8495089e1134219866b0c2613e438a910c84b7096c74e870f23f6482c80d81810072025c3c590b9225a1e3c3b79101082a132403788af0526022420f813d1bca37a4136826b001e07e40fd84a5034606547aa8f9506de467424a865f0b0a13fc218810f022a051c0a486cd210946762af856b233a261a905c13d09423a7401c920b099201bc4578293030204f413b8fcb23f307e48fc51fb9d3a06048fd8f04a4170a1c02b8605240f118c21b52058ab218942ab51af80ae) (q (ReplayFast.packedGroup 6 0x2929a6c1af02454d2e36186f8a6930fcc3a64c1d894e06c405345f78bee2ec2609cb3116920e1459f4bb180ae10ea5d6cc13183a2eb41c28bb0983b304c1c3838b18394d1e02e8dd900fd29f6180830714f94cd60748041266a05ba613c06f229d30466888d091822337c25780b098272ebc60d8391184d30466728d110372337a5f4cbe91822166c6094c2b83520f22612d347186e30941c28c2aa68f4d1c613838d18394d1e1c4839318354d1609b853f0a9204fc0f7533382364cca9a1c1a30a4a0154093534188ba00fc03e533f896602ca4d2c4b300ba2694059533d80ba018c699533b807e00f46c75169a0ee41e425e9168a67320f426a531da4724c743ca800322a1096e022825aa66f04ec01a53358f721e3404b53338dc60c82998c069097202da997c59919794cb625984d4a6570124215532989aa012497d527d8d8a49f2993c045118610aa992c4ad09a94c8e02e807e8ed710543b553218916124419b807514754aae16180ab14524aaa98fc2c3254641f298ed23920ea057294cc053024604841809298889314fc224855ca63712c43b345ab836614a42d55319836616ca98bc78b217210ac2c7c4ff0b13162423e858ea62b0fbc1585313893a034c05053118e2e0df2987c4c509c516a63a185a8a61b06c413c80a4a61719fc04b9101111128c6518809685e310341785309832a42d2983c06908814c162bb81c70b654c0e0e881f2a6030dac4c387e504d94bfe4a684d6a5fb018c22052fb930210aa97cc04501214bde1d588188ceb18a4113466d8cda11fc33a4243806a28ec12183428e2b1c4c38a8494a5eb005c012822aa5e7115c26952f1883a127c24a52ef894e069c2c352ed8932139a975c6c50df54ba603784c921554b9e1f8892a87af1d4c1eb83fea5cb0f541ff52e3877e2752970c6dd13a94b7e083814a86fb05cc1be52dd8966135495e80b2a53b1c443a5526f8982119c21984350c36005c227523b8d06126c27051a18372159494e80b0a2fb010c0494a53a55e2252064c0810192294a8b7c275014d43ee27e9098a143261c88080928fab1c942c240c9819212c401f84550faa3fc406d887f1f9210540d39241204e42842f088211036283c3b386551f27157c9644f538b0e163c2af8de38e4a2b1e3b38ac690ff013c43f4d51890e353650085b107e6248a3eac4550faa069c6a6803f082a10ac27f85870abe15ac7fa8ff90b76134c8df883c8fab11546a692b90fa9353685c883f11291f56031803f082a10b42158895107a20ec41f9089117e110c220807d00fe1ba42e282350faa35346a847d586a604c421584ed085a1b2c20a90a10ffa095c3e987d521ba43c443085090ac603fc39482fd002935469658f589a9b1b2c03e807f06a603fc00a8cf783f21a560fe81fb01dd13d693791a081df095c67b85e6819312c40648ff11d16115403180ef1e8645bc44a40c98962115427a8e9b0d2a03247a94cf981aa073c0f940c99bbe378c01f81a30a3603242c38f030ae215ac02e8f93204a06e487d80b08d2b377c6f1803f09aa20f48b7912500ba02447818181030645f47c944f588aa1a5427a469d8346032234ac51b00c610540778cf919ea068c06485871c92157c2b8856b1cda3a7c0dc80b1237e1e52077c0fd007e1e24031803f082a1e04413807d00fe110c220813106a6052c37487a901de43c417e869505fe1a7428491e499e7024c892883d11291eb60ca917c89eb00fc20a845519e6354472d8d4d0f1203ba1b7c48f0cdd03be0318781104e01f403f8443088204c41a9814b046a1e9c3d687d704ae07e4049878706de1d9427a80ee99e7018c01f841519e6225441e883b107e45bc45e9089117e3a84216842b088601f403f86850baa182c07f824b0c7e005438081f9247639f296dc1950ae2161a67bc8670fa933ce031803f082a225441e883b107e45bc45e87fd211222fc6798cf7214210b4215855f088601f403f85d70bba13fc2808149046a161c12b81950fa639b42b4888ca5b3123c2c3516f807e20f441f9125117a22fc8b78090a5ab065c8d052cb834e4902960c57102f9294e9658a53010211bc9608fee829f05540a78342a5931c942c552c1912a20f445d91dd0abe069c920858b145a407a8eec417237d37668ee877e9bab1f7489287fd012a024c0b0800504dd294e96592c114a611bc74c418f831e071c8d04a53810212c422a803908de3fbc96a92a71f2200e496481531baa376426992d714a63c0296bc0d5038607b296acdd51bb200e407e809306df00e4031878f0f0e1e2c3b79089117e1104221908b06de01f2969c6ed0c7d426633a866f0e264262968c601233d0dbe098823506a6052c3d387ad13f61f5c1b78257259f07e413752cd8bf6467a886c1f922194b0696092cb88de4062963c4cb039e031a960d2c1010212c422a846f1fde3d4474c8dd91baa4b1c96580d51e024a9c2698a5394a6024a965d2c91f2237546ec806301261e2c89288bf107a01f4269814514a607b40e18f00a59306547c852c78306225a962c1cf03e14b0e02b86010875294e03187870f1641e484488bf232602c4220807d00fe0a7c15081330b360d4c52952c1807200ec72d52bfa3ba20ea95ec79b10854aee3b3883aa573036c86152b7a5621f463e8887ca56b1e1442152b381ca0052958c1f90419) (ReplayFast.packedGroup 6 0x7040bc46038c0617d435d436f88fa0dba9b7c34b06214da611a93678b8a18429b1c4b109ad4c7625c931ca6bf1e2c45f87872112018c8aac4b700fa455422050b3892e42ca9acc36b08ee1e743dc876f08e54d5e254828501494d5643a8650a6a300fc22e842aa6970114215534588de145c5a8531da11241e4034930701624c662949318a5bf126427052af81aa0ab4155814f143a07ca948c4a5091e19642c6523f8982119427151ff80c6110a8b4c181110941fe0c08090a03713fc9934f75829e07ca71ec5fd0cd938e624b845f08692f0e07084e8977f119491d4bbb839e45325dcc41f08c2222a5d8c06f0d27107c445450b88c642ca283c50b0d26141a5d5c34925bd2e760998860973701cc91f407180e2406a5cbc4a308692e168b4878697071d0c33c4b8186da1fea5bfc56b098e16c25bed1ff01252dee22e805d09661e1c3c59079117e02cc058807f268204bc1ef823306a627c25bcc153024504de09b85549667018c22c807c85b70b6c1464b2f84ae262e4c586fa929f253c0484b2d803642d23bec24f0ef92b3e03784c908992b361148288950328a483f46a78df60da6433889c845b1184219416f88ba12c4269406188ba134a02fc061028a017c39d8737206a1b7436d86d902de1a9c82d822d094e127c760904900722a040498f290f0e1e2c83b88bf06d24d02116cacd1d8200e454080931e521e1c3c59077117e0da403e934108aa08b21b4c00900c641548a681c31f6e061c1b44acd9326069c9778f75014215c40278fb71fda06141858ad48d4f1cdc368873b0db21b6c36e805f00c205bc353847126a1246e26184e282df246c0b7422d886641220b7cec1007240d40a281e503d6077c5668f2901ae035482d901701261e1c3c59079117e4d8c0b78587093e412422e808304a208b47f64773896213520b7cec1206a416c0b78367051a2eb20b7c5711f6e157c01c80930f1622fc3c39077266a05bc7ba8009233e1dca566ca8120b612640708587202e15ac2b8905d1f6e061c0dc8b9d172e0af498e4a8180ba00e4049878b117e4d0403e904908aa2d4248dc145206a033c06e92ef1e52416c2b5857100ba12cc82e8fb70372465c3ca8797224a22fc9ab8773a6824122085d2af09a9018639d8737206a1b6c36880610302068c0d381951eea3b047db810b0aba1dcc23790488ee7115402080970f1e202c3929327020e0dac1cd410b80c2060439b81a31eea069c7608041012e1e2c45f86db0da2157422a935900f9018639d8737206a1b7436d81231eea4d7c39b86db0dba048c7ba805f0db21b4435e806116f22dec5c08b83170a246c1aa82070216040437c8fed1146419443490490bce109c2e38b7f08d211c42ac905520b614a403184ad0ee5018639b86db0dba048c7ba805f0e7640d435180610616041c7f68bab20ca01e482493271d824bbc2b88a8080c3018436e86db0da21a8c3538bb9177e0d5c9a588a510be2eec2ac855d0b7e11a42c893450a7e078c19d8b9b0e9616745e04a81a06a3edc1bf836b1786041c5be437d80a60494042c02f0451018639d8737206a1b7436d80851d82129c4c980611ee90da602e80631e5241548a681b3039e05ac2b2905c810b1b6c39b86dd0e7640d49b483691eea010404b878721121b442ae8469010a018c82a43698db61b745d840858aba1564234845508e214a482a905b095a110202fc73b0e6e1b7436d86d90da2021402f936713263dd4253903500c3069c0508acd009e3fb41858b2f020a2b3a02fc6d10e761b6436d87370dba02149b390350d463b045969049082a00e481a9369049638e471e80910f1622fc9aa855d08aa2a044b7908b00ba017c0308bb120aa3ca47ba914d159a0524083837d032a2ccc5948fb726960da49484b2d84962cb29b5c52915bb12e49834acd959a2b540838adca6d306040c481231ee94d9e1259035165a412401f93690f0244943da93671eea4d4c76081a7206a129c0678f2926d6161a9b6c4b309a54dae2b5857120ba3edc0c280e902b94da6125855d007e11549ac807ea6cf048c0c081ad01223b029acc06308d241525d8c1a302452cb624f8bb1233e10ec9ab84331fda3dd401b80510f1e1e2c22a830b1d821f3c45f8a8100160822042c24b0e761cdc81a86db0db2051459693592092127c9ab84330f1611540425359828a40d49aa877f20f24d649b1d3631d8206240c38f751f6e077c9b2c57123554d8e97780cf01ba15ac2b88f2920b641747db84b326c306e48cb5359828a4d543bf8781224a00fc0488ec125de033c2b585711e5241748b48fb6a6ab00fc125808300f6115422e845900b6416c82a84990982113c31184e0965b1cdc0a2824b0e7640d436e86db0db21b443538b2d08aa020c3c091250f424d5c824803f26c23dd49ac84a726a94d8639b86d90db61cec81a824b028a1a9c36886dd165a11540418781224a4d5c824803f1326024c7605359828a40d49ac935f830a06247db8ec126bb15c49775359a06a0244760935906163fb4027935b834e02829accad5021a066c0748fb6a6af127c8cf843b1eea00dc02893559d824d4e0c48096965b2cb48248b51893e10ca596cb2d26a2416a596c03f028a092c22e8b2d16a2020c3c0912502a63dd40848adb0122069c76053518932155427184c3098204da9a7c4a7034e))) (q (ReplayFast.packedGroup 6 0x13043448683009e40a47fc903521263f42032c0651d464fce06e915a80cb11b45108f5b008237d46fb93f30d121a0c7fc9035053a024c25f878f0f0e283c514888720f2194c9d482c322b249fc05a83d707aa01929f9ca211eb6010424c84e909c203842428ff900ba49fc3ca9125012e060441c53f1893a246a9f7c3ab242d2aa69ea8aa924f94fb625480a6a3cf0dac8f353eb81e605da29cc5390b654fa63a689f507ce0f229f3c6cd061d2e762cd8b9ca4bb1b8c08d925ca7cb1b0437cc3550df14f8e40a8aad0df94f861a886fca7bf146c18f48fb91f640a29eec78f01254f6e2a8811ea7b304c40a553d78d920c3a9eac6c506194f4e1ac93d18dba0c729e7c70911694f361f483809027204c1ff51d99e1606e481942db810e00ac00c822b05b608a28b5d0a304d901960328814a0d712fc8ec4a47a0d6083a3a2c0190052291a386c70d0e89019e01c805d22d601fa032c06500ce0c9a881c35f063d1e361de858c8737061c1b580970736440c3c653c990ea194a9e2c2a5102d4eae45f807aa5c31cf4338449182321244240835d03520c7c97086e30b0920be85c882ea1a3240447f8034a14b070c0c890d10142008c23c80c690ab0b0c85280968d03146c2ab45a78d0221542d348598f36216283ac1b902ba41d499853a985820d3416153a183624eaa9c9c1f9211d4de612c861721a5027e04f939294e31cec35d409f8932027c800904914e23c4c02e829d097e4ea41fd901f03520acc8ec87410e861d5c3ac904518de15ac26185b10a86161a87fc56b098616da538ca71203e126404f900127423aac01c809327521e3c3c583f50ede22fc84781a901ae002c9e181f508aa43fa538ca71098a41249e2809f20020fec16182931c13035c8554a718932381c7048017004a01b49e4901f27520fd40d480d7278607c49bc862b0c7229c450e53cb84a20b1a9d4d3c527514f2682493c5013e40041fd93a8a78f01bc01a53c58fd244949d08a9f1d55446e26280d7278607b40638455028a446a9e1c0d7261d4f0683c9096a77f066c05353bd84a24a8e8f4829d25454eee1c3838502294ed626188c4a6c312f49b053a1a7423c4c04f900123d24ed480f809f20024e84789879914520a5416183fb20914ed69d08f1300ba027c80084a703624eac7ec937904a24ed49dcc295276f425c951d2a305814ed625384ab096641049d9c0dd09c54eae02793aaa763127406e80a0a75f127406e90c2a75b013c13f80a2a75709fc05353a9813e202480053a1a7424e9e0278abaa743027c9bc93a1094e4c3c34553a181a64e4e04f868aa6f7018c22d937aa6f33f6422a93a108e241049bc8eab274e3c4c9c993a520894dee9bd8894a74b132c9d253a7813e400401e825126f94de604f9001208200f412890a926f2024c9be82932076449478984c900de20f406684d5095e073c82253a5839e420a9d0c63927423f629d1c35d06354e8622a803d013e400412893a109be410426c883d107e449445f807f00ba3c4c04980cf1d554e8604f900104a22bfa9cfc293273b094486bc1f905821fa4596c7dd04d5222e0fc867d111209aa04fc09f0d124104445845b2075222e3449041083e027c22a90d700de222c82284af0992113c3058b2d20921d0c26b939b9082221c33c50d78d1241047898b2d21ad47b626391cca3b34e1c0594b7f8a6e2dfa86bc4b30f271e4c26b4b2d813e1a24820904908b640ec20f84551c0e38242dd90450ad6222c263853700e6112c2d9861f03a2053c2ad479380ba1e4c41d4ae1a3da20ea04fd0d71d56069c86b8eab01b6027c5708ad305c22b6431a904915ca1d8456f409fa1ae3aac596809f23b24e6613c939781b64d3a8eccf630302407c0c28fa3094e2adc2b881c50036476204fd0d71d560604026809f05c6264a596cb2d232a3d8a04fc0db013d46560268ab6965b06048ca901f030a3e8c5968ab6a32b060420680db03e1435e3449041232a3c4c25984d5107a20ec41f912520f222fc01c88b700ba0604058807d0366051486b901f081a07ba86bc181030e06247d190d71ec54b5e2468034a32b035434490411c0e382401c939709b220f441f9125117e22dc96b814500fa018c81d92e9229a0ab415581c3232a3e8c0c18f62a5af06040fa92d7081a3e8c0c3901ea72f1a249cb9040a72b4aec26853918dae2752570c68920822b8475580db16a64e4478984b3269e2adc0d382e1006e07d40f8805d028a06cc6eccdd900f94e4606d8e071c124e449ca9045039e132c96380cb00da0ab40a7539181b61a249cc904095c31a24820939116a62b847899397a72e4e669cc939320894e660e78cf909960b54065539780724e443449041028a4e5482292c71776016c81d807d256a4c929cac68920824e4e2dd904895c312cc26a883d107620fc8929079117e12cc02e8039116e02c403e818115c14e46344904105d2035478984b300ba00e426a883d107620fc8929079117e22dc058807d03024e3e0d9814503dd4e361f384cb0e994e2e149867ea7131d0c5ab41b5802e06d29c3c799270b221c33f5383896e47fa8d2c4b7234a47fa444c7e511114e060e6905ea6ff0c2c59a537d8966017426a937ba56a01fa9bcc45b112a4ad48455377853a429c04a4a89881a2a229bac7bb26e71dbc1375371834a09e404f41c181ee) (q (ReplayFast.packedGroup 6 0x1352870c4a521c1523e252866b091e1612a46c4b725f9522e25794898aca1d9aa43c6851c79519e12e9466a90b0c0418183caa9070c1c181817ca903115c26a547f903205f2a3ec457264942860228415214151ee2b8858aa8f306540e190b528ef008c0634269a49609a2a3ac48f0b1551ce23e848f0ce551c63429450a8df1b7449a9365063d51b63f28842a8d7132c0e780caa8d3007c0198222a8cf0c4c112546588f2121c339546387c220628faca1d23e95186379813f06854b4e37892d2a8bf230c218545d894a1cf40d4911ca8b7214c41d5175897645d2a2cc74316e92cde58d8677166d515e18b8224a137012c84d510d808644329f4c4bd23414936237924ca3cb00fc8f253d5a1de4fa25c1c4bb170548f62b2923ca66b060c99a4899896e2262983c4b9260d2aa61a58aa8a64301249a9526f866a4c8224bc49724dd233e13b88cea6e30d2c9ea50a5819e4292386c0db26e10f761ee870ca6df1b149b7530d894e4c32815c05520554bae1a592ea9f9715cc7e55285894e4a12931c05524c551568b0842ca8a7132c0ea83f101994e8625393a0a7a70ecc9e94b9780a22e5a999c35d26654b8e36e92e2a8a31cf4336544f84f64b824c0c98109a94b8625292e0a89b1d943bf807e92a7254c1124981930210b2a25c04501261e3c3b7944985f60bf4137468781c21a1aa03c193094a501aa23c571032a162aa22c7250b19502e2b88884a80f15c439e858aa80b0f8c15b4ff98e7a3fe29fdd3730f1d4f760e2930f881207c28b4d34b22d24be24b7c41512dd4766259841505fe0bf402e845d007e13543b88842a33b128c43f45b980a216e2860c04d035a424e25380a6a06b4674086503380861dbc9ee502f80c64d02814c4ad08b647fa810c499261d3fe62b8819d0b193fce0e38577032605e27e8c499247d3e6e26192de9eb74a9c26b4f0ba54e4cb2751c83b0ee52b4622b909e91f720ec83c883d0fba4302084c179090a031a033c7cd0fbd01960338ea31f3640d425481a721263c2c0678065205e131447d406580ce3a8c7cd9035034e491c7e890931e16033c9658ff904a212a4a058f5b00ca408422e810915b62b4431c8ae29f37019c751806520423e6c040845d1fe63c2ca0393a5009e40cc7e884af2812427a7f9c06520423e6c040845d00ce3a8c0d394049f37019c75180dd093a2314032902100ce3a8c20a84ab098a130c785903300ba424c0c891a11f35019e0329021007e019c22e902f1fe6035c0708f0b16fa3fe27f9c0652042019c22e902f08aa116481484c115652de625d91a68d0f126c34348fb8d06139a033cb7900ce51148178065204206040d1819525f23d6c7cd878720f241dc8ec8f0b00ba3fcc9fd81b3098615ac98e88faa3b3126c88dc47127852de6a22902f00ce126c0329021007e1054a238f5b16f23e6c0c192f912de1e1c3c584ff20ee22fc2c3855f0ad62a140d9911b23b12de6a22902f00ce126c03290210ae2161c27f8b792695511ea22902f00ce126c0329021007e146c43d85870ad615c48198f9b0d064bb406b8f0b2327024c83dd07b26c12de6411910100ca04f48104067a88a40bc0329021007e40d44498fd100ce3d6c5bc81810932406c02985890b0e15bc39f86d90dba048c0938145005e08a412580931bef44c40414df580ba437a5bcc0671eb651148178065204210544b784ff0932068c2c485870ade1cfc36e8b7880cf0194810903511265114817803f1bea37dc24c944725f21e1c3c59079117e11c49e18f0b00ba12fc8c980b123d2019c03e83df046604bc45554478302060c7cd85712036161aa22c0652042510e01f9441a54e1dcaa1fc32710ba16faa1ec03f254d50ee262943988e24b7a456c70b0ac21cb644688ad0e594b5624a91078842441a7cac4a7035a03cc2b88f9525a950b6141867280cb50b40288065010250e422d9265205150e6a168051280f2aec0d394071e154d569aa8894a86b09449bd406588da50b425194351ff2037c344806509c950de235881ea86b50b423690b3103e3f442ea803d04a20a5c95882c10f9a1faaa19c4c125bd50c602b9264a85f0a5c854542da82e40d4751942b8072024ca14c78f141e47360569344a347131c29b91cd234616d2a13d125284b20f43b9542380de2ee2a10c01724c9507e22d84ad012650763c3878b211222fc97e807d0a52051440ec46f103942ce23686012165019626280651e15506e23180c8831f15dc0c754198ae2065441c54178bf64d12a0ac4a108aa17ec21b540ba816430aa09c0d51775504625084610bf610caa07c0dd269d50362fd8b50a35f12848d75265893e4992a05c0cf033e424c7855409a172421e41f84d48213094401f81f9281210ac08281090106421c10454099042208c3e787850412040c041509ba13610b2849d0930102501c22a845d204201443c185b9103e436406d929aa80f5014817909381ba1e0c8499020a80b12cca028b2d1ff104a6128805d007a04a2596c2950966135496e883d00162cb2a02c0db248221e43c190351fa240842f0909f082a208440d8a0f0ece19542af87252807129c2c5530788b24c1aa00c0510a2e2e5a9ffc5370aad4ff62358a20a7f702a481991d927f312f405853f7809a029a9fac25100ba04a603f87810fba04a2849c47101ba069c55984e92762) (ReplayFast.packedGroup 6 0x65401780f703de0d0c8a0840b06b22afa085c18526b1020e22e810b019e020c1eb8abb002e013c08492c7007e405c257803f082a54aa80bd4cd1f81368e12594d287af10541eb84af09aa20f445e935109fe1ff46cfc55f25dd0f5e04194cf007e033c20a8abb002e013c9638d9f1b460f5a041c08309624e948098415157604247c6948b107613442dd901695b7153c0fa4109802e006c06781c303220422041c0cf1576013c0268017258e020c25784d5107a22f49a884ff107e22fc9a781a710f60a242c480c721560edc0e6868b03ea0ac45aa81450a92091c2299500810700fc7f48f7304a21dcc9bd883d107e414445e88bf26a2020c0828469034e2b6aa95c4a7034e51547a985e109fe3ddc9a8948b1035549618a8122aa1701bca7ad4f525d1542637986ef0b69163e392858ea36f07e48db538b833e07d2085c45d0215215e3fe88808deb54a4738410b8dea042c25684af1d1e49d4749410b90ae3a3c037810b1d26105426a883d108220ec45e88872912453c9a88e6b0c1613fc33e82932a5d34160ca887b28f1215e0858e9310ae39ec01f841509aa4dec41e883b107e092c45e9089291222fc9a8842d25fa39ac81784ff0baa14a40e181950ae24c24a4c81450ab2162491886ff13d9042e8b985290a6e042c7474857a99e3a523b1c1a302411bd6a9586f5096201bc01f84d5107a22f421685d726a21b2c420888714521f7445d883b082a1d8c68195088ec7135401f883d117a10b42eb93510d9620ec8448841110e28a43ee88bb2a151bd6a6786f50ec612b4a9292751d011d8ea678ced007e105426a883d108220ec45d87dd117a28a44439351085a1b2c2eb95088deb12c401f84d5107a210445e888726a210b427f85d527161d8c149867d0c16453c37a81c3032a15c4a4181c129324c242c483e927de48c4125914126f6341237ac41509aa20eca4486f51ce11d8e9c5859109aa20f445e935109fe20ec20a952f2912339467386f51ce2132423492e9231e113422781df039a0724a9646f5882a135441d9489107a22f49a884ff107e22fc844884110ae221c01f937b25fa40bc29481450ab21bd473c85bb22ea1d0c15e8762aa5f070c0ca887b01994e2e01f84d5107a22f421685d726a21b2c41d8841110e28a43ee88bb082a4e2c6899508a29f13248a7552d8a6a185c224870106854e2e26581cf0ad64e2c066552baa5a3af4a9780232a5254ac73b552faa5a3af425784d51082221ca97829322ea3b02a97c83d117a4d4427f883b095e1054a9880cd10f60654a9755319076070ca97d4891ced54b68b985290a6e3acc256810b82164bf295dd2bb09a954ae2578565250e4ce2a94c1c32611549e2b28ac6aa4b12bca678e84aa47497418f86dd0b115486376855aaa3f34546888a1caa3b16249e88122aa370f8c158551989765222a8bd147085954563ee929eaa271c942c45297896e1d9a84dc03f213e1784128882321361e1494b550787ce1d32a6dc46929b51e363c6839c8a231444a83534d8a364d32a88c7010c7d5116253819b0ae25114329550f8e3e0dfa1ebc773107a22f421685d726a22104443883b11761f7451484b10bba0f5aa86c1852251542e20a86eba5fa1baca84d44907ad541e07a8fcaaa0b1a2c31f410182020822a7bca2d29ed540e1858208aa0340bc04182511fbd53fe10085d2a17742ec32954fda962182c227437d89fe0df29c5d38b0b6d53ee037853708a54e2e3a0938aa9f3001484753a9a75208a2a7bc4a7035a16329d4c02f024d46a607f876487af0a5c94f87670ca60b0c9d4867f0e120e2427791a907ad309e2648c26a9eb132498a8247229d53ce2d087fca9e322f49a847db8fb6473aa77d477104153b62ea8642a9d70eec1145147a28e2082a74c65128aa21cc00290a304d5539e2b291e6a9cb44f40b454e383ee09aaa70c301060a08a2a6fc54f0b09537610b835b07760c6aa6dc68b16a9536641e94d78fba4e4aa69c60b29a5535614991cea9a71a2c32054d18c1652c2a67c04b299b1784a2a54cb87d20ac29a6c3172699526e264949aa56f4adc32854778bc2283c32841d38996074ca3b817e9f2b1cac329480d852e19fa3c6c80d10f908c622c904c832f08c40cb84a70ae243043c68f94a9930c2408a54c78a364e847ca54c588b240129dfc4a7277d530e22c8eae848717541468242a983341c685872d8ae20a5c20a8383033a05ec1b3929f0ede428c3ee879d10e622042b085630ca2194c8ba85dd0e5952fe98d883aa28309648a04243a462089c0bf803307d2090aa5ed489107546ce14b91b2a9770b1c45d87e8a9731d0c65454b786260202a5ac57102f552ce93b8494a62b453498a92e8a9630a5c33e54af83020f1aa56c8530fcd52ae4298872a953529c2c3873b227d529e2c585890a3244fa929c57124a548c600d9230a94b0c04182822aa9470c5c0d0840d0799528623e848f0ce1527e036917aa93b0354037914d039245eaa4dc6f10de601bc2295499838605ea035c2770d0a17f412f92d3044a0c040355497894a19b49488672a92b070c2b88195216a05ec01193811151258e04b896308554fee022818706d64fec04b538181aa0ab40e680c480d703548f7806b05560ab48fa82ef881e098c17a406b81aa42ac06582ef00d64e02a28c27b28a1524e0229491a54e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc93a8083008a030c049878f141e194c39286eb0f0e2afc20a918f115e070c1188f6d2a323cc26d1c51b02451bae04180450186024c3c788871452283c3c380ab00de2afc92f86510ca6175437582930586453c93a860b0cf719ec33e875309764162375c0fd20ee526c037918f01ee06cc0e681c90386453c23486172352182c375818321ea52c2375cd7d0686450438092568b5b0654a5a40c3957e020c0558045082a024c3c78787110e20dc2d680c3017e1baa2d6c4c900de11a4226852924ea415c25d918f0366070c7d885650b5a1d0c82d46eba4ea415c25d806f229e185ca8c87671f62157c0ca94cb02f5030e9748293018612ec93a9056818701bc061867c8463146c2c4411387c20e8c40c40ab810608c455f804501261e3c50786eb0ca61c9405594e91ecd02ae0418231157e1bac02280930f1e283c32987250ca21e2c896876f145244542138da301560a5c847929f05820b0c007836700f20fd4089810f061252ba6d1c08304620114049878f141e2afc3758651222a11542ea888714520a5ca588da30581445602280930f1e283c3298725264e13fc5f49115010153d627681310eeb052c3ba87a88dd708c404184590ed6175c2ee8045264e1054049878721121e3c3b788871452283c25b86eaa9d3146ca69c1a30b11530e2cf867ea983054c0d1858903de4f4c09151a99e7a3f8c8cc8f7c9c5306542b8949881e303c429f4e258e020d923b1c1530a361d8a3bcc4592115158e8d4807c84632afc0418231209a011425b92131c52389420a8a9f264e1de43c3878b0a02140c84490b92706523421685c50a52179c8b9876710ca415c2b1888c8ef301149098a9f264e1e1c3c5908921724e0ca46842d0b8a1b2c2f3877910d5285e0c18a16a8ef44048be435786ae1beaa30c4b529114e160229325812651dc3c7531b8ac61d9a938d17d0f1e1dbc9c9484f8ad2213a8d3c57102fd2afe22e8abea34b12c4049878f0f0e4494443931b107a19e42ca84d6a1a71b6430450a58c160a4c84dc4b10cf9405e305867c97d306a42c4494da64a25348be4b7986b20d0a55fd44301050426380855a817b011405cd2a72649020e05e80cf0172115404181091122531214dc56516f1042608480b9017a020c14d489180de224214dc0cf08aa2aec00b804f08b2224414d482da5d2091c98a429ba3663f72084c0b9017a033c041950b046102f605c8083017a39cc0e18415298601bc93a914f231e3adc3058617052612ec14d40bd882a530c0379275229e3adc305856509761e7444386790e863aea05dc109214902e604180b9017a20b405d804f0212533c7be482d8172033c55f80bd010602ec00b8037009e4b1c0638479034e20b255fc0bd0172020c0e18abf1f122aec027909b1ef92afe05c80bb009e00dc0e780bd0106069c253882d882a533c7f184bb0e5b52247a9881b24e11c9e1b5929e8d3f1c941e3424382a6067c08f40bd810602e405d81091f62033c00b804d1ede03a40278fe5006e403c20a829703f2473c3ef876900c653d482640bb957602e60418eb91d2202e400d80bb0526090c05e882d157d02f60418eb91d2202e412180bb05263adc2659275017a3aba121c0bb0526073c0e18eb7105a39ca05dc0170036090c06280bb157d090e00b80f71d6e00dc20a81c31ce6159405d92e921563abc25592970e5902ee07b8eb701761c9c75740f78996073c06640b9810602e4121869f052620b473981c301ee008c98440f7810602e4121869f052620b473981c3229a03da416c4bb082a15943fe888122ea3aea34fc0831d7202e4121803f0d3e032c0628023157e12ec20a856529121cb640d842b09fe121423c8de30b091a7e0418eb9007e02e412184bb25d23abca678e831a1a342420a81cd0392070c8a08e730aca52248df881b104e10b48ff85d50c161a7c03690d28d3f2874380950484873adc26581cf177651ac7578293017902e60418415017201bc05d8293017e49d475b84bb048639cc8a7860b048e0a6e33e888109760ac43fe83e90abe06540bd4243897601bc20a8565234e030e305914e817701bc01f8d09082a463c0e681cf0386077c75b8e730976522440d842b09fe11a48a7855d0aae185c38094608173020c75c8e911d5e02e414980bf0176030c14d87271ce603de0418eaf1d720a4c8d2860d096e533c7418d0d1a120224a9481950ae203dca4c83e9228215c41498eb91d22533c7418d0d1a0e342c15894e90e5a0cb4121429b81063adc05ec4b722e615ac29485b7291a1d049c2882a8173020c75c8e911d5e533c74180b917d2008c05e8abf096e018c01f8d071a1610543938eb722e615ac29485b7291a1d04413882b105a22f48df88870f0a10ac21685690ace19e433f807f00fa17742eb869f0c1e0a6c12a8835028e1ffa5f4c0831d5e020c75c8e91019a132c75b87271ce612dc14b94e90bae53045f4828d181d2fa60418e91052e3ae406684cb1d6e5304a97828d0a822fa2393c4b700c600fc6838d0b082a1594a4491bf0efe206c413888100fe10b4a468255049e17742eb852b0a5e3aec8ba829b0ffe2b1c393869e817312dc01f8d0d1a1210540e681cf0392070c05c81df22823adc7398565291246fc40d8827085652348ff84ff0a52182c2ac90d30e02287255fd3091ce50f5e0a781c32a52) (ReplayFast.packedGroup 6 0x422497e4cf98c9612520dac2a701aa0df415380d5036a51ac97491111fe6097c51f82a701aa51ac422806519f2070c9c180ca99f31054a21905919f23eca985d51910753fce4228045299a48920dac2a701aa0df4985825f054e0a4c42280d5036a370c7f99479270711e4a4a41b584be211415380d5008a105416794550baa06d491892c728ce4e0ca2190591ee20f5ca51d5291f65519e1538293108a54a47f9c065008a510c7f9530b854e4c2ca24c0d506f94c2e14987db108a4896a218fe69eeb1c944af4cf98aca061c9ac4845854e03541be8845054e011420a845d19f2489422c8f751c2a384c1eb869d1ecd489625d874301aa526c8a692e900de453c0e182930c160a6c6be930b0302489267cc84519f2097c22e82a718a203540228e211c46116482584c9229a52740e1840f0e0205547d78365295e52da957c27328cd33e642282a701aa011420a845d18a233e4a9a85e10ca221cc429951922ea0a4c97484591eeb385470987ad1f4d33e606a8fe30bc21164328904b10e64ba485182932945314693a8bbb17fb11647094bbb81aa51ac15681cf2a124b1c03684cb19f121161538bbb04be0114a2a85d51eea175c2ee8415255e1d0c25d950517fa09cc040872b1b36194c43988772146214c98d876721721b9c2b0842b0a122114a24888c97fb097c10182bb036a4e043a68c3f17fa315c310863518a2316c11a8b2f86aa2cba957c2a71776097c02294550baa3dd406a94431c42388ca998d9b010210341398a3f28ce4aba7bac0d5258e073ca359537002e01b4a8482ad059653847ba5539881a28fc5448155255d54de06a92c7039e132ca358017004a01b4a8482ad04460c0467cc14f23ea103c67c538590821dca5ddc2a7008a10545dd94550bc24e14a8295359b32367434e87ad1e7a0f5c7be4bbb97760a9c06a8045258e073ca35806d2a120ab4a2a85e12a6a0b541658b16aa6b07cc0f8814f0302366444b8d94a7ab1784a8b4bbb97764f52a99d5331ed928fe2068a3eaa6720cc9c18faf295e0202a2dd45b22e92eee02294550bc20a9c06a84151776453497493850386073414982cf059612ec3a1874d22ea32a4440888711761ff442086530aca1d7c2688f7caa0b12bca4953d5808a51542f082a701aa2eec8a692e9039a0a4c3a693850e8645d461f8c5711020b5431a88bb1872316c3ae8652a70b510c7f153258b761342153d51d054d4bee0e38790a0e306cc9844d97881a06a41e342a7a0e217548fd82a708b24c9497d80451e463c5c9ea8081270a52bc0298d96a7ab4c9479192fb04be011420a840d04e64e0c91881b5044a3b3c9018f1f0e860f5c76f81a90ae205f49ea83a7189e30e43af8c5ca70b3c8c6cd8ecea64b117415352fba5f601149c29324a0e341c43285325a3523bb297dc045264a0a9c02292fb2a0954c607090f2aa5f5474040552d83a216ca39dc7350e7644fc35d850d0a6a21ec27e952b80461132a8ec0e106f9541622e8eecaa0312642c54dd980ba3762a5fcedf03063b3a715c1b302d10baea5f8772854f0114a2082a7008a024c3c78a0f264e13fc07082eb1c560202175c2eb054e0384791804501261e3c5078f9485d70bac02280930f1e283c99384ff1c5728b45f442eb808a0a9c07088930576541402282a701c25402153c37d1c560bac15d80451e160a9aa89c1b30b59542e0a981a30a365472715c37d04060bac15d80451e1638ac0228f0b298a020454481451c5d5416a208e2aaa033c2c04094c58e5642baa3fc01b28fd515e2b5931c9fe736fc7d942eb85d60df634490f285d70bac0229443299a3bb2175c25f008a0df4a218d371a763c8c76794550baa366c040840d04e6519c0d48a8905d607c409a923105260fbc1a1824728ae366c0408a310ca6060c4398edf10a63fcc8ba8f1ea8af1c945f485510a9e190a6cdc1890e5628c21bec25f02a6510c1be4d979dbe03cc3b142a7808a2a7c4498d971b360a9a717ca9f22623c12715ce2b1c5e0a9c54f538384e6515a1becf2306fa208450786530e4a1cac9c1437d80a60114215837d09fe0c5c30380811dbe52be39581871461370e2068dc2a45b175491654a3a39e3f8a153c4bf00ba1e1c3c59079117e02c405982a700f941c60229070826b07d409a81f0a707020413994a2a5f70a9487a51a9897e460a88ac6bb0a1a14d42aa50f5896642fe85f80929bef4bec26a4dc384e60bd2455c1b303dd0a9e09783df054e22aa6dfc36b011f061c0474abfa24a22f48b449638b0a213628c884c92bf01142c2858b09fe06044b146e78dce1ba433c46eb8932493a33dc18301210df6022842d269617541be43d7830654644af40c384a237dc8be40ab835e1622041c0c3157e02ac8078083008a023420a9275201a024c3c787870f160f5c507951921723efc7c4928d0bc2065427f95130ca90f5e93a900d097601bc8a786171b8a37043c395190ece3e242af81c32a5206548c7801b02f60fa41eb40c3957e02ac807808301863efca6288928187020c02280930f1622fc55f80ab201e40143c38203298a1dac99380630ef217742eb807d06a642246df8dc3082a12dc94b9383291a13bc307852904ae45cc3e9900d26362232055c0ab00de2afc04180450186024c3c78a0f1452221c329914f24ea182c37582930cf60b0a375c0ab0992)) (q (ReplayFast.packedGroup 6 0x357cad495a508aa116c3228d54ab53014402a8ce3006e015c6a480930f1e1dbc0fc908f1a95563ea0b958eaaf70c0c180957aaaa30c0c1839550ab4f06a41e1464581aa4ba456786850bf649ac2a1864505922c5aad2c0372881563e0288037002e345cac78dcb01aa4b1c71995a519e63862ad2c0d5229a06cc0e195a4ab1f015c6d380511a2e45f4892883d0f1e28a41288017112a0b0470c8293231e11840d981c32b1e56968cc8d84ab474b740008f0aaab700fcaad55a1894217ec335559f852a4b72acec45d299d566e1b58d72ab3341cc8e75597882e12b43fe4b4d86060c04595cb2b16720e345a6559584a23652ac9c45521b15646043841d00a228eaac7ce190d2638caa10d4211771469e1818307234d56360fc954b808e552aab5c275009e55aaac5c83b26c552160d79484ab1309dcac451838082460aac4c30506021814115558780a249923d9c30506021ecaac2c45d0219560e3c795818ede3772abfd20d104d55f622e845b1bf1521639e9484aaf70c2c9f6c36b1651323e1858dd6929f01044a74ad9833631fa4b5c45d12d506760ce8c7e95ab0c0c1808ad715aa0e1456c4c83850a4fb263fc571290531e60d8873d050a521263ac303060231e463a8c8f070a31fa63ac30306020e241c98c7498f30c0c1808c7919060e3464e5099894a426439b866caaf317e487051d7a3ae1612abbc2cd231d0b5e16b914caae7127c28b9573249d0b5e16b918eaaeb1d0c7335573a2be2d42ab8c6e10d7543ee29a90faaadf194c50788411129230601c845b00c612dc20b88c101261e1c3c59125211222fc41e948d00fa134c09883530ece052c27985930f4e4374298556d8072510243ac8751f29176e01f836b259e1f7c3b790b90f3a4d442ed842caad7097ca9951098ad6129428d8511249e1cdc8844835903648ba2f1c457299d176e2f185db106955a627f935c8f3f07e43cf5567894e21fa87dc0f921f5548e1ae9522aacb11548a15563890e14cc6a6547184be09dc2fe8685290e51c411286450e6e440aab0c03900fa44c4952555f907a20fc89288bd117e22dc9a88105205d1f5689f87d4aabb18049a2555b80c6115c41e883b107e22f484488bf085a40a403f85d50c16092c31f51dfa3be49aaaacc7150d75555e074910ca81b006c7e5526b88de50325c0c27b0bf651c23d2c4a924d51e7e074836b0ed21f7c96742a386d63e7a126c00f04e103ae238868909c9039e18581f9008e1e943cf87cf0ede1d941078209239e09bc07580e70bb2177c126825305462e02aaac35504ad554e8c6953e8fa31f443284bb786160dac5db55518386031c242817eaa9f061caa6c043012d311e89d9128984326dc10389d097f330845fc8207188d4dd62b2818506d607e49ba9128aa970c2c1074a4783f206241858a47012d35866b08d5f0685339e6738ce5068555260749547830a539aaa1c5590ada14faa9ec6f30ab154ae3a185bb1989515e252856b0e7a257a538c73514e126b635589ac81eb145407a8120a8a3068439e8230a69b12649ff878722d3206c8b450fb8a1a13f2845c153269922ae216842b0baa13fca4b4775840e2c1a091c4ad25e504363ba88ab054e510c02280930f1642e421685d5225a22fc3c787cf264e13fc3c387750d0a048c0da841505763b3c69d8d3728a202040c4908b1e2e43ec13b810d1dd943ee25286852a7a19b439b90faa1171b2c031908b0ac601f40fc9456a1f719bc8c684690a6a54ac87d410d83f20c2c2b180098412002403b810ca03709eca384e2f865a406a3bad51d0246550c0da8045082a0aec04993270f0e1e2c45f90b9085a1b2c3ba8f6f1c5e0174991835319ee158aa2bc1490d294e3e02e881b104641e43c2938ea35313048d4447586d611d29ffc4c328ad406e19582b8908b11a49ff4123808a48b40918685108a068c80d84a5264e13fc3bb8587091e233ca8589992981406e252868504f606bc39e94a12036163223ac47508e555160fc93faaa8316ec4b547778ad61dda98bc471098648ea455c6852a612116252925326ca0fac422484986d64b3a422d45106f62064324866a8a13123c2c644f18c264382091c1232a8206d415d80451c5e4c9c20a8a9f0f0e0174101878b117e4c8c85c842d06a61b2c34a876509e21e3c3b780fd0a120d4c34a88490fae211412b4123aa3a048caa04775808a3c2a091c1b5008a38bc54f805d0f164c9c45f93230f1642e421686cb06a613fc3c3814501fa10540d1812311563f94102876509e204b43ba48ab8f0e41e4259931701624f4c4555541aa3a06d479080452a82509c04b5541aa861a24aa05543836a510c7905541830211c428d887b25bd43ee1b790faa71f3c14259938f016154fe39e84a50ce554f634291eea3c701fc27f91e28b5312fc2b281b90b5154ee39e9496aa6f0a9c7915535a0e609b2a99c301060a088a0e9d18103a5533607c86baa96f1a24273c4c509cd52be2389020a8cf1a24a1c54338d1248c6238943296f30c045bc51a988ce138285ac273033a48c485a4845846609aa153c04523510a6e3a087ed0eae1d645b241b5854e03541be82a701aa0a6c97481b5108a314622e8459209d0a6e15380d506fa0a9c0da88450526115406a841508ba1164628904f20b213248a6806f089e070c305829b1f654e0e0e1817e9fe7) (q (ReplayFast.packedGroup 6 0x363c59cc4b315f7017414a9599212d2b5625490bd2272430c6c78dd71aa655ec3868d7285b3056432284a105b233ec57c8ad51b6d2be6181924104fa036c0d281911612566c6eb4ad5866a0ca418082bb0132363c99d826504a24fd469780cf15f2351c0678d532272323a04cc5fd01310b66250864502b20b643bad42725490b666a982d900a60c1c3b144758ee620f4a4887dd29f10b666c78d5308ea0b646db447583460c0406181451b450b666a983292b5a542a0acc64508ea1174a21815882c7060c8a8415986060c0416c877502b2103413d83c282b317546b0870d259633ac672877502b211740fc85d5060633d41b5909d16122b5c3348397168505660fc804b082a0c0c06a8cdf08ba12cc02e842d10364e3c83c876505be02c40b18159175d1dd66b085d5259633ac0fc81a30352338c67a830b08ba427216cc33506660ca419b877504fa0b643868ce685b32fe46b0827d19d609ec67a8303060255ec1b58ce316522cf41038afb05b22ce41c881a315a92fe613e8d6119d6035466f8af78966017493647759ac20cd41998d85259633ac342836f23de1dd406a8af705720bb257bc6b506660c040f18d1d17f216ec68889230b6d1dd61808af70eea2c526c2c24b0d0a4b2c01f845d26fa337c06a8b169ac30c04603c27704be17f41124099860a0c0485e8283248e02641154ba9980e07a45d44d33812633c2461c73d17d111d632284751ac234cc2ea845d007e090c2168d85118633aa6b0c5fd1a670c141808d9f00a6353c115824b0506117401f937b26fa35846998d011b7a541491587eb1c2e016c14980f69ac34df46af8d611a55367e6cf845d007e090c67580b91e1654146ca8d2924ea36826cfc04b048611746c2d44119e209446b0c2970fd5090e1808307009a090a6a7c3050602014c1144d478952033c8614b37860a0c04027828304452c6e140958e8fd70b043f487eb0fba22fc856807e88eb369c22e8475134a367c6808cdf15c32b843b944758c8a369c01f8b1b08ea358419a83330562117420a8305060233c468084b10ee617f414b937b107a210441d87fd0496221c84482290cfe523400b859f01ee344223ac45d007e11d46c24b1b866a0ccc15886451b4e117401f86b50602033c05d90bd28d61d2c25884d5107a20ec41f88bd211222fc2159139163640a481786e91a8e041c59b4d47882a0bdc6a48d470bb6353a89cc1a526ad369e6d3910b88ba367e01f841509621dcc41e883b117a10ac27f8d9f0ecd369e6d389a519e2337c719c45d1659381e22e94409b4f00fc19a833300de0ac48c780f708ba51040e18415066a0ca4258951f19ca52f43b94d8599e23404a1a8cea9ac3117423ac0450126524478580b90f1e1e1c2578d330ede41dc70b81cf234e515c23a4d5f81120c14183841f278d11d66ef8d79030e11d260dc36b18352c6e6ef8d951aaa55ec6bc427386060c042068273078519162508e070c8a345c4d2c45d288519163228dcb01b655ac6d389a51a8202ec6c28b1b19b637c4abd89931abd336e181830104f2569258dc33506660ca419b819f034a3584abd8df0934b19146e580db0942381c259805d134a27c640d882320f21e140589341036605140d381ec934b017425986451b96036cab58da70942381c01f845d19b64d4421684ff134a27c405881b3163636140dc8e331bcb069c2538de096370c0c183819102ed27c602e803f08ba105417b830306021e5c45f9341264608cc1a98207040a2ca43b483d9025a03fc4f849a58942381c22e803f085a4d4402e84b30c8a372c06d956b1b4e105419a833306520cdc18089a5016605143cb88bf2646081c1028b0716361da4165938b01fe3582322c4a11c0e00fc22e84cf060a0c0415d80831a8212cc02e829501661e543cb88bd117e10b499185d50496094489c8da68943128432292648e1b065463f44a18e1a02a4322841d066a0c1419b8307094201d401a44a18942386425080871a2e1c34034941e8943128432291708e1b19143868de51a82467466f910b2b214676a0a919d21eb128487a519da67a46726f2c645240e37928ced22b04964674ac495951b79562622d80390171467618283010c0a08a26f2c645083a0c141838089006a01bc02d833506660ca419b83011c32372c22d8de51b4e099401e825100fe1e04892917d1a2e033c251878315f2430c0d28d61061637c26f2c645083a0c141838089006a01bc70c805b283e474c68b470d8c8a107418283071bca022406a803500b601bc9038e190e1a369c8ce8d17283f00e4a0f470d8c8a10741828307011200d403792071c32016c06a833506660ca419b803d283e345c38680bb094637c46c290c32af63582903c4a122e317ec8b84de58c8a35046f295891a5137966f28cdf083a0c1418395ad1a5a481c8858034a40f010c049878f0ede022c4248d24a217128419a833700ea43d62fd92068c8b00dc02880570c8a442c87a8cdf1a82024c3c7876f2b5256acad6c27b2b1d56ae14b8d2aab53473c69455a5881a0f0a87ad5a5054a00dc87a55a580a25692885c05122165696a0b8d16a217191402a80572b4a34a46a48d8b0966062488588b6ab4b1914ad294171a8100260058008ab4b00dcac1809283270c0c18381c3032605daac7c30306021cf40d483ca8c8b0154028958f19c6) (ReplayFast.packedGroup 6 0x45fa0b7c4cf1fe611740b78ea1021a37c434e8bbb01711a762678ff308ba05bc750810d01aa37cc6f887ad1f321a742b28f5911063e5c0d9914d204d05be4f8816f107641e486f8f091d470174152933e93e33a8c784929b017227c49a892b189fe379294dc5bb00c93a8e22e8ea321bf437c7cc841529164e9405c49f180ba12cc2678ff301b627c286fc0bb1e1201742598191099e3fcc06d845d007e437c45e956926a14a5e259805d257e01828efc04f156d40c62cd80b8a03b115c7fac0692b3d3fce7fb8081010638cc7844f97810200fc25a8df31be2557c9798f571f323e5c7848fcd0b3655fc9834fcda41e4a2a7cbc7ad01053d5e22d84b50aca19ec44187870b363fca06fc68901be43ca783c4bb0cf93a7e232849d278537b620b92969b3f11945d8470fa9a219121bec03d04a201fa05cc0b90e1e3c1c1be80cf1d3d17be2f7957886fb37b4818837d01024a6c22e93768e1f37b48188d9f1eae3a7c01c870f04ee024cac18fcc8e1f3d5c74f8039254e367c6f690310e1e0df43b980809eaf367c06d80b89b3f02a46f6903101720df407191df203a3e5c01e803b1f9a3d5c1418d9e9f2f3fd41be80810966017405c90970f2e22fc3ca87cb0f42477c80e80a901c637b481892b11f9a0a0c30291af248e564c6cf84ff0302064403f8f571f2e092c07494c904494ac69fa825108aa4a5495851df807e0df4040845d015202e47fa80e31bda40c49fa8fcd229f069c923502581a2020a6f6cded1d3e0df432680b9229e3c1c0688083203a40948e98fcca04b453c783837d0c9a02e46f68e9f01a2020c80e8ff50102094401e937b2b0e40928a7d1df229e40728efc05d06fa020487ac45d21e9453e6f692611d3d43d615292dc9bdf135495a8f049bdb00e4049878f141e37b40da91cd203937b601c8093011a02e41be80e30c9a020c80e9125107a020444a90250f1e221c50784630c8a182c258865326c619e43a88064817302e46f68def1e0e43d42538e9ea1eb00fc1be808108ba3c2a6f7c4a71d3e0df425290310fd637b624f901c8fd706d4041470f86fa02046f78ded08ba477c80e40b98fd602e47fa837d010237bc6f6914f1d3e00e4049878f0ede4a6c22a845b08ba409480e868524d643d4914851d002e00647e6870f1bba13247835377a82e407294dc37d2ada02028a7c0b91fea1fac3d28051203a0df4040845d04fa2c3423480c88fd70df4040903101723fd48a78773107a449445d87eb1f9a21fc54f8e9e8fd702e47fa87eb203a0df48be86511d3e1754a0d881ea29f40c41be80811fea1fac80e845b204a499402b80511f9a3a7c86cd42922f91fae1be808108ba06d474f887f299e3f3205cc37d01020aec86c901d08ba02e40418b2d1e0d02e686c901d007e0df4040845d0fd640948a78fcd217a02e474f514f86fa0204703c03f28691fae86c901d06fa020422e803f0fd63a7c01f837d1c0e02023f5c37d010242f47e6825126fa3c1c97482930fd5436686c8e9f06fa020401c8093224a20f444a90250f0e41e43c7888723d23c1c03792e9214a453a86cd0b1057611bc40f90d9253546e68dc8650a57b0a0c3374687890e19aa1bec6871eae4af47cb803b06fa035c07080dd1e0e3fd474f81630f2a47a21bed11b1e0e1a1c7ab92bd1f2e0df480e846d2166456c2748fcd1d3e1a240c18ff504a24dda1bed11b1e0e1a1c7ab92bd1f2e509c74f818325f21e1c83c91e906f9509e24c935b009e3f3488d8f07277a0df61be8ff48d0f1a1c783911b8932446aa0fc4ff1ea51a1e25f86869c73149402a8e388d0f4ebc74f81a30a364ff443d901d0d0e3fd49e0c05d027a4f043c34687836a1a1c8185189897e4622a0ac0d3295d4fe691884978a2e125a97bc4c10932022c20f8571092a008c07c92f6a57b06548bf819509324fe474f80dd2762029400d92bca7f3065480e84990ae2161c27f858b0db6022c9e3902527bb116499353c78932107c26084670e2a48ec39f538b898a035ca3c53318e2e0e0298cc47d08f24cc498c8adca6bf3e1c7ff81b91de94ceea758226994f33346538cd18eae3342653c74f194d33463ae8cd0993b1d3c3aa8c9ca65b30cc62a875318ad4bde93b85cd089d4af62b8930902fa54040e292f6a483102c0fa52078ae206642c351ef819e456a118d0d5034612849e982308ac700ec2b151a78b92113a287c5c90a1d46761b3929ea3030a5485f51718106038a8b7d1811c5145ae1428c1ca2a3147497850c3907a4cb2856c5250eed40a6149916a9bab13fc9af43118692041c1884da785362da26d1c6470ba5368693f92bd09b10fbe85583ef018d367e0cf85b89b0b1324a4e4d61830e025a09dc4fb027603ea647c04f22dd2fe60cd8571094e2adc06d858b27ba51fa3dec05d27f111ce3de87e508e52ebe0218f0a94a7294c8144b3d87c21c8a57cd1fb02b206d456a8d2e84e706a41394ad580ae097c3d94007a24a024c0038dd48c8b01bc264844e8943068c0a98da282d71ed40b542d98946430a0acc4a10c8a056416c8ad51b6e2be467d83012afa00e46038d8f01261e3c3c3876f20f2433c8e78d2f052603549744ad595aa33ec59e82bb066a55f454f8787262a41e48678d2e967b2b5467d82bb08aa133cabe80e3153e132403784b10f1e113c44394d095ab2b5406780991a5e)))) (q (q (ReplayFast.packedGroup 6 0x3b480a80a5204e3d3a04aca13012903b611b900b033e03b40c8c4c1177d03b60cf80a51e9e08dc8058dcf01da374c0c884c9083e11a428d84a102a6155c2ae8c270dae14d427841918322038c0528f4f0737068c28f419f814a3d3c11b900b22ce400c0c881a3033e020c071851e833f06441cd8e96832308dc80580a51e9e22a40528f4f033e3bfc02e93af202212bc2e480b10f2e22fc3ca88bd117601340d1841508ba00fc9a89341268e43a421684ff0d960d4c07294d3002a064439286530d2917260528f4f036606e42e448a9a2ce400a2edd5190f0d08de0528f4f082e08dc74b85db1326034c77f806927d222a22edc2371d2e02947a785db2526400a2edc5db2021296e8ee883c8bb7115c0528f4f046e3a5c25a84170a36065c7c785db1dfe01a49f445db814a3d3c28d81971f1e43044c9804d1ba2373466d916b050601942ed8fc491533e3c32ec51b032d17269b28f8e833f02947a7819f275e351c06780830f06400a11bc23720220e6e0528f4f0a3612649038f8f27fa400c02281a30a3e035c8c98efe846f0e6c8018045011a08dc77f84cf014a3d3c6e88dcd16f622dc07181810a3f054c25094e921aa07b41d98359086f0f94208439b814a3d3c11b8eff02a6015428f86071f1e06e47e64237814a3d3c11b9281200508de2678083007202947a784a1106653a4a2883091f1e1c941cd8064814b02948018517086e08dc0529003093e4f0c77f841d01da2e5c5a892db1d2e3e3c91e9015098615ac37592f10cba1b6438a8a5a886f0294801849f046e373c0768dd3202222a474b94190a2e3e3c5a8843501d2060c812801b0f1e1e1c4439077086e3bfc7e59015248a06cc2e4845b2016309c852918e8b93374c0768dcf014a400c80882370a2e2d4424f8435003610dc77f8fcb202a22a474b94191f1e060c5d8803b129e3d5c8058645159e13242e485350bfe44fc6274fcb8a2e127c2b584cb249e3f2c36c8c4e886f22a474b80a5200650647c790250f0e41e489282371762017405884372016116c86150ad8aee4bea5d8c4ad096612bc8058eff1762405221bc0a52006373c6e981b303724054349879123da005c21b48a9814a49848014237814a11bc801415d89861382052d1651d2e129c0ae9011014a116480581b781ba48fa052c15d2022459474b90ad1dfe017402480a51f1e03a40d380dd2762013c7e281911bea12e47e8900a8323105493c40a582ba40448b28e97094e15c40cd819125de0374a8090f300361b6c052868313da05f20aed1651d2e11740ae8f8f036e55a499541b7a2ca3a5c0ae8f8f033615c48568eff00ba12cc253881b104641e43c280b1268206cc0a285ad03da07bc2c583a307c222a20aed0ad1dfe017422e84b3009210546e88dcd01d205749a890fb103642e40a3814920f21d9441f936101624cfc9b681b7046e50fa0aec45d215a3bfc07484b322ca3a5c02484ff1bca40540dc93611bb21e5408287b502b9459685682a71dfd456603e8abf0f0143ee22e932b230e4d02856d11b082a404404190ad202a12bc87d8e97034e02ec0678f8f26ae03a4aa38064a1f740448569015095e020c252845d082a43ec24284c9157e402c413883d25fa01842c989870ece44048b450fba02242b480a84af010611746e780ed1ba6437c7c79025224a4ce286fc4a50ae254a496d803101f2146490850ad81061294808845d01da15ac2659173274a35342948e9720162afc03184ad104e11026a6c41f0a6e12543248d4ca11b04c484650a98c26368a668c68321e5333628c924e989f107424f92f10b0a172caac4c4588fa1074947924c988712a414293f697e316cc2da8575241110161ad93d088030d7c9ef4325880a0c942004bef898a1382454c1e303d222a40bd4bed97da310c5f785a5189d2fb66228bed0b322fc2622c59b0b3a3112653cca7199a33446545091882e018c22d944c81ef01bc07b5075807a09448485027893e42b2653c741194d32763ab8c9c97f34e645fc5025808219ea810c41728c1407e28d94c09b0b526c6c24ff7897e456266dc0d320491ece0d28cda89eb03cc27a46cf80ae1eca188c6cf06213fce253935a9f9f126448d45798af243ea7ccc277290d389e0ac8e269f2f12e48b24f598c9a4aaa3bec6e50ef9169e25d85a69d4312ec9cd4df1891e49da0b7c16f010237c47508f0981ae4082750c16f08e202026f8c16f010211c46f84e9d98da234c6624df182de020424c8df11d423c2474e92271fed3a760b7808117871a245e14df3a47e02026f8cdf1204e05bc04080dd09c61214930901f08b237cc05c81a70b1601948779388832306449d84df382de020406e891a9be305bc04084c1276527c6128803922fa41b43c5800b27551a7615290748a1f070c06a914c886f11f42ba84350a1e10da0b7c69d02de407c4f89421017127c60b7901f093e1a744f88ea11be641dc6f88f0924c6118428b8f5922864b6c7e78f990aca2a140d9914d231e03541498ff704a242a26f9c9f11d421e1c0b7901f093e1a74931851724ca3d6496d80370cf63e626f8c9f11d4205bc80f849f0d3a41dc93185171eb24b6c74e8f9893e31a740b79587203d1a760b7901f0d3a4984750469d8d3a409c256816f203e116c01c8063283a22da34ec16f203e1a747cc8183093e40ac7ac469d8302) (q (ReplayFast.packedGroup 6 0x173c2348618942f0a945da498b8eaa2f9a4a7cbd917b61d3c5ee48839e2a043472a465788f6122c2c3445f86ba195c22f486384662cba3ffc2332aaa0d54361898a8caf195c0f395228caf497436e86568a1311fc2844657823216222bbcb6916b61694577453d8dde0f9c5bc445f82a60c7a133c3e106f508fe11f826717a616945ee42678b3a166c5ea423f97422e7c2cc8ba6847708fc11d416384ce117c7f7915b08be3fbc0b180b91d1600e42bb8f430cae020425794191f0a48f42b281831de614f47f8867b9eae36b232bc5771e86117c7f7849f1d16058c05c941908d64f0c7c2923d1de515de22f8fef144215dc23680808aef117c3ff8fee8a7b099c8a681b30386220c7c244f1809e4ec222fc26708be3a2c6e684a71fe237cc0b180b909e23bcc25e845f1d16099c7f9804f1f72069c01f845d1bea22f4215909f09fe3bfc0b744f188be3a2c1338ff3009e3ee46e68ff1082a058c05c92e901760a4c7c2856509e2020425791b689e3099c22f8e8b1b9a3a7c7f8445f82c602e413384f101023534257845d1fe20a9c7798083229a14f40d981c308be3d0a278c08d10c6099ca57416384ce058c04081d389862d1a0b1c1d31fde058c6d98daf099e35342788ff083a7409c0b1cf4302c636cc6d781d31fde35347f883278ad611a434941d39b6636bc0e98ff11772118400b869308fa15d492641d39e86058c040845b04ce11bc0e985172aba49ac1488b0c83a711bc94a8f4302c60204842935502dd058e13384c31ba6099c32b81631fe23734745832703a63a5c779432789fe0c9a0e9c26702c63fc46e68e8b0cae00ec9a588232202074c33d8f8483a7073c13384c30aee074a32bc4591fe2058e6cf816288bf46647c2426784ce3a2c32b8fef00a23d3c32b8fef04ce3a2ca00843d04ce3a2c22f84a701911bae2b581a71071195e22f808104ce3a2c0678ef30cae37949ae8db10171195e1338e8b019e3bcc0d3845f1a9a3fc401f808108ba12c427f935121724e3c41f81e300c220946e8445f84ce03747454267929e321c7f78a171de6117c7f894191f0a11ac24c8db31b5e28847a1923d0172099c2b584c302ba21f428b91350dd62d4400c87250b92175432b816e88bf253c50b8ef3190e3fbc6d98daf08be38e47a18fc5017248f47c28571032a540497b8f549f8b253c64394211fdd285e06b894f811a36cc6d7808101c6285c0448fef1a9a45c4258845d1fe214f42648f4324ea02e486f8f8503064a6c4a74c87811a035c4314a1781021ffc7a180811b6636bc0718a1722e63f1409d8c87093e50840644fc58ad6132c0e7916e990f022428b8fcb16a1285e05c929b1d16321c22d8ff12832145c9a294111f0a175450b816e990f02e4257894f030650647c2453d9b6636bc29e8c869f1f16ec9ca453d894a068c264841f011215ac8b98527092a14f48c647ff80aa1ffc7a7d2651fe11ffe2678a21093e10f406446938a6e1a4c3ff87909dff129496d8db19f0a06e494d92969b5b116c4a74c878172550403248f389361a0c47948639d1636b44318c871f0936b609e8e8a990f3bcc3c3907926c202e45cd81631fe12e6e22c93fe90c712640ca878b2172022c96d85712a0213fc36d934b08b24f1c7f8416388ca13046d98daf0a6e4c147c288631236037474584f1173600e47a1816311012e6e23286930a6e3bcc6d98daf1736074425f91a290c7130429b84650d2636cc6d7847d0b661ffe0e88b9a8f0b0a0c11343279b6636bc6f286eb1d160c9c22a846b08ca3fbc7f88e971de6073c87f80d725ce51aa193c4990ad6161c37584c31f9e05740ed81e521fe157438886370da21cfc032822f0b91099e05c856b0932099c22a84591f9e05747f78839268a145c0f286290ab9099e05c8499046e3d0c01d856b09861e6c94581b30b6643fc83e83df0f0a440420b84cf00ba36c46d68f0500fe051c0a482330ffe0c9c43187c70b7a06f40ab80e920ce1dc477f854104ce321a77fc56b093237942c3907f1d153a5e2b5934c9ba744847f74dcd9a9a33446a6849d02de37349da80b89b9b11646a68dd3103642246e64dd3a13e3ee40278ff29b9b116425a92fd093a00fc23884e3090a373440d842b1b9f13fc9774dcd80ca1d0c25a8591082e37b4a4485931f0a32dc0cd90ef0b15353604084ad08b2373c2698dcd1d1602046a68dd1a53602e26e7cdcd1d16129c04084ad08b200fc031843d107a20ec41f88bd211222fc21592fd00fa13fc29481450192155a6e6d43d28fa02026a6c08108b24a147a18d4d25624caa6a6c4ad08b25022633c4b311f723ec26b4c6198c2319c3ac8c6a97372e6c0388109829e042266dc2972389313e152906a988712cc40d90b920f2422441f928b15ba166c2694bbf842e101211dc23b00692ec638c8746972f12a404384c70ad635325bdc2fd05fe1dc2509d2cb02dd22a6445860b08c619123bbc0d1093a52da108c47f25b1082e108800504151a567e3836b1ef5148602593d48a23131489984ea8357107c2608494833f06ac62140ed86720cac13240a5833e03b480a80a5250a3d3a278c537098e054c2888469240621148f6855b0a42184c38086bb00e215d4a96419f89e240440cf900308ba510c74b45c98e62196439b92d48a3f126411b44f1814a3d3c24c80ed202a08de28d8776833f) (ReplayFast.packedGroup 6 0x674a57848084271d3c52a417581a6127426280890d721ad419a8333009e4eb4158864b262a4c4c6d780cb0a2236f40c0855f02ea105c25b93591ad1069601c8b41012506762408213033a34ac0d2821904fe47ec678427f8baa372c4088d890bc250dc6db4219833a34ac02e81a51b9612fc50292ad239106963418480833b069410983350666120435c86b50c42186430f861b0d06248c13f8d451a820674408881f15e634a20cec3050602337c01c8a9f14961e3c3c3872b145234b40ce8d25043234a435f8229082a005ca8c92031a79086612893cb0ea61d7460641a5890211c4109848115ca09fc6a286831a82069466f80390126292c3c787250e56283c69686510baa190c2a88be8834b350419a8333056e281410c8aef034a0374694878315e746cc69742199a82351435a86a906660ca4208873f043234b213fc29704260cd419982b709021a0c57e82c30582094413f4aef893a03749d6427fa3d21e543cc91251176221c54f827f1b5233ac7fb875901ba2c7a13fc27f1fee2bbc68e80ad10212bbe3a9865284ff38ec68b83fb009e05bc13f953295cb2bbc240833304260cd415b8a0515c90f1e51683c695cb1a0c19986b512462bf416182c107ea09448f48795224a22ec5728e3b1b5219445798b4c95fb47f43f34aef89020ccc35a8923066a0adc57783f5140a2bf406e82c319be48343f44afd9a8a2c9c3a18fcf1a792bbe6a283330d6a248c1098335056e2814572cc6115ca01e45c88b8d0eb22e3a572cc0517fe1d646004a05852e0a94695421987f61cac63242138902188c31686390d062bf4859830104261304227802125ea08646db8415140a09fc5774a059b9634ac25f80a509021ae435a8ae51b5e13747ca88730ece157c32581aa84331204311862d0c6e18e43418afd0602084c260844f25ea016c19986b51246092c1948219167610445024b3b84fe337c575c297214e2a7a502cd451a821ad4354873f1a5a0fec3958c75195e1d546554219853a12fc9db4213890218e457e90b3066a0ccc15b8337060e01d450282970432238446e82131609086612584810d060cd419982b70c7218b431b8afd2166281410c8aea940b0cd419b8075060e34ac6db8dbd15de1164152808713e6084c6074219866a0ccc15b833700ea1ad4491829704960b043f491251176194c06e8b3b04322d345ae8a05140e28ea5aec74f0ea231ba5a6ca9f1a392cee18283010456305c60c80370e9e024c68e4afd866a0ca41324aef9a5636dc1538cf095d735045778e1889032bac3118afd0c72120257ecafd1b822bac12592a31a6d120657e8aeb04960cd419486451c2612046ab82650c5a2cec68491431bfe4a945a0d1310ef12cee04c881f010637fa240cafd09022baa59bc6650e9e2942240cdc104960cd419482650c5a014ca52919f1bfe020c01f8283050238b4684808107f6120257fc45d26f92bae57e8aea90cf171443888670bd52bae59d8aff15d60c041288d990d9e37fc5a08083166e17f47168d09044a4a9414082970f1e02045148b4387f60b0a5a0cd3723d21e5489288bb153e342404c8811015a389a59dcaff15d62bf46ab82511b321b3c6a78dff0baa17f471380830ca234dc59ad1fd10e52bfe6e08afd82b219343454af38baa2042578d0f7057d2bbe03484b927712bae35a833506660ca4491868b0c9a05646e08e2d05620a5c5778bf51b320a042088aeb01012bbe19a8333052e4e4c1588bf5180a428c33287e718061d4c15f4aeb87f62ffa572c0a50d6a1aa4199832906060c04208873f1b5e1cac30a8b4c95bf41cc99f48518f66375a408c04f29c1201625993b6900737e47068d732afa381420b84ad0f8f16ec3e2c56527291afe69786cf1a51185659a8385168516be2d783f3027e1d2c359853e87bf0f7c09789fa88bf1f740fc87fd002a09060b3826e843f117410a40fb848203ec22f83af07620e7c1d983830b124ccc2a281eb03c216b42c4850d043e1b8418086150be61aec3818aeb16122b4c0ad8375100a2ab43e28b6516ce2bfc1aa86bf0df51f161ed813315fa2d745af83550eb61bf237bc04528bd1a6e23d858a8d331c8c88346158dde2bba29ec5fd0d1514c628492e08a0b0d5437d44938d861bda120c45f07620ecc2a88588826704cc2cd81bd0f8e1f1442888030a621a641ba423b896611746ec421d9146227443490f10bd61a6c2824215896637ba0ffc0832001046e24992d681f72b9422f83b1073e0ecc1ae83010b124ccc08d850d0aa2153c2a281eb03c2101c2d680fb03fe085410e82410a7a0d04408823b0ba6529a0ffc39f0b5a101c1d883b303fe14f629e8b790b6a2b7a0ffc40d07620ecc2c486e3060207fca80925683ff07fc1a0848f227e18542e94aefaa122b7a572c45f075e0ec41d99473094a162a56fc6ed0de615dc6c18e3715be2b92573c341293d2b7e5778af102b62b7c3ad8ae695e32d0c3ad8b3a95df2bbc3ad8af295cb2b945a0815b15e12da623d848d0ce501b603680c696971174a4944819696024a11dc48108f608ea408c493091a08ea1bac3db06e916fe37b91270b7d0f7640883dc96c31d6c3a88be496b7020422d9018968f12a43354b0da95a202257ac5bb18cd2bb623c847d0b6d15de2bb8b0d15ea16645764b2f80ca02e42dd8080961b166c2ce8b608b9f))) (q (ReplayFast.packedGroup 6 0x24a0ced2311b7905d60698d89033a014c6a5817519e204b46db803f03261264a1d870d1a5635a40c1923d0122371c3c3815d1736119c6de419d88e212640968db7033a36f422c80d302ea33c401f8cd703260bdc5f78d2b24de2afc7cb419d893213040c984e082eb034c6c4804f010e19340968db7066a0ccc19b819d1b7a11640ba82b7140a01d451d847113e505d606981751b11067624e80d31b12013c043812d1b6e193420a86b90d6a107c6af8a3b1a56281402d84bf0c9606ac2af87fd239104b606990b31b11034e0698dc102b256746db846f01a637040ac959d1b6e00f419a8203065209940968dc102b212c40c9819d0ca2194c2ea881f0c8234cc305878f224a221c41e867926c61d44052419d9b8221cc43e885322020674305909b1a6601446af8a04833b21cc83c84b10c8a34ac02e8a05016504b60698dc102b2193419a8203065209940c986b90d5236f430c845b0c8255b43048cf123de04b2069c33504060ca413281930d7211c4069849b033a0b648d48618833b064c6db92310d6a0ccc98b874b1b8e064c6de8459014a1d0c65e40d3840606741578471033a080c145819308da131406984e488db0cd4194826503261ae4354833708da186403a86412b221822236c19323510abe24e849b051506760ce82af19e211b432681591b82126c0c991fb09ce34aa236c2af19e2067432681591b8247ec06b8d2a85b311b42fd8640855f067432681591b820abc32681591b8241bc00b833506660ac42758a0516090abe0698d2b140a017425f9094833b06741578cf1034e16e2157cdcb03260c0402180930f1e283c32882af040e308a157c20303260cd4194826517f506760ce8dcb04061ae43548335066618246db85e101060aba0cecdcb04061ae4354819d19e212043048db70bc20b640698b1485b336dc2f0833506660abe15782d8890312740c98335066e11b4858959101a601d426084e0833b06748fd8d2a85b3281460a4253832650e20cec4991b96064c0ce8db7112611545f7419d88da2fbc0c9c19d0d1206740c986851c4d064e0ce86bf0b06457434f819305b2094c86c8d0084a7067432686a90d6a064c1c1873f04a60354181830125d20b541678c2485b336a4a628cea83271a7c35f819d04a603540c98d951b164ba420682cf0f8d064e34f848109620b6422a819d04a603540c98ddf25d21914149860b1115064e34f819d04a603542c1848122ba12c419986b5124610340c987c7059e4ba4a358e1d1a0235e470b87430aca45f448b921c8d3f0b6422d8481833a094c34486bf1b3200f4716858301aa1a7c040840d0f66064c3e38d091afa0b3c974946b1c264444710841709011a7e01e8301060e45744088d0885b3160c35f819d04a61a2406a83330d6a248c3fd869f1c2636640318417007a200c68487b301760b640408d7d0f3e355a401c19d04a61a2419986b51246035435f85830ff61a7c6cc803d1c5a0c041838803010220466cd93431aad200e0ce82530d120ccc35a892301aa1afc2c187fb0d3e366401e8e13096e105c20681931afa1f1c167946b1c421206a4488730f0e12023e3c3030602569a34fc7c722ba1a7a3fdc583033a094c06a83330d6a248c181830108c64ba432282d105aa0b3c30f861b17ee30a460f8c2d187e30f461d8207070a1d5c55447c7882e1f1c6d480632ada00f468e87b301760b640328d870f3e358a3e3c41709620cd41998329066e457438685d92ada34443e38ce68bb3132c0e790e68b071afc0ce868904a6160c3fd88111bfe176405d93a51005204622c81b50c9a1ad43548303299e36a467587b30176090c39f8d8b1ace35240d3872b06d606145e347fb9c2637e46ca957d299d160e35f819d04a61a2406a864d01121ae435a83030602107c26492e905260b54167864b0ff60f141e1858322251fee32686b50d520c0c180873f184a02046c58dd708ba1f6a383c4c900de2b3c31084528d7f0674129868901aa0c04ab58ad504be1afc38392e9059e08943c1c61b0c561912383c5d9036a340235fc19d0d1255ac56a825304be0354180843d096e17640da8d092afa00fca2a85d5044a34741678a3f28d6344467a8875264917666ff957d0bb11a7eab68d008bb355b467d4511a0663772240c08d06060c0432680970ca60a3c0c0869e860b1c346be425384a612041828d3723f63422240c19d0d120674ab582531b32094c69b8481097e564402d926c8903094c0ce86850d1255ac69b8dff1c4e46d46cc4253833a094c24080db2ad6090c3d981590c9a1ad435483010e7e14444288e0d1aa6363c395937e8a23056428885e11b1636a47ca845d141e4e12288c03f02b21174a2a4481833a094c0ac84810a22194443e8a0f220221048be877308ba33ea288c25302b2067418183010902178467d8e0d0086292c392872b1b2e375a240c159090206d4154ccdf00ba43d2129c159033a094c56a915d285633aa129c15921b206748ae812d0962337c02e84631a3a37ac3ca883d110202c49b181b30b76468c688412d82b20cd417b833700ea564466f8cd51a024d5401e933d112a294c20b937b08b6177c2ec883d046a094c10292dd042a22ec8df8015055204b4329870709ee1fea240ccfb15f2363a182c689033909fe158946a843300e422c8dd5264d06760ce848101ae) (q (ReplayFast.packedGroup 6 0x36c0d38fc7006e105422e805d17f23de46fa93e9117a02e4396d2b108551bde25380d113263ce401d87770102457496581a701764e947e3816f1ef202e420a845d095e1cb2367c4b3054a42fc002800115be09aa35fc4af2536018235cc4cf0fd605ba354c70906e91a7e11e826489bb130c26e8494817f02fc15944398c0211bc21c416ba6c206e42b280e902d61e522fdc457263a206a2efc4ff22c5160e23592288a4f123c29392548a4347f440d44eb98d2234c65e44e980ba4c8c4d0927e89cf164c26844e58b7631f2240c2a524924cfa236d4f90125119e02780a088bf0f9c5a74317862e014c9d4441b8d8613b4394441986be1b5c4a9916c860b109c18243fd8622295c5d543ad8aea16c21b9c6d7220505ce0b98378866f1b5c1af83208283050499b43058d960c442f588690fe90ae61d687c885532ec487786708357034443f405580aa025418082a9012a015404c82b919f621440d580db060a0c2c6c742b980aa025415c8d2f00ba06746ff84b30e1a35ccab69025247a55f43c38e0520f2408c41242b9812a01543868d730132064c06a82b919f6060c19b8dd703522b8a19bc09500aa0ae467d870d1ae640943c390770306026406a803b06d636fc89482930aca51ac7024305812a01543868d7306060c049f642b9812a01543868d7301320c0c18088510356069c0c28bb71b1d0aa62508d5284e7175437b4095812a056420a805501320c0401f819d1c4e301c6cc81f904e60aa468482b901020cdc6ab80590312357c04b8e130f0e018c3b280e906090cde1808c071b320c0c92995451af90bde22c91fe85b312dc4c342b9812a067471395ad01310aa6139809502b2067471380990602301c6cc827d01a21e940268d5715b235f41548c7901010aa618183010616306a139c19d012a056404c8e271a6e01741808c071b32090e25f926c812b02540cec099032654c20bac4bf130d02560ba819d010202643d98094833b05d432680550d721aa41818301033a06ac3048d990bc2090c6ab830b18ee0dac56c8d7c835755ac04c419d82ea02520bbc1f90bc2427c290909d10420e349b94175813205d406a81772ad602ec3d982432b3a064c1818d671b1635241b58185034e2f120bbc099036a05dcace8cea82ef02641398099036a05d422e803f0962105419a833306520cdc67a945504be1754a708d4f002e338c96395511a2255246734175813206d419a833305720aa406d956b02ea56746944175832606720b3c2a71a11025602a80991bfe06d4684405580aa02640c980d280ab026402a8ad5007202540d5816701261e3c443817519e636520bac0d505ed059e04c8055012a06ac01c817505b2024c3c7888701aa059c0bb82f780de13249748463214a113a0b3c0550f1e1dbc3c384ad082e07e4137876702ce0584031910c82ef026406a815903260bdc1808cd903f2024c3c787870ede473c137829307b20dac1b9946b1bbe385c206948b05e623bc20d841911ca092c1a283fd20da20542ef880e82eb0354181830702ea070c24281770196060414991f885b30354049878f0f0e1dbc84491cf052651ac9748d811af212bc20b845b0ece4bf42c989588357015401c809301aa06aa157d34522be493a0d5c30515aa36643c7876f29aa07e43c3805500724ba4709841700c61d9407492811aad0256386809900aa0c0418381ab15f255b404a9343055e116c6bc81831aa90abe0ac8301060e4d0c15790d91acd0abe0c18d231a9250848be907b1ab9025604c815900aa4d142ea8094835734dc6be8ad51b32015401c8301060e4d0c6ab8183247a03a4710856b01221e2c8969417035606a441c41ab86020c1c9a18d57093e1ad435480810616045427f873f0b0906761528b2281a70384069417586060c1c9c1405580aa4574684846b00aa457468480e100aa45740c984e91a11034e23584e880ab457402a8d0101a603546af92e900ae12c414988a919d5034e66f870d00ba015468084cf01a605d4a108c1082eb41e4ac540d3a84234442dd8d1c80ab034c02880550e1a339202ac0d300a205d466f806300aa338c02b8ceb006e12b420b80e902cb07e48e0845f0ed21e543ef80b102ca09ba0bac0d300a2116c00b84ad082e064c35a833506660ca419b80d52aa24b1c3a58ce71a2215943fe9395104e11bc99792fc81a705d456a8abb19d610740448a3b00b60cd41998329066e0c04183849f26861c346718ce701d200f4256841701a647020bac43d066a0cdc0ba80752b2105d621e8335066e01d466f806915aa33ac2568417083a0cd41998329066e28ec0458ce7007a116c096c4d508be20f2069c08902b2193435c86b50abe159468884cb19f102660698d89013237040ac864d025a34ac0418db700ae05d455d8cf082eb034c6c480991b820564326812d1a56020c6db81751b7a116c031819c825b05d405480991b8236f422d8063025905d604c8dc101a636240d58d2b02ea1174a188db6835702646e081590c9a034c6c480831abe015c6db417582ea02646e084b300ba33c490780b103661c346b49361104a371a0cec6cf049648aa0bac41f013237040698d89010e013c51d8d5f00b604b66958a0525b902660c9819d025a36dc22c80d31b1205d46e5809919e200fc0c9943b0e1a2c6c6958d691b5e3a5c0c38dc7170a) (ReplayFast.packedGroup 6 0x56c0c6814b06a60c94604418d8f521efc0c64269a6ca24d20c5c119172a2d5c0f48bd103c62fcc099818b025e0d8c17c83490206052c3d387a9146a0c3c9f3868d04d232e4166890a831704bc1d983a318f6322c1a4810302961e9c3d48801146a0dd2099c119172a2d5c0f18bf3025e32dc0f48bd106c633041888c7b063a0d541cf8c8b07b6056c0c58133020a32cc2a18cb086ab2d5c0f48bd1198204645ca81e317e604bc1888c7b29d20dca18ec383071e30fc64582df07c21042188c34902061b241cb8748859b104491983cf18d608cc4fd426985be30fa08cc1eb16ad01de65f8c9506a20c4463d839111461f5c03b8c3f07fe0e0c1348cc1072a0e245e88c8b02322754a6e81bd0d463024101877724b631aa134c35d07060d44971868f27a22f446048203070e1f0203bcc3f07fe0c746048cb7192a2e5465f831118f60e444538a75114a1ebc3b08351059a0fdc1aa8c6b00ee04bc5f9826919160e2434f8cc084d34fbc1d48cc1072a2f4203bc35114da052c01d86e500ee0bf417d82ff04d10b3620180a507a631ac1668b568d3f0d441fb835518d62d5c9f78c8b05f60e1c5e886e5025e076c5f943ff996e325465f831118f60e444538a750ec20d441ff83d1191630fc1d28064863b0c4463d831d064b085c61f431d862231ec1ad8cb7192a32fc1c888a714ea1d841a8832507060c74371855c864b0ffc19283d305761a7c6354391992a32dc3b093e0862332fc65b8c950ec249f465f8c95196e0c443b08351114e29d4972832507fe2fcc1e98c6b16ae0aec05f43118ec20d441c1839107260e1461f8bd11982322c9888bf324fa22744538a3514ea418c15d8b57197a026c3328291040607945ca83110b0232c23bec4b127291a3e1de8bbe87530ea40b94375861e1a3c1ba435586aa0aec15e8c3f16ae32541d78359250632e4360814d079e0f841f281eb19162fcc5ca82fb025e1df2485c63118111f063bb8c8b27de31aa23ec34d0b8a08d410386cd061a1fc43fa886f10d21f5c30885e70eee12dc33f94ab0ca5117e28b8588881707a40f1823e8317062c9e7409d813a102c22f83b5076e11f488e440b8816242c26e440b85d202741da83b703c6255c20587c12a02038a3e0c3e70dde064c9c687c092af0a14403c0dd0d151f0692180cc8317201c3e0818a92970d249eb418d831a00940c544dd813a0ed41db869b24121c6426e49419282252c103895689bb0ba4a8384dd0d16199c92882b289bf1a2c26f8642813b26a4388871b05d207a404e858a92734bac49c814a964f012c6fb409d813a199c14647f387161b1636281030fe64baa0a6c359075e104207dc14d01f52bf66498cbb071232224bbc78f0f0e1dbc8e28766912712644bb4691a3d20a7425f926684e31b2ca5885c50bce21a413845ed852a4604002800104d641cc84b45e98bd21a442f643dd87ba216a445c89311152be6379952095e7121423e84e28cdb0a043364aefa33e431c832918a95cb0a5c8ba45278e7a149a56fc2812aa5208e022842d28ee208a298c56f0e2a1632293d2e10a4e14c256cc04315ab12cc7ad4aa98a2e2fa252bd2ff22f927c62dd936284e713fc13948b5910245d2006d0790ece003493f4219890a5402012c183008206240c091fb116a009488d8ed8804b12644f8911b1a4e3494770850d0d621a9435b80930f1e283c6928d2708e2174c76d8653043219443928edd0baa0094a804a3ba3ea053c92049f18e7a54042428be909fe145c88d8edb264e115491d48b5a3f6113c0c1818901fa06046be94bf1afe020445a873d17d213fc28b8f9f27ba3e9c993845511c922d66bf8d7d1f6222d406a840d036a2a240f881351f3e055441c8a1d090a2b9a45acd7f1afa020c45a8f9e8a1b529ca54850d14e12566070912091df44fca5946bf8de61bc422546b9aabe2252227c183008206240c0844f0d7e23bc7c8845d0d723c2c76c46bf8312060c22786bf282e3e4235fc189089e010435f845d094a245e55f94248d7f15ac05c92a70d7d23be6b68d6f116b20e42b6856f0ba745dc9a2444f8306174c28b8be90e7a1c940c088390ad6113c0209491095e42bc7da47758a3a5682227c5d308aa116c2274523893e15b42b791770866148c012444f8306060441c84850ad615b428b8b51030216242f8844f1af235ec538444f8a2e2d442f885d5093e10d400b91430302113422786f30a761874a54844900aa359c0a289f08ba7060c020877508aa117422d8d731aee3e740499125107a22d42e98fa0916b15ac34945d3895e22d426b4025890a123c89f8613004a174a472c4a50e7a486ca53858b0c2612146d18025804a113a45ac5bb1f4922a66648ccb0eba327a449c893186e1d3c61a48938eae1d4c62c488b98ba30e43ae8c5a90a30d641b0822882c305843b3481f8726285240ac733050a2da2408cf552199203e399828116d11ce6246848b0e462954883874f0dae2932109c28322da45e41098a4c8e671ccc39c910684e31f7414b86e70ffa19fc277870b10620bf417d827090071b7418f47fb819e44e23e4c1b12a751f1e38a90da8f67011439e922d0cd506f608c93a2815f0f6c45a81bd015e201a3bbc233057a095a372c6e50eee27ec44d86fc8eef093c9f18402818b0354a9481c30046031237bd52f0dee3b9c259915d156e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c4db400b825601141ae801f0062107c1688325014a0d947f0917d0f1e1e2c62887cf117e4c9c12880c306fa13fc0a2800b04120c2408381251ed50d96168812b06ba107c628922502560c9490980a4864b0234095805f06ba107420f832485a304ac046805f06ba107420f82d1064b0354628888285a30b4409580450126449441e841f06ba04ac628877285a30294095804506ba00c420f8e311c5a3c8c041809318a21dac3c785d50ede203c0328727294504ae1ae841d208604ac756841d083e562481e412b825602941ae841d2086107c81e805f019e3c54166c45b165904ae20f841d207a0d74821805f01b603547568f1508b604ac5d78fda8257080c1ae841d2086107c81e805f08b6036c756803901aa3c5415d82cc80bf0d7420e805f208604ac1e7956d1d590b367078e0b017b1e247cb405f80be04ac05e80a5091a11ec00f82d1021a0b343d288cf1caa3a24025832506ca10aa192c0bd014a0154166868500be04ac168810d003e1e9427f8d21091a122c23d8423005a120c91185f9223e1612166c01f1fe602f4052805f02560b4408680551d82107c052810d1d6a39540348d210066007c01f88f506ca10ac568842d059a3a242ea870304be08a4883832511a90d9620f8eb50916120c62185fb1d7d0b3605285e11d12097c46a85d7083e0b341d48910859b346c68f84930ffe227420d82cc864b1b8c36b88f912221ffc96e42d180be04ac05e80a506ba11ec20e8033003e009c241841f258e42ac888829307220d9416782d101460c94113862b11e90c9619281b50fb63a221b2c391004e120c8558293017a029406381c900be04ac02a836507aa0f6c71f87db1b550f6e013848321560aac211841f0c320fbc8bd905f2a210f56013848321560aac211841f0c3200cc00f825f25a608a431f835f22f50d961c880bd00aa029423d8423083a0d94304887f07aa34840da8e3e87ab009c24180c704be42ac15581c907de45ec20782ef04420f4e0a78e2486cb009c24190ab0556031c0e483ef0d421b84369917b20be103c0a7836487230d7405e80a5004e107c96391110906031c0e181c900be04ac02a848d08f6007c3d288cf07220f4c02583d50baa208c2168e791d6a3afc810881a87ab1a14013848321560aac211841f0c32123423d866f05924b4c31f870122f50f4e7f08f411f063a247f58041060f009433d405f86ba02f405283cf1d7606d482d805500be1cc420f848b08f631444af405f86ba38c4245847b0846441c02f8962856b122c18340bd86ba007c05e82b51fe63aea1e7c01f1fe50ad605e801f083e0ad47f98eb4856b0f3c01f812b11ea104c2568063121a260444a937b14a637dc31a883b107e210c12a86e90b8a1b2c4889089117e2dec37c92fd26822274098841b26360ad21e7c0bd083a007c7f98eac874707e4128909082570d7420e841f074502f61ae841d083e04ac05e83a398a2116c81e40bd8256107420f839107463d9405e8f6a874704ac47a83a3120a243431a86210c72244448488d527ca1b042e282511136228c437886926d21ae42f543a391ea18ac4864391803e00c43b1412b86ba1074019801f004e00c420f9043209e314490988f51fce0e441d183cf025643421e7c24b034904ae07e88c70842107c46a82550752244437e88a50f5e217c9ec814b0b8223f409585910a7d0ea631a890c874723d41c888c7083e0d74827841d2086122c23d8033003e009c0188f7102922afc86887810b861de442e824b155a1bf4488854d0c5e161c114933b06e50e4620f835d209e018c20e9043008a122c23d814522b10d7623d8483118a0e441ae841f01ae038406e80a5074600fc75a845900c639548f4829d0f2e0b3423888bf22ad0e8e238835d0722035c07080a5008a107c1d4806308b20e8c3c0882722a90ea65be8f1c8747122c23d8abe8723107423d84832a3a11c405293c309c63c5406e92271d590d761d1835d072200fc27f847b0906107c23893c309c6037475a8e5508b21484215439186ba11ec20e84831d5a0374462435d89fe007c0188763079e01941c883a3083a107c81e835d08f622dc3c3907907510e46018801f0ec60f3c032835d2a3a0e44052435d83020d721e7c48b084610840d495010e7a0f3c1e980a500aa06d471f8a7087a7122c0d49501079e108c210841f07a629c49ee8e1e87a7122c0d49501079e31fc6b1802507210f3e211841d084238347088a70875311c49e190691e290e8ea8e80a4872311ec20f896f25f2115422c8787278647f478e437588b225ba1aec031091606240c3835d02fa520c23d801f2a021c5c2c386db220e1d8c6b2435d803e00c43b18f3486ab2544511838f14a10c9676090491696416a116c49f0a2e08b218eca9d14220e345134307894a1cc42c5411d8b0a04742c540f9860e03e4301430f895e4c9217cc017003614d427e848508990b3672a8eb50c4a4c1a134c6ed0aa906ee6298c570eaa31220c6c711226d062e501875d13fd04ce09783d513f5046608c8b9506c62d5c0f481e30266062c1c1818d28c6322a0c6c38317e604bc5e8836705f60e2c1ed815b18f630fc876868f05be03f49f58c0924660d4c635814b04661e9c3e183df03760a546b5418b826604645ca8b5703c62fcc09781e917a2062c63d90ed27a603f41348c8b27d6) (ReplayFast.packedGroup 6 0x2ae433289dc8e932b0433289e487e70fcc49546f980be002c1c88403080b1014209cac50ec22a72202c6f90015100e00583cf94a20c7652681618eb62902051c05f0086002c20e8161063a028c1c8818b06aa0ea21c8c48d08f618dc318866a86ab009c24180cf2155084e20e8027090629444f783a92156026c1aa83910426282a1d4c2a5052e3bd2051c04302c2028c076881886c3295431186771489028e0b0800b0086017c18e847b003e0d841d480a303b6029a1d4c0430016123423d8423083a00b4241866507521d241e743a9883a3fbc20e89fd052a24340678f0086c31014245841d004e120c018817f019a0d8433283a91fde3c047c8829513d625b40ad8949013623821d4c031091605fc1e7841d07f63e1c1b58a2a86c310744d989bd02563fbc14a8f00863b0a1c39789c113ba1d844e6416180be010c005848d091611ec20e841f0bfa098418e836102c21a0c3358819219a100c52483eb08260fec8d58ffb1d1a3bd47a284b7230505862fe826106c20964005848d091611ec013848300620ea4335863702c203340b988a106f10ea6181848d08f6108c016848310320cf49104361891a11ec019801f0506029ca16822b262251ba18ec2610bfa017c021800b0066007c18e8361050608ac36e90c1063d0d8618e826104b217f4326848d08f60d8433783a908061ddc52447859dea3e1c152836b13d51dde246847b08461074016848308261d261fd8db70d3f36ec91044139fde4a8c7804403804e120c70443a9883a009c24187090eee033450e88af1b76376c1fd83a886c3098412c85fd0066007c0c986830cca08ac36e831f01fa0d8407188da86c310740138483083e033450e8dfb19fa2304701431d84c209642fe848d08f6107420f942d0cd6064c34186390c6e03245ad8161004e120c066841d115e28741aa83fb1b750586071840280bf010c005848d091611ec20e8421083e1a7c1b0805f076605842089233067a0ccc1f383e10dca1c8c481866b0d0618e431b831d01da50b410b80e316b6244c475838d11cd058634f805f07660fd4021848b083a104c018841f05020ed41d0817d0e923eec7e98f7b0f0a0a5c25b82bf13d625240b087e68e9300c434f805f07660e8424583b502fa010c20e841f0e923fec7c381f90f0a1e243728ef48f1312dc03482a523aa27ac0ad89488f0b0f8c891474987ea4e4c14b8af08767123423d86710c5a2da202fc69f06c2010c20e8033003e017c20883b907660edc64189d903261984399822b1b76364ca178cfc8e5f123423d86370c6219ba02fc0430846009c241841f06720f8c1f383e5019a1cbc30c89d90cd21d2402f87850c7648ec3bb47858c7a11c43bbc0e312191d26021836106720992397c6650c46274c4f2867713651c260ac8dfe8d3f1a7c4d186fd8cca262234fc00b13561a7c4d3875b13351a7e02189a313561934246847b0c3e18a41b1899f0ce626742e286c70bca21a445886fd2466249434f46fd87060e844c887090e5d1be63ae875f15311b9601384832156078c06646e19406281c3a789fe8d730fc4891469f931a19dc4d7468f865a42da346c41d07f60e4c7dd8aa7040e26aa33dc6ef0e22441a2fdc1e90795100e48989110eba23c218eca6514d21d3c537418b831627ba111c6310445032651b8a650eba29a2021c48d0d0a513c342800b00861bb437780bd95822ae43aa8a948087010c342848d08f6233c005841d017a09f474c85fb01920b7c48640c9957a1134524916d103d02f634289d88087100c021841d083e11ec34282bb16b6032453040438576100c02a8685091a11ec4678043092619c4335841d05763f546c88d8d083e3f4c005831d1dd200e422d80bc863b107420f8fd3063a113422d916d0c5e28345348393146d124e246847b09251896245847b0aa21612226cabd15721d74524431d804e120c16582df21550ad62268a9480870aec20180550d0a123423d88cf001610842fd866b0bf2240c15a85d5063a107423d8423003e00c43b194a7032a010c7cf8f5f06d60c2c1918a088087010c20e841f08b6291c7ae431d8732068c1918a610c5e0c74226cabd0eb62ae21ccc48b0d350ad61cc818105690e661cc880b0f1e55321ccc00b0d0a45e42268367008610740138399061653a415a81952196025c9c0878f2b023b2a2fdc48308f60aec02a8423091a00b491045c395821d5c55c452194221d6450f4493884600b42419220889b2b043a98abc883701e449d44038d0a0f6a1ffc29d20d50fde34183db890650e21eac6dd04510f3e3f783a9944625441aa838b177e282a1c8c48b006225441cb881114a10d7692c8a38825727041c289b680bf123423d85fd2579002e02f800b019e107c1ae812b18a20ea478e8f23007e12b42458dcf1bed002e20f835d0256002c62883a9072202942098ebb1d6a395425680830c9a00fc1e7820309aa37dc4c0883d1082221c13843cf8256002c20f835d007e0e4475d8eb5014a50d474443a981520e44052812b00be0d7414e803f025247a407184e920f2092c41d87731fce0ea434582b313f90ea6019801f0bfa1e121c8c00b0256017c1ae841f01b6035475d8eb518a22b8472a432587be1f4c12b400b82560d7420f800b01520c94628810c86cb003c1044325811a002c054805f06ba038a168c921128a)) (q (ReplayFast.packedGroup 6 0x44144204213829a064c0518043083a1bb41b182130cca1ccc1aad2330dca08861d489b284270534376819304261bfc8834213829a028c314848d08f619cc021848b083a009c11083a10e460274a8392c705660ea4470414d8c9a123423d841d0906053433582130c5e0d5491d870886ab123423d814d0cd617e410980a30dda19c40218423220e08841da94a684430d8c246848b124a2cf42084213829a058615a800a829b27640518043083a0edc0a6836324661b941d489fc829b010c05183b70d1e017c12586690846107c30c863e8147028c52480a3029a293400582130cca05820a6c14d04260a041c180a300be1934005841f0dda08840c986650cc61a0c31a861f14a2290c51b8a450b8a0d5436385e5141621941d283bb0e7221bc4008a2312a24da4354843f12e216bc51e4355883a107c10382a39fa6116c7ea422181462922109c0a313810536051814d138105ce019801f20590536021814d02e60a1a0c5c505149905ce101864d014605cc1108a430bd221ac425818b0dae0dcc20080fd0a0e28e20c5c18b0146100a0c5c0a30d7105ce02f824b047a05340218286829b028c52480a300be010c0058173029a282a0bfc2a3010105ce3318a430cca2944141841d0906081c7e38213071a0e5c1598a2312a2532c04d817300d905360518665050605fa05fc0a300be010c005848d08f6107405f818b0cd61a0c7fe8361040605345218207141611f40bfd16d0805053620e8043091a02fc23d818b0cd61a0c7fe800b08fa0d8420e8043091a02fc23d818b0cd61a0c7fe848b00623fbc29685531d1a05341f183e507c20d540bf414d817e062c5b48043083a123423d866b0d063ff41b0805f0a5a154c746814d08220cb41588355075227e410389e68aa7107420f894d1ff50d8620e8043091a02fc23d818b0cd61a0c7fe8b6900be092c019801f004e120c7dd8281285a08a4746836110a20534296923307ca033477a83a92b450d86021841d017e11ec0c5848d1f7650b47468b6905023fbc33586831ffa107c7fd80a314a20d848bc8a23071e225a1b0c41d0086002c05f818b16d20a04051805f0496007c01982291b7636dc016848306c229541b9874322123ffa0c5c41d008636ec6db849282ff05fc3c240bf817e198433489d8817f02fc021852c817f02fc0c586631389062e53080bf801618bc31582b48147010c00583f5014602fc0c580c90a5b107424184550a5a48ec7fe452d883a107c22d8ffa81930324226862f14c1032631586290191062e20e841f008602fc7fd80a3091a11ec33586831ffa062ca1695891d19062e20e80bf0086002c051848d08f619ac3418ffd08fa3fbc02f824b0d1a062c296916d153a002c3ae83890f4a45e4517452d8016286c3a98389143e45e4504418b8ebe062c8b68a1a88fb107420f8ffb096e36ec6db8815101e3a347dd8a570b7651747ff43f9883629a205fc0a3001602fc1fc8acb0eb22a721fcc75f0ea62a8205fc0a3001602fc1a6cabd05f71d7c54a40bf8e82017c00583fb057a028c1fa8043083a107c34183b30c6a187c3148b6905f61d7c501891314d22ac4553920908fa1a8c50d835f16b60a041dd80bf13860c8217dc0a3153a017c05183b30c52187c00583f9057a0d34021864d0066007c013803113ee43445488a8d24121ba411a86c70b8a1c0c38e85e5144e219417d886f13f622349b4852d150602fc2a58979025e24ba1d9c4050015062e3af87611589028e02f804300161074051818b06021b741d98553220e1c443a445539b760fec6ed43b386020fd4125841d077a1ccc19e83411b760ac4447418b80be092c021823d031610741d987331b7609446c9418b80be092c11e8043001610742e183910086002c246847b08461074016848307f61a7a051c6ed091a11ec211802d0906028c180922081471b44376805f0496010c326800b083a007c01880a3047a062c2a98471024a1c24399910707221c441fd85211e8a0c2c7dd43b39b6e09446c743919fde09447e3423d8066007c2fe82288317193420e84830765028e326841d09061be202fc0430016028c1c8805f047a062a37cc54d076748ec38486f8847b1bb438086d1083a0ecc31b872f047a170c88387110d4f2b043ac8a948b8736dc1fd8dd6847b08f414082648767266c3ac92e7135d062e1c880a325ce0ecc02f839101461934005848b08f6108c0168483083e062c0c990610b86269c557863914ca172420e841f0de637ec21f8a868b870d443ab8aab156a1b042e286a70bc9062e246847b0cde062c55c43b380be0e4400586610b860e44051864d083a108437783f10e224a741d9890280bf017c4e0805f07221ae63328a4887674c5c384439180be002c37e839107660f3a0b0c16114a10ece00586fd07220ecc35c818b0f4b2b243a98ac48d73010c05186b90dfb017c00587a51329028e02f800b0146265437e87a593561d7c4cd46fd8146268c05186fc8f13269c3b0899a8df31bb42494361949a295459b8a4883171d743ab8acb0cca2b02051c05f0016028c1b089ef0df20e440c546f980161be450386ef0e661dde199892a8df31d5c4fe863713fd0d86051805f0086002c20e86f90eee0d843768733052e36da3bbc043083a009c24186ef07e61ccc0668db7052a34ba1b0c74906c229223a4c7490eae) (q (ReplayFast.packedGroup 6 0x514c34483a8868f273416e868a861b0c34550875715310c363b087591591062e07680430016062c1868341031a0d1431b899b0eb226ba1a2c0430682063407686a700150d060d480be861b062c36880bf015e175407680430016107418686b51b1e1cfc1e08c20861b1b443768423083a10845389107031a1c5c29082071f8e0e1451387591465062e05780ed0016062c50d83450d9a0e7c4d58207157a187c55882350b8a17ac436877b0fb20c341fd8256831703b4005818b05f6002c021841d013e1cac05780bf068226dc1d088e68683107410381a91f8d062e076800b0ebe2a54076800b0ebe18dc4cd40af81da010c005818b0846107405790d3063b2a343b08aa4815f108c21086ed06822a343ac8aa3015e2aaa0c5c0ed0016062c553875f1519062e05f80a30086002c1a0844d0316086e4ee83a11221062e005804301da0d0405f875d075e2782076c043091611ec211841d031603b430486d90dbe1612076c18b0146002c52183fd04362944520831d132a18dc526875514aa270416e80ed12550c760518a430436294420e83fd0326062c05f842308420c741e083b514e230846c9431d814602fc10d8a510b0228e43658a4103160c74505820707aa0d1c52643d5883a062c051821b14a202fc520831d1416081c7e380430da21cfc38b8a230256107400f828f0d2a026c93d431d8146010c00586dd22da1cfc52687110eaa295210dc0a300160c740518043083a0ff404f800b0e56062c05f821b0c6e265210dc1a9083a3f1c8b682071415062e1fe80bf0316086c1c180a314860ed450586cd07c60f5452643b58776270210dc0a30016086c52883b506390f8e52182030066007c505822926e2188c3fa8a4510d217142f543b584360ff40c5848b08f600cc00f85850daa10041da421b831602fc0518581148228e410d8a48868f0874975421b8146290c36582030086002c10d8a4d0eaa295410e871125d61cfc36e8a0a8437290c36582030066007c31b861f045229141b985c501fa17ac90085068317028c021800b0316086c36c873f14821c4452a8755149218a4526421b814629240518a51001618a418e418b840602fc051838307c60f041dd821b14a2282c4ca86c9068e0c3451a889d07fa0f540c543fd814629221f1c0a313810f56019801f0c5218dc99d43b58c6e08a21d7c00b0146113402189130743026c8754341884610741a0435586aa18a455e43558066007c1aa8229073f18dc55e43558776085c9c889ab157a18d41fc43418da6182205fc0a312a2002c05f89610ec2255205fc0a312a20e64021800b0846108437689550eb225744b280af832629c40c640a3817e002c05783550682028c54a8ac10b021d4455e40a3815e0774245848306aa0d042db81e7014602fc20e81a306e62a544bf893314ee285456081070b3a3d821aac0bf015e079c0ee800b056a068c2c090ed12fe24cc55c8a77142a04bc1a5810712710d0623d8483015e0774051804309160634a8385b302b7150c2c240af817e243405780a3017e010c005848b083a007c01881e303d646ac090811f246e0c045338a9512ba28ac4bf815b1f4635dc7c891070e562af4388840115821d5455c40af814602fc021848b08f60e6487685870db61cfc38187110e2e0d040f181eb152a257450a8ac1145625fc499838b02b604bc2ce80ae868300c424583990146010c23d85870db61cfc38b817d017e120c20e943921da007c7f9895d142a28ac1c58f510102113c74c40a3817e028c4ec42a38066007c36c83d482bb11c40ae422188f6007c05082df014d084e211842114e102fe021847b0906084c31a80bf05c20884271868a8443088405f82e10086201a110c0bf0086084c170828d006618a400f863721c902fe10986370c5218d43768033003e19d4110841905461a244c489c5184202fa151c2130dda08841b1841d06a908860c9847b0846236c0f4850c8427064c10982210016108c21089dd139a1d543ad89e513c21bbc53842218426002c11086e507c6277415189cc8443084c11082e911b50a8e3aa875b13ca24ac4f042218d1e5014109841d0441084e021801f05c2028c109828d01ba3fca109c2e100861a2a0b9c7111279053609783fc81470ed424583b70d35017e61089888087010c02f82b300be05cc109804300161074151405f80be05cc10980a30016108c210814d07422da42fc88f7074905361a0805f02e6084c0a680a300160e7c1d2c3a5075e2a843a78a9c875f1d543ad8aca874b2b14564875115310e7e372848b005a009ca8392c709ba17ea1a0c05f02e6084c0a681930146010c005848d091611ec21083af073e0ec45b483a508061b94158834112061c8c88e95068807107415982a38752280c4ff875b13ed017e0b982130146010c005841d00be0d64208923307ce1b941d486e080bf028c0b9814d0326017c15183a5891a122c210833d07ce0f84391890285470a8c0a6805f0cc6010c051868f083a0adc11042a38086028c3478402817f107420f82a280bf017c125823d029a108c20f804301461a3c30c817304261a0c05f800b0c8611541d28403aa361b921d2c41d083e0acc1d489f913ce280c4ff82070eb63f4c7ea8ee900d236820b9c14d0326028c02f824b091611ec20e802d09061994330817327a630846c985c886c3) (ReplayFast.packedGroup 6 0x47c23d801f014212342118033005a009c241803121a2050c19e833324420a3446d414385ca056c0a188f90db6047c005841106520d8c33d89110eaa2462172c3bf02b5047e15d815b008602541fc86db0cf624644808483121a0b9417082bb008602540ad83f90db619ec005801f07ae108c019842100621d5448886ed0c5215442a186750d760eb49e9805f023e231c1dd88e7119a040c79f43fd8da219ea1fcc14311f10f8e36d867a87af056c0a1858111f10f5686e88608287056c48a8142877f0edc46d414389fe2464480804300161d54488890d0c5218d40a143bb877e0eea1e7c3cf0b3a259a1e7c5910b320ec44cb43bf8b2216641d888fc8777167446843b588461084180957087670a5c1528ef88763108420f813f0a7d0da61b485e6817f02fc0048a50843b002410e8aca875f166c545430d8ada0c321d2c48f1aa10e8601f8b3287330a143e442d9882e0b621c6c04508590d562f99234869b18042854245848a173a1a3c4991bc10d1606e93f0823b01cc9bc40098e4a0472000c00100110d0602083d6862312eca73430d8d66558a17dc0411b350b5623f8df0856b12b48a9424989764c6a110c70d0f59056e08e89128287241447a842711f102be0578a72823b02fc08e82b51492122c23d85850aa215344948637146e01e44ca411d856a087424584210906107c08e833b06660f9c1f283e105f6101c5508a33130a16dc36b853f143e2a2c1c69030823b047415a83630822122c23d81a90b15047608e81a70441047610e81431582010c15d8095081a102415a83630dda248c3a686a305aa417c4d6815b061a0d8c245847b0066007c01382cb051e092430e811d04510c36246847b0066009c338866b0596187412442d58916120c0e5c1cb0a71047608e831e82b70ad410e848b090627941cc81dd02b6150c2d9950682b7122c23d85848287010c15d809508120ad41b186ed091611ec019802700620b5417283410732077430f82490686056c0a142b580160c343ad80bf1482002c186875b0066007c0138031074a0ad4868809d13990c3610e80bf149a2b241f3831106b20c3420883b107310c3605f8a4d00160c3415a4311943202fc5268311072e0d1a188c0bf149a28641888345126e252c081834792c207a44884345817e29341a0c48b08f6211a188c0bf149a087456483e7091600c43f88801062224dc0f081e7130605e44b086a90ff228ba188c21d1592107c188812f0262260c2d78a86862302fc5268a19122207a41888960843b002c3a0821d07490c36174891085f71234245833d07c21a6210ec00b043a2af43a88a94843b18d4314821d154e010c534842714f618dc2a883f913550876314800b0ea22a3431a800b0ea2087452c8a730aa224bc31b822380f2266a10ec00b0ea2010c2138a58817f002c202800b017e18a41a640bf80160d3405f8aa7008618dc31a89ab14d2109c53d85510835086e5378aab084e29fa05fc3b300161d7c1a686371336002c1a6863514b202fc0c5c55100f224ba0bec9d1084e271a093c97b084e25ca05fc04300160d345398629015f109c54640a39546109c53b4043815e06041cc8127043a086c05f86ed015e060405180430016122c23d8423083a00cc00f842100621b440c5910714e21c5c0be8223014e028415186370c520b8c56642a38d4e29220c5c1930d4e062a111c223004a3a640c28e6e84473d4479781871cb9049e10e80bf015e060400f8031024d087610e80bf0dae0c0437680af0302122c23d8423084229c42008586824f4f6c093421b843a02fc0578181091611ec20e801f0da219ec180819314fa354c2c385510435087605781810731086e50a8103126503261868fa8817f028c00580bf079e002c20280bf817e0322076c6ef0e22064c88340bf81da002c05180af031602fc52a87551481062e0c98a48817f1c443778181091611ec05f40ed8016108c3b080ed061a2a54377871103262132076c0af0302195a064c0af0146002c5268181091611ec1868a990dde1c441a38193017f441c36d8586815f010c005848b084600cc00f8421017e03b405780c9031610142c0830d0dde1c4410e8a99068e064c5389107127a0a8c115825f0435087600580bf01da02bc0648405061a1c4437785810406108c21083510ec22a5453981930d8629c449e831d043a1bea10dd2ef0519062e021800b019202fc076821b0809032601980af0316007c0648341017e18a4111822881930d040768043001603240c686a68193062c05780a3001600cc00f82fb0452189449989a300f2032217dc341091611ec08e837283170d0405f818b0447068c1b9418b801618dc0768345015e02fc0c582fb06a9062e019801f044608aa057c0bf015e062c8b681af066d062e05780ed017e010c005818b0eba104c10dc00b077e0e820c5c0af01da02fc021800b0436062c1d0c6dd13be0c3210dc3bb13b9062e00580430146113410d80be815f03b4005818b080a062c076800b015e0e7e54a83478ec22ae2057c00b01da062c05f830d0dde16040578043084610840c98a71068e1d8450c839f040e1e244ee82dd034e0a421cfc30d08f610747e38385145e4b6c83343478326002c18686ef0e22441c35e92e714222a644fb83471336081c15e8862868f010c1a392e713ee1074013892b21de)))) (q (q (ReplayFast.packedGroup 6 0x4dec2e286cb107e08d445f80ef06a60e820ccc5570c6a15620c6d12922761c9a0c5c03d2869060e122863e82fb12b422d947d130237dc529883b107e1b2c2e29089117e179ca4683a110ca04c41ea416580ba12cc41d883f20f222fc05980b126463c140b0c2a1053e04bc44f415b852e4e720a1c227044a080437186ba826752b4160412b896a105c092c29710ae45d208fc33b0a7d045e1aa828682230bf417f876481e70e0c1bf8bac81931b8c1ad8320817f07e484f882110361dbc3b382410ec902f625180bd0972018c20b803b01d205948e98fc0817b40ac7a540af807e10c2051cfff01063bea050c45908ba4012001c1170006044204ec1990ae203cc7aa940281372cfc571838b166102560c18801279d017e1a7813314bd010e22d907480670104018c025012d00b63798268801300240214027895a556c269401f807e087a005c03f1bed002605f802d001611c4004400b812a00b4013848b084600cc00f842109061bb4368800b06c6017c04d819305d218dc3148a71043a07a420880310b62224c1f280dd03d60a34114816105a2028c79f409b87b600b202fc48304a619ea005c02d0906002c17294388017002c151805f0dda028202fc095001602740c6809b005a1c9401382a308e218dc31482df015e050c214803101ba0a3402f8125149605ba018c01f00621d8c1b9405f8066007c114828d00be049473e40af805a02540c6800b08e20b7c15186290c6e266c0c580ae813b00b42419466812b0fdc016c09d012a00b4064800a81370c0c38b809a805b00b40f480268147080c05193d300bd029e85d842a805b0274013802d08f6007c05380db012a195c2a6800b017a18e4315811e805b00b432b412786620cf4208402d812a0274013848d091611ec2118033003e00b424180310ec615342a085b1024e078c8768161001602f40c986390c560ba411491710cca488402f8da4824f02540be40c9854618d4064411f8cca188426f409b8dda1b448834095812a026c4ec40a388461074869409b812a1bbc38880a3013a009c245847b032618e431583e328d2017c08f91790b0e07a404d8125825626f204dc181083e3f2404082b5034e39f204ac0950dde1c44051809d004e00cc00f809b0c7218ac17182290512047e37780a18326084a04dc095013a026c0c683c10a9a195a04dc91506390256377848d08f6108c016848301360aec04a922081370274246847b013618cc31c866f01421bbc24940a18496193420f8329066a0564709826505060694684409b823e02742a7864d07c6056420f8e130dde1c44051823d0142025421184210db623dc01381250a9a484c128805f1a1226444c7891d134e026c1a487f31281047e04e848b0906047c2a490ef07e616ca092c3cf0cd202541288988823f193437787110146007c0188125023e0f3c33481591aae271c4db81071241047e377864d091a11ec211802d0906047c0ac9220823f1bbc38880a3023e017c3328031003e04942468423005a120c911873d06520ccc04a8d5700160204208830b07f6282a08fc6ef0e22028c11e864d091a11ec211802d09064884050c1591b3102761ae80090da21bb404e9107083e0b7c1a58c51004e056c19780a10546078c0b085430cad028616f841f065e31441a58009004e18dc31480a103c605842a181270436167405740a1814207bc2a581608143009c0ef83b10142088c49740a18142047c3ac8079127d056e00482df004e122c24183ad0b6e150c0f182a30c52056a04ec2df083e02721aec009017e1b443bb867a8697002405f86d105be009c20f81e900160d2c31482a3013a19ea1a5c00b004e076c0f48009017e1b4416f848b0906107c04e867b0b6e0cbc0b0854302b702bc0ad835c817f02fc245802703d21a6a197c45d08b2412a0adc75904350026004817d004e07ac57c855b02b6002400580bd043b009c24584230842120c20f819305d229c40f185b70a7e0cbc19d841082fb0324005416182c22a841d7898482c305844bc859912e905862ce85a51505056e004821c813b11745fe4009801202740b040a3884610841dd409d813a002416f815b07c6028a0adc09505760ccc19480090016056c20883b713b1027600486ef004e027438883cf076a0ca41998095057605f450a834b07ae292420881eb07720e0c49986c512b90f5e00483f5063b056c005417d80122ae204ec16100130c740be8193079e009c04e800913c105f618e8009004e02744f08027063a02740c982df07c605f21dfd4ef25190c760c9831d079e02fa18ec31d05be064c5218427077e28e218ec19305be002c202867b07c61b6418e842714e61d8453c43cf8db219ea1dfc3e3017d0b960c983ce85bf29840c982df077e0b941e7c3fd017d0b9616f8a3714b20b9453243bf946e2964537875900150b7e01383bf05be07ac53081930cf61b6c368855c85bf0b7c1df8a5914de2984005875514ca0d8c30f83cf076e27121e7ca5d14de48cc1e742df85be009a1e7c67713e50efe0048a6885bf0b7c4e243bb86021b7435d439f8dda54f2172c7610015050e52187591555009e013800a81db0dac7c44027804e03b447881431201056e1cf8a4881db056c3688901004e23c40ad8759121a03b448c41438ec2244208fca3d0b322952050c3cf135d009e172815b07ae) (q (ReplayFast.packedGroup 6 0x2fc9d283f90aca101eacb9424817f3b2c05f8ec4880b3b1c8f780831e890d260d38129094e03c4256834927322adc06d915d191e00dc1d183f9223a37d43928a6287f33d8405c81771e7d0e8e03484ad082e46821a4c069034e04a402184a701e2105c3b993e9107a3d2c45d8a2d2239087e866911c8253498409481a70086129c0788203191e491c7a6818da00200ec10041298086133c094822302c6063410f81ff0086105c3fd82e99dea3b94031823b842a1dca10fc0e90086087c7e1900103f208ec8f292b12025087e03480e9034e010c20b873d22d651741428037043e3ffc7e081f90e0a22aa10fc06901d2105c9058795047610847dd418d8086088c0b180f1031a3d3410f87fb1d8d088e9cc8a12843f010c0788f4d02c651741748c431e9504a610f812883ff07fc77e421f843e06141c181a706920e8c06d836b04450e8e021843f1dca4e947e04349830a159407484ad082e479a10fc1850706069c02184a706d6087c06d822395ae0de498790ca843f0dac0c280e90d3a02a41c1843f1f82447486682b3142d04a602180f1043e088c09493a51d8e4b2c769422381e2010c202818c843f03c4021818d01e2010c01f84ad043e101c094421f80d2104a0c6cf6325963d12094cf4b25963dca080c0f10835010e9308043020204a402793a1157610f47fa821f1db104a6031864d0576133c21180832b3e10a2080c04301e204442018101009e2aec7fa8eca820312b426a883f117e100c20e40438252010c2128349034e0634021c1290576133c0218fa3010640747704043834e491c09484ad04462aec9d287fb006e10640218f7b1efe3e0ca40829728b5010e02182510f021f2c45e83f9074607e4080842a8833069c923812901e2062c7954223834e491c094841f00763fd4a1a8ed4831b16e48e8866908bd04a693081a70252013c9d09247157605bc0c68f1320d241cc20c418d8446069c0949247274205bc0c2820301d2105c188835c8253088c07482bb099e06340948abb010600dc1d18fd8872306145714129831a088c074839102523c4a1c8c04907463fd4778418d84460e449d287fb08f60fe47eb8fc70d2a15940c2818c88f712b420b8e0708f511b60c283108723088c07484ad082e0e442368ee908f7520441d951906b911b602383a28723088c07482bb082e01a414a9069203a1e543cb87dd117e20a456e8421007601fc3938da120d60e442cc82e51fad088e0d380f10446013c9238abb0835088e15d80f1099e107c11180831ec5088e20f80f1095a1fec0c58f3b1e72088c393441f81e212b47fa841f117e421a088c03b00c612b420b8895257620f441d883f14a64d542b285690ace22ec8448111117e1ba42e2865325fa01f4363908c889f0dac814946a889b033c85e443f8076018c074841703f20e8c3b681630ede0dac137442983163b52211c18b1ef510860239278883f010c762441d80863cea20dcff51da50d2e3b882d885c7061407481f906d61da43db9128847703a401f869d188606e49a88105047503c621e82e308aa06b4253804d046e146c0a987630aae03d407842e38cba0d2c17143d587aa058a209c41727d10f8e25094e9077a0ff2171c3e3013a013407e8ab71f1a0b8c0268abb07c6027455b8efd00c612b420b803f250a404c0dc9361188637649a3879526a210b41a987630d9633dc95943e3869605645968413013a013455d8f131a86467c2ea8aef05763bc41f182510f021f2c1058309094110663938fa2882703f420144079bca13fc6fb4405895a159452d9480880700fc03184ad112a4dec6fb8981107620fc12a86cb211222fc97e94f5268110067c98652813b06b4026924722d602742538abb07fb08dc80f89992a150fe601d81f900860944848878101d21f2ca818f9087ef549494c412982523f621f1cefd00863bc21bfc37f1ddd0f6e2ba827c87af03943b441838d0a060a1d6c4cb07590f5610d80a4879f0a5ca6187fc875f0ebc74343c19cd64d9472c43bb89023a121dcd4171d190ed672983b1a82e392a1d6c56b152e12941d643afa82e39fa1d6c27d05fb129417f82fc86ff05dc05c435d807e05f21add01d095a115c3b98841110e1b9ca67803f23b2084a1a5c895107a22ec28d94f70abe47721a4d2611f450cee256845700962602194c56b099609f2192c75316e90c760ad8ffe861b011c3cf4303911245d217fc73719990bf6186918c85d31cf4142916b036200dc45542e5894e1cf40d8911c85c73d349499000842701a43b9883b25ba41e4109928a85bf536426b4143893e09dc8d786050a261474339873102850026004853085a3002447742b580121f1a09cc009027105060048140854700242f742a18012438214fc0090e2909f60048494806b002401a4269850238f2132c83d04a744943ee846c849b012c05f42459bba293c329424186d615940dc92390f2a1ed43ee824d02e106f6191916d037a14642ae423d945a162a106c0130fa2083211cc36b01d2539211ac7b91c55088ea369480843f0a5c3b98f59107a22ec3ee91190ca5087623982d884371cacab74215807a20f441d883f117a22fc216842b00fe08142b1416b830a05aa109ca530472116c9bd821506a60c920c1d3a1009e09f4860947104be301c2fe822706e6060a100c4ad08b626046fb947d14a6) (ReplayFast.packedGroup 6 0x8dc10080150bfa4b4c326815900163ab4152906b0e860bf47544237802a080c0058e4b040300fc100417d85d2050c22d8ae10c9a0054101800b1c9600fc11b817c828700542fe864d02b2015c166825f0d0a4b4c0a142cd884a002c18382cd07710c1e005842507610ba600a806b011219340ac8203001655741d6823706ba3aa211bc45b0ee600542fe955d08b6002c256883d108220ec41f88bd211222fc8ff92fd0c161834294852f040e08dc00a85fd00c6116c3268159040600fc9a8842d205e01fc27f86cb0bce05141a9824b073e230c43681990ab21ec4a4787010dfe052c398913f0d7603f427e8803010b006c0424237910e0ee45728eac842719241ed42078c8e53fa078c4a50a36481c1fe40278baa0e3200ac00b2b12009c00a80f1040e0634722803f05760d6c1004207842603c401380150576562402a800b17763912078c00b2b12009c1038e4501e23a12103c00b2b12009c00a8cef1d0a116c20b8221040d084e00580272b1239fc6748ced08b6005415d92811cae00ec10942079cd215941754027804e0054ac48237040d08ee0748185022908de17480630902018c22d800b082e129415d8055177608dc11d8e4085e3035496242e98016116ca678063057601545dd84811ca5081e103802708b6562400a800b057601545dd83b51c961dcc237883d051322ecab94027804e081e0318480840b1d1c5d8856f04f903c622d84ad082e225441d907921124a2c97e859b0b424e52013c207004e018c22d80152b12002c20b828901e20354118823b1cc503c600a86852b12035411880f1007a018c22d800b095a105c6908e67044239e42b280e9218a1dfc40d807f085a08141a5428988b6533cac4801501aa018c0058417046208ec7324027840e0054ac4800b08b63944a678e530d0a39542dd8743004e331465a854d0c5e086e877948e840f081cac4800b0762562400a800b0436505c754421b80160354342941701e23ab2103d5890016081c7558e532b12002c00a80d51d7a116c0058ec10b7611bc5a94207802a5624031803d08b61dcc41f88bf00fa0514256883b21124bf4294800b040e0354031803d08b61dcc41f88bf00fa0514256883b21124bf4294800b103a2a24756821b1d31081e40e8e4a831b0aec0c5c055177503960729308825b06a4286412984f60bc2078c5bb16c5005600a812901e204b40058e47001639ec0348457082e51f441d9079251606cc80f82151cb104b600a812901e2002c73d812d0112012c04c8457095a51f419d8b27107620fc27f9089117e02949bd92fd205e081c2948145075a15640cc88c31d2645b4272412d8016178c74a4129802a03c4094812d001600fc031864d19d233b422b84ad082e52045298df7130220ec306817d0d9642242f3844110d214ac1248830825b04a407880150016133c041901d1c8904a6703801481e312b400a84572925005600a812901e2002c9a294170baa4d5474a40f18252005409680f11f8215ac41c8181112d03c609480152832105c0789281282e3d347c6806303070094aab412d807204a4a0c8015095a4a04a0b80f11e9a0c1c7c64129802a002c7468fbb08b6253200ad58903160052091c56d0b0900560058e7f25020ebca0c801481e30264058c46f093e145c21a8037268a17c42ff85d5005a44fc41c858503021c948a44043894a1cf40d4921b0cd500560058e571cd2116c088400b80162fe422d80148017116c00a80bb002a066c09192470086002c05880f1082e0ba476341238086133c058800b002a066c2b884a701e212b405d84051dea161c05ec4ff2651002e25380150336002c9238043016215c425680bb017a161c2c584ff0e4a048c9948f128017010c00a80bb0015048e9e484d4817b03c42018eca801702c400a819b0ae2129c44284ad0316002c77440b1802a02f40218ff50336491c03480f1014a02c4091819b0ae2129c88e8de528ba071c398817b07da099c2da854503dd048e20b8fc11e963ffc10a8122816316ec26c8069095a105c41e883b20f2422405894f315b9048ea3e84d9020316ec7ff40bf95021e6205ec0a9008602f410180bf02023fd40c6410181e204047a640bf817a2cb405f40bd802a066c2b884ad00d2135441d9079016206cc0bc801b212605ec253858b07560a22021c015033645fa00ac043002a2b8405e804f156e2aec76b40bd95c202f400a804302464e648ae81291ef2086c7c14129a99e55bc7c8872b1f49048e32684cf1dae020c8f78f86817f4e841ea40bd802a129c05e80bf024606ac0c18ee0824702f4031801501e2105c965915d1f023ccc11d8fa2817f02f40318015094e069c9658c8f09023e0205ec015008602fc76b93a5017a3e2a05fc043002a3e3403181a7248e12047bb40bd802a010c0788f2d1f1a069c9238f7700c6105c84280a51f0e16ec10a8122802b12b420b8015156e00dc031812d017e00549cc84a7034e323c06d84ad082e1bdc0c2836b26b22b5c2af90cd0b1500569308015017e04a43268043095a133c01d84070aca028c6f293a509fe37dc77a4015808600541d186eb0179005603480bf01d204a402184ad082e00ec1a48db91b6a13549bd8213107a0054102935486930d6c09440bf8692069c094864d0086129c07884ad099e105c2029399156e4574647803700c6))) (q (ReplayFast.packedGroup 6 0x10a16fc0610c9a0564042811704ca0b7c9388eee85bf12c414e82df22fa295c3c78a2916860b0c597875f0e7a0acc63842df854e3f5a132cfff1df60a9c74941178b7612bc08b82df00c212941328e470e8612bc2dd84d7107620dc2d48e6b067b3314877944684cb045c03084af0b762b644b58ef4808706a439e84a528ea010a08bc0610c9a056404284af0b76045c1328e45053a516c26b4265895e099208bc5bb1f7639ec08b8ee48677110427f8508843706a423d4117808a2b52030d2cb0576015404282ed01e20aec02a808505da045c0308e4f00ba3a0c7308ea70096105404081f9061a377473987df07ae0e8a030c11700c20cec10d8af71ca1086e3a185bb00961174187883d117a10ac21684ff0baa086c662431b9d3239741858c8106460c6c8b6873706b2329a19dcaf71c95018608b84b1057601540428e7f1d0a16ec6748ced1c8a0aec01f845d02ca018208bc2ed05760154042833b067a0d7408b82ed0102129415d8055010a47ec3a180f11d9e0c2c0c495451dbe511c87781950ae20d221aeceed010203c479e91f326410d261a48bc0867b0cec8fd8f0e8677561415d8055010a0cec15d8055010a16ec2588a571dd200e456a433b9e2214447eb42ed894a1cf40d4827b044b52842c54217854a37740ebc8890cfd045e8fd8f1e82274d8442c85a8810b453c04240fb880a03ec3b08759199d03ee2028ca90eaa329204dc8030449021607d80e3042e1cf404281a30942054c18a841a810b47c42fe82170e6e1cf439880fb01c6026c1b7800b03ae0cec8768127162e197c08b82ed0e6e1cc435d913f0bfa044c426853501090cee39e8065014a17f4159848b04c2200c58b865f022e304c39e90cd10320cf419d42ed88d218f4378911482271cdc39886ed0c76189c103913f0d76213429a84fd0046114204dc5fd042e1cf407d84ad06ba43b409381130cbe1cdc39e8731094a038c16982ed099a123413e857f01350bb608b84690d762134911853505da21ea1aec4ad042e1cf407d82b301c643bc20e8373092a085c87780fb01c61074376865f0bfa1cf40b184a3022e0d748668c12895b03ec0718b16892b122c5ba8b230c4e19dc5b6436fa08654dc75d42ed83ce155a07dc277042e17f412f8c0725a6426417690ed0346014c07d80f485db09dc2fe873d094a097c1b78c0705da38bc40181a30a2a161a192cbdf0eaa2f8210bcf99064a029413480650bfa129433586470c92123c71e82b30506038c24a848b042e0e4ca23950e864b17f4252866b1762191c324848f1c7a3e6414182690649128e251800b0925128e7fd8e8f054e3bda192c325092b049c4b1432581c60c92249cffd1d220a9c77c448d8102002c80c8e9b054e3c0a245cb0116920af4591448388f21a1a23ec533144906bea4281ae8283006c0a0433f866a0cfa1dac4ad07690bfe25282fe840f17d410340ab8a3602aa23dc46911c9115e2529220888312943d9443f832617220d7c1af0a4d10de36185be885f118c291433f867e2b9a042c08509f9075e8278eb51e3a40f405283b5278104e609c81d6885340142dd9006828313ec0a044239d6216ec75744218c620bd20a0c1410a7d0d0e35f807085371fb414d8da70ec22dda038c07125120d0a20fc2d3053d0c965a4832516e510765a48b710eae2dd220dc1ed086e07d220ccc4d18961d746184413929e2d844c58be2880f22a464e8cc70ea6326a080c10101490e4e595861507120e4c5944405998a330c3ab8c988807100c1c0840306560f844be83cc88070f2c1e4835912f90ff60c28ad687f31f3c896800087b70fec05f43d58baa26d21e7cb0716120e1458543c180de485208ac30b031204521dac4af09663c621d8cf9f207e46647af43af8e7a2aa21d1c4a5071b06548ed436580c60c321aec111067504561b28114867712940ca8571067619aa1adc5d5085d0d2e2b282e88693129419186e30e6e163219dc7370e6253347aa4307804a061c79842eb80824d4a139c4a50cd609cc2c242e986d64cd2166cd5b1aae1aea05fc0bf212d015e0d1815300ae127c29280f50e8a0e7c43d80090bed002e256845b2672483400542658b76099426b423783660f02100c73d0cd906862528ff882fb2c7415e8b448287180c088c2812a7d00560d083168017050c08882bb00aa05f422d84ad0ee6210444386e7107e22fc41d883d117a0aec00a955d15c2422425692fd14a6183c30680150406002c20b8cdd1c9600fc9a8902f13024dec36584ed06a604c412b87d321ba2234124886082fb08040be84ad0016116c3b98841110e1b9c41f88bf1076422441e88bd082e2eec52992fd0c1a08dca8c82eb1d52343c2798569007e4d4481789810d96423211bc00b08b61dcc41f88bf107a22f445d80d5046e4d4481784ff028a34145448e6d1f2a39e211bccfd044239ba100c0150576080c005817d04023aaa088c143046e0b340be800b08b60444723835b1d190446267800b01c612b426a883d107620fc03188bd211222fcacf84411c9614a49a8902f080613fc0a281050222390c0cc819515c50b3600a800b1d2a394c80e955d1d5508de22d84cf0106002c0be8773107642244208887107a3a34256841725fa14a48b983cf1d5105f6aae801482870ba4326801504061294031814302fa0aec12f8685119e) (q (ReplayFast.packedGroup 6 0xb42148c291162e275c0f28f5285db3c9c1768b2c85e711a45aa82ed88ba411a153c083208d099e14988af12b50896005905282eb1e6c0ba421d885e504426491508403102419f91f483af505c02141cd852e094c87c4167807e11744c040edaaee4532062c743101902f626b804b899201bc3a184af0b7620eca2d8ea1106e0a4c305918f0b56114a021c04b018a02f481f80ed201a059c0ca80bb106638a475b8f6d07da010c05c83fb03122f2c1f0841106c60c945eb4167a01a059c75b80cf217a056c7f141679f5e40340228043017204ae0c380970f1e1dbc39340439c46388402140ed818a02f481f84a500960bb4965949501723adc7d7954500d63f8a05ec4a5018a012c07680bb106604ac2588ea91cc6117405e92da8257012c07688331c52501c07c80c502560fb4a0380b9032a12947a5818917c2511c5eb87310eb2099c5e540f9894a5252076c0c5009603b407c8167039a02e41fd845d06c21dca0e6c2bb1d52033c85e831d1fad059e062804b01da03e405c81671d263e2c0678d47034e0e447a54167818a03b40b38415009603e405c864d02b203549658e7506d60734758806300d63a1418682311cc5073606a8d8525d2453420788d306f2324464287591919059e75492cb1ffd03e63fd82ed09623aa4749803f08ba056c4c082a71d0903b6062804b01da03e4095c9a5025503e64d280b91f423ffc0c380d506d6225c59f8167207103b6062804b035203e4076812b801612c481c847504a601bc2648455110253f207cc1a905da03147ff80ed8962011439e845d067637da072c7590585031607c80ed018a1d0ca0380e4824b159409240f981da03143a180f901cb02041fd82bb052e0394469821c81f303e420a84a501da031425d8743052e04940eb82250aca0a047be40f981da031425d87430096380c0958195017654a44198e291d4e3d7c1f68be1031202041bb82f301f20802095c0ed018a12ec3a1804b02563a9c06790bd05e504ae0628f9f0aca03b43a1804b063602041fd8187039a04ac81b431b8aca12ec3a182f30502275c09242f39faa0b1e14b81d685531054092421d99521a3c15d82972a3631ca0e6c1cd17c232a40ee81e92299049625d812481db0314025821d1ffa10540768e91019e1fec05d8d47217a3fcc18d808081db0874062804b0e863ff41548045082a0b1c0768080858f371402a804285530bcc252873d03520aa4a3d8f88855312ec2b290a0843b031402582ed25960aa410e8ea68553012c06282ed01021d0c02a84a5292a0d7403582c70072035425d833d2a8a3e9c1a48459082a096c04b85d50f0e0aa48448767198a164c97e435d81aa01bc6c292e92702103c469835c858f03141768081009612943a1822504ee0b1a1aecca90102432c64880fb070a0d7c640421d8102129420a80d525965254739803f00d63a0c03082311cc103b680284bb011203b40ca9529038620cc714802f02823d241f68189012e2f545d391910f0d03b67c480ed0aca08721a4c231060d0cf67ee8f7d0aca0dac10ec18704390c6e7c48f491f7e00dc03042f38992129420a84bb011204f43c387672912157c7c4827d1c5219241bd83e9078107363a688d3039a463a171c0d51b0a09ec17742c7858e40dc20b8fd5007a0354701823104423d7c0308f9e858f020406a850f25d245347cf817f11a606cc1bc81870762068c5e44265852646da062c5bb018a54ac469829718d9045e12988b4818b03142dd84bb0e86012c01e811704ca1174187883d117a10b42ea8cc50e9a2ec487788d3039a2d1c8c7800b12d63a3a132c04b0e8616ec08b8cc50e9a234c0e6918f042f002c7fd4117818a00f43a1804b01aa0b1c02584bb0b76031408b821701aa12949658e9904ca27d45d8950721de234c179866b25d218cc752845b15f90996101874304620c6a0b3c3792299045e025874302cd0316132804b022e03147dd8e7b082a117405d830f26163dda062c5bb0976012c9658e7f082a11741879395108215944438e6922ea0a4c06242c788ba0c3c41e88bd085a17545ba82a98e9a43bc46981cd0906032a08bc2650096113408b8e8d007e1174187883d117a10b42ea84a52a562ec4877866a854f175410042658b7612ec10b42258552315a10bc0391eb5059e06a812911a62dd208bc06b00950186185856505c60dac0c291290f760fe43db404b822e012c71080851fc601840ad900c8097045c03081670e86012c112808107f60acc1d980e598e6541c631404b822e018402a8ffd1df2021420a8fbf0096017477c84bb076607e46ee91d50fbe06cc0dc876901ca3e220b3c11700c21d0c25d8265042e059c1d981d783ae4e4a0b3c1671a6e0214776416782ce0a9c741416782ce021210bc4bb0e86045c32687091e1e021410b8fd484cb0184249811780c219340ac8085022e099411280b9067a0fec1a48f111dde117412882c715361dca1a4ce33277a3f5a19ecfc115ee3bea16fc2b31645099608b864d02b202142dd84af044a099457a82df07f60d8426b42df82b63b9a132c64d02b2021408b82250e8616ec254806102c6099477a8ee508ba0c3c41e87dd10920cf476b4265895e16ec3c94225834e12a439e82850449045e3268159010a018408b826505be3944742829d069202e45a194d70fd10d2668a864d02b2) (ReplayFast.packedGroup 6 0x4e6406d8bf91e0221fc76d8ee9030a03a4185903510910abe01e803b1e7509ee28b849f249a50342e94267aaba3a0202bc0570461079e2b685d2837b396c7ca8e66800f01540de82af03ce099c005803904f640e4258834904423e74003883d26c616ec81e426781aa4ba4149826685e306a451d426784ce2a7a13dc0d50996504c178946b28f240641498dbf1f3906be342840d04f606a480d873d05de0f340d7897c85e306a420682f083cf035467e8bbb1d520884737856503ce115422d8ea525d2309c56782931d5a182c29487430b76169a0f3cbbb1d5215941e78ea5082e079c3be43cf97763aa406a8d8525d211a4207870111a63ab43a18076855f01540de82ae8573420442442af855e002c01c82b91a623c34193833b9e22024c892883d26c616ec78a42b98d9e0aba038c071064d0abe725800b1d4a33f41938ea91d4641e441d8263a6c6079e2dd8eac837b0154157826303ce505caae80d50462506428b849f268a11bc2ea85f10bfe10d4016913f002e20e42c29381035206f415c92a9051e0f3c0b741e7a82e0154aae81e705f3002c75941e78962035424f8517268a11bc94085d50be217fc016913f107216140d48725051e193c439887721121f3417c845b25fa14a42ab855503ce18a421042f99d02397cac68e9a84c70abc02a949b0112087423186450c26185c2648089293610bc97891672862127c0378d852702103c131864b053e2aa42c581bd07a5099e3c79125110e20f484d82670ee50abe17c8405055e0cec0058410867750ac19d82af855e47ec005805d1d6647c42408e80855f127c20e803901261e3c5078517055d1076005805d054a120496e95651d011016a1082f88777071c2d642f985f20eeca1584048837450c22a9440880b002c2028411a82e3c6a202d1fb07770cec1dac4cf00163ac4a0c8e7126c241e441d936308463ad217cc05505f202b41da42ed85da292a1dac05509620ed4728834d88c2450c72291671c8208b42ea9265002e145c24f9419069a390c724865110e621dca4487cd0026552a1dac461228601741dd8291845a127c28b9265002e1184a0c82910baa10bc2c287250c9e21cc5079079108227c41da43f98e86313a148c6f305210d360d483f885f30d3417c43f9805a143443d91a6869b06a428b926508c208b42028aa885f3505c0b7849f0822118c1a69167051e2a7c3c390790a2e4994116802d05f245dc2ff842f064620e42c2871728320fe41e781e50aba18a46208c23020e2e2a1e7cb17079e18a40f3855c8823394c02e848128623a1a204cd150b763482202c02d10f6005c8d3873a87f33ccc7b993611da50f86237917708650f5e1d4906a872b012c7494109854a45d2039c71f072901c637891ec8043118c2638bb90a6e1afc039802103a2042403843c3899e075c0324021898e2ee429b8791002e00845008c44876b3afc9b08e7887631d0c7ed43a39e222bdc7eb43958e4209f21c8d2271e190b1e3a182c6870b01040c4885486f712cc2578e5085bf0ea416f43779f2a058a0ddcc530ec21d6c0dd8c33122a31521b7c28b07850d8e1ca82c286c3489c774435f9cbe3a6c738832581d211b2153c0ab01490a463788450844b11746fa40ab854e0a4482480ab094e0a4415381a7064a089406784671fb60944005903d25d20a4c86b435d9f3a40640c28f5c85e73f4c9de8f0c844b0c940558291054e08949d08fdb16723c52112c325054e0a4411284af1e2a019402e82f284cf1154305864481570c9411284af05220a9c1ae826703520d7c7088e0d1d5a002c01c903d2922115456786450a6a182c30991a514e2256c05580251ec90d7e0d48571038652641b38ead001640f454f918f0f1e0a4c3f1426786ba0c9411284af05220a9c1af8ead1f4a01940058039153e061c81e94910f1e13240378455110e191430591a504ce3c1a1afc35d064a08942578291054e065441985710386526475680651eca27d401c818917c23d6c2ce8ba286bb0c9414882a7044a12bc75685ed1e290d26a4d8dfa864b0a4415390428523020c14883251e510cf601f8afe85230a44112833d064a12bc0418415007e117495d84d51bee159441e84ff1dc622eca22433d864a0a4411284af01062d2c72a433b80163932192ce3305230a4482d431da2c24a3218dd14725190a4611280831e4612f402e8291094e069c84b91cb0f2a157c45d823c8523020c14842f3958646f405f87950712298a0bac41502ea47a205ad1c7052a1e5405a42d182ea41a2006c31b00190a9e15382f305a2002c82a42a7ab0e0bcc76082f328624d142ea82a71fd90bce93082f286373fdc2d1918885e70b44179831b1d12094401e800b1d6a08b42ea92b686370bcc168800b015a43647f040ad953e1e3c50780ad04590bce16882f3001650c475a42f385a2089425780392aca5242168d26105a10bb6392944685a355749a285d51d763f9c153c25113690a4675d8f23097a17b20a0c02f0281089605290590016089414882ed01062aec0679039009e4ba49cf8fd68523416400582250522038c1798eb1076a2d2c81c4291854e089682e9261044a038caae93450a2e2d8c5ac843716e218c47f582511601089682c849f011255749a2851708de00b42f885ff086a08942648acf0c8a0be429d861d089212c414881a91c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc2588df6814715ac252800b00c2000c22e80a3017a245c74740bd896200fc22e81012882391a051c4b100c2002c00185d901462d2c74740a3899603dc1f882b1048e53ea032c4cf096612bc051406180ca4b2c02a800300c201949d280d1261a129c0d58ab7034e02ec00b93810e9a044c07c90ab10f613fc9a8882121721dbc41f816f08ba02f41878fe910923ed205ec16f017a21247f640f9956e005c9c080d1269e0aac16782cb01f21bb407d8e3e8227069c2538113090a21ec2c584ff0e4a42ec9a8411381a22adc00b9381269e129c0d5842521560aac16782c901f21bc435086ad0dda182431f40f9834e4d3c0a782cb03e902f67db959d1f050196030800300aa02f4086811300ca002c06a84cf084a1a1403580431fc2387c0fc81af01f20f0c9fd8fac80cb133c0868415084a044c88880d50d0a01ac0218ebf1d1234840d780f900ca0f3473c411382261a1401f845d01aa36141779327027a13fc3c590b9245e1324a4d8089291e197c9118613184d044e08684cf084a105434280430d0a12c475f80d50a1e0b8c9748e7907860a4c1a4410d81120eb205ec06100060154086811302ca02f420a81350016414470d8f690442062c7d541358962117420a8ebd1a32088473b85651f1e3b0205ec165022605a405e825f099e44440da80d508ba105409a8155a8f206540e1847903e21034a4a413581aa06f40d4840d147e2a2409a82ab055a05540a78ce708121f120dec35f037a39b473c8875061d06f6267856520421df44398b2f021606f20b4c0bd04be133c88881b501aa343c6898e631d6234541108ebf1cea05a4a9c80b882d303a401f845d082a06141b594551f2a4d642ee85d702d2159c42740bd88ba06d405e4165834603540b2851b02a6128486a887b073e0c54100418b895e159490e90248227035497482931b0a0cb40379381022505466c281a302a2103c0fa416581aa08c2089c4b1293636146138469029e1c04305855d0cfa13fca788880821b062c030c10d2596044c0b2810d0006129c01f845d082a4e5c13c827525722fe41078225045a088c77880611dc108b622e8bf9082a1dcca67883b2a323b52112c37f1e49083e1208ed28227043400184b3094e00fc22e80db034e08b4089842b09fe161c2af928682cb043400184a72596036c0d38de510f2447427f8bf90e4a4d4441088bd141e1dbc089865304463b844248ef0822700fc2598224821b000c22e810d02ca000c089842505f2394c267820e8693159498042f99ca20dec01f845d082a1dcc6fb883d107613fc45d95191c86065451685888227059400180550226133c21286850086021457b8e8882270594001845d02c20be475e84691d821d0c2dd8113196e4a5c73b89f52a250596001845d021a01541b2800b000600fc22e83491a0633fc57b81650ee50d262b58055069103be259803f08ba0cf400f91d902ce37dc1a986cb04ae03bc3e9869707bd0d960058e4d19c20c9a0b0c4b108ba1dcc42088870dce20ec83c94cf00ba0cf400f91d925ba05848cb4169807e11744398877141e41dc84490b9108205a497e842b173a13421aec56b0693131c54b832684833b140bb8ec8845b12cc01f88bd0449085e0fc91f70279083e34280431ca9040601f845d1bee007c27f8145108902f600594cf1d0102b61cb820e800702b40018217000602b405e8101000602b410b8241200208b48a78fba84833bd402e822d1f7609045bf874107ad09069d081631dea129c7ff83a91d4609043ca8f87055f22ec5169446845b2bdc77a4101800602b410b822d017b12c493a8fff014a040405e422d800602b477a91fb1d1902b69308003015a08b40058e8f0072106a116d431015b02b4001822d055e002ca0b9008855f526c116808900aa0abc10e901309620294025914a845b002c116942b1d1d08b632694232936132424f808900aa118c3228acf0a2e08b429a861b014a08142e98009053e0a2c44881e926590abe07b84630c8a185c15883f10bb102b69308003055e391c05694171df902b600580ad1ded0abe1578003069247ec00183b91d290d26367800b00aa3a3c1488e92855f000c00582af28423bda157c003055d0ae60d48de0855f002c36794211d1d08d60fc8ddd008e492a003c2b92a9d000e00382350692498400184a7035603444c992cb0176088c81d8fd91ec63e8c073c41706c9000e25381ab01a2264c98693a501762adc00b93812196000c7e98f7b1f8e3cec7eb84170649000e9a784b1034e264c157930d094e000c80c8f5106ba3e42001c4b1079e0c2c1e98f9d1ae235d47d0841700c6039c7a984ff0a320c8c00183fd1bda1e74439876f0ca60e3c96743fd88b6157c2c587250ca621cc50790891082139c97e400380062ef40a282e103e90f4e1b583fc879f3d747978f61082e0f36424856523610d7605c841700c6470a1a4c235000e015406884c925d20aac03783ef293636140d3840f029e07d211ac007046a49841a4800b1e190d26005805d094e4e6406d81a717f24ae480c835d10fe232c7ce8f5d061a3f4a11ac0072b0e0f34253939901b62adc0d38bf925723c0443f80371db63b2c0c28ee9069203a40a2884906d607b411a87e0879b129c9cc80db156e2fe443f8017079a480c1d143cd80ba0a942408f7b04823f1a1a4cecb094e) (q (ReplayFast.packedGroup 6 0x2f412892a319be0d3205ec01f009600d400e800301f201c42588067016a33ac1488e44816b394457d8e8480cf03e400f804b0016019c133803500e20074001800b01f2007c758804b007a094424f846f268a145c2ea84350ca2083400d887329161bd2033c01f009650c400f804b08c619140388035003a000c15d864d099e0a2c9a2861b0c3a31240dd82a6803f02d4930801f00e2019c02e801f0962080c930801d0006002c01a82bb075202cc3ca88bb100a093c34886510ca61b1c07b4067803a3c4401a8003057619341d480671e2902d6038801f24c203ec05e801d0006017425882bb0752319c835859d0b2a02d207dc01f24c20074001815b1dd102f600e83a2803f4e9c930801f0179027e1b5847280e3027c00e800301f611a48f6927500e2182c3488d2e81f7508404fc0f9003a000c0058035013e03ec0258e4d00ba47a4acf879508aa0a2207dc09f003a000c00592611e1a0bcc00e800323d21e6444387950fba22ec259800b006a080c07d409f81f20074001800b274a027c9d2955d009503ee32886530d8e423ca5881fb01ed03e604680390126012c3c78a0f239a00d2055c5430c85012e01a801d0006002c0258ea50156080c54f9125107a1e3c4438a0f001612c495480fb0ca64d8c14c86c701ee19e43a8903c80970074001813501f2392c0258ea915ea3ab207cc01d000604d454f878720f200e48f480f9067503ee9548a9f0f1e283c32986c7110e28a4005909b0582093c07b40f99a6234bc19340f790ce4d9a055c01d0006002c055801d000604043c788870962044c22a870f027100d600e800b006a03dc81d926101f203dc00e800b006a557481d40f981ee0074001800b006a3acc7ef825120760f549a240f781ee00d4930801d0006002c0ad914f1fa503dea0b801d0006002c01a81591d4a03dc086903900160a5c08b903c81ef002c00e8ea50722000a05ec01d0006002c055c15b1fa5027e0ad8e80806b00d4ac380ab013e00d400e80030576133c071943105760a2c1598297160902aea0b8034813f00d4ac3809f0992526c044803502b2007400182bb08c622443228613093e28848a1842f04fa0a2c325871f0d461c4c4a38c2b02de0c8c612409f806a526c0448159043900d600e80030576133c07c80bd006a453c04f8f13052a12cc5618799145203dc05593a1168605ba07bc035003a03e405e914f1e26000c025c4b3158641e441d8799110e52c4305877308aa47b201ac01d000600d493a80f700964d8a01ac0f9017a0074001829709620a0c037804f010e309c234860b159e52c444087dd01f6538c01a40bd803a000c09a80bd1d563c4c14a814e817b133c00e8003057604d407182b30752237c0b080bd1c963aa402e906b0e863ab205ec4b104a6489c8cd883d110202f47884161803a000c09a84cf0576038c16f83a9056603e421e84c702c2392c02e933f0d2241ac3cc8a2919fa237410185fd16423ab42f4886510de12942b59369087e0b143a98b2482c312c446f88dd23362c142af865b0cce09f20a7c05d241e4cfa09ac01d000649d42588c270c1652c444088871082094c1318ea881f304d400e814f1dd2000c348860b01f211a48f6414f803a056c001413982b60d8473f4135826a007e00e80030576007c6134135803a000c0ac81351d5649c47ec41358992526c044801d00060aec2528c2708d2184c567853504360a8c15082870e6e1464090d4730b09044e0ad84751cfd04060ad8a9f1cfd03ee86093bf027503e62588ee91fae3f6c2dd88fa8097027c15d84cf208a012c05540f78576133c04f90450b7602aa079c1a321aa146c0a9823100a624b409081ed0c0e00bc1f2813881df2cd432940bd901a16549b14067899e16ec3a1868b1d3900768858067099e007415d91710016133c15d808308ba38cc05e956d1c9902f622e84cf0576536a051c3fb0709019e22e801d0ee6210444384b102ce00fc6fb883d082a19343ee939304e101966ee806180ce1784ac6401f819e20b200ec003084a018400e80bd00ca02942678083007e117405180ef02ce37dc26a85e109fe20f441d88bb20f203cc02e91d9067a007c8cb92dd04660d4c12b87d307be37249b094451ad503ce77293a106ed03be0d384a7007e117421284cf03fe404c2dd936d252e20f40dc88bd1f1a502c21540a38006018400e84b11696028a05ec56b00c2000c00e803f08ba12c405e8df709aa13fc41e8de5224a028c97c81810b121e441f98b7e817b133c041800b2012058477b40a3899e020c74a81611c8d00760308003014602f4077845d007e133c2588425014a010c6fb84ff02ce17541cc816309aa21044438087094a002c02a81a7248e4a4407b80f90e621cdc33283232126007496d80f301f6368c854860b1706401a07dc12710f6115a07cc1a70b1103de0d3924708ba00fc2588df709fe1294860819707c503be05e8061099e028c2588003007e117421280a5008637dc27f81a7019e4d3c3328588817b01840518003017a12c4326845d082a03dc26a883b20f2269472c8e4700ba0cf48cb933f042a08cc07740f78962117407e84d5107641e44d28e931c8e4d8411b9196817b0184051800b000602f474784cf001612c4052842912d502f603080a3000611740528773107a445c1ca40a38006028c01f845d1bca) (ReplayFast.packedGroup 6 0x3a321edc2a508e90f5e20a84bd22c610ac2c9882e86b70f6c1ad91fb07b60f5c72c43db88861074221847d09263cdc9f983db1e89124e06f844388fa098c9308295082a110a23ec47d07fe1d0c138447d80ba0a748358743083a4ef47a04443897a4e645fc8081092609021edc0dd000a3f447a38459299d0f5eaba83fe86b747eca8e827885fb1054a0f83be85f3123c32386490cb2258a172d4a70e62197c22b884d10f503961ad91ea817f1a1419f4005800a4924867400581ca0b948fd82fd06fe4e8404084bf009e129c55b82f900ba47a43ca87a10fba4614393908f06ce08dc002800f24a64b6c18784ff277602fa17ed14f23f612940b3839505fa02041e6c3cd02590bf68a791fb05fa05a41b0805d07ad0bf68a791fb02ce0e541b08123a3e21294467868505fa010a072c0e505c904864268123109a180c09040e5883a03921adc797105201a425c845908864c1c3058529007e1e543cb88bd117e3c1403f814506b503968fd80e507b6547474a43db81ca47ec76091fb01ca0a748598eab07b611f475e84c30ad611247598459060d114e3cc888702110f6e8fd829d093248c4759847102ba3af43a1845909d50f3635b86a50bea2b7a072c47b015247ec25f805d0b060f3415282b308e24c5c341819121de02cc3cc8a2901ca3ab475a845918d103961ed8c7301ca31b21edce8d1d263a3c3a1845918d50f5e25f83da879b09dc22942e5a3f60f3417283d7262e3a1a1ebc3cd05ca0f562b5849d0986037448d81a71bca44742a080b485cb0f3419d91fb035e02a45cb820f05ca020496581bd07320f540dd43cda3f60f5c0d7833b03da4b2c1e68799110e04240dd43d7a3f612547438e8523f602a4a8e8e7b07ae514407843d7a3f60f5c72b84bd19de33ac8f487971052505c23886830322086473f8e811cfa116417b816b09d2182c734824b0c82065490d4495aa3a120c7e18fe927e63f6414e80dd036e3f7c22c8471163a3fb4469938886b7155c12584ff06b61902249c2a5069112361d285b1091715d438c827c89070374668445388e2114a240d1fb1d5a11f63a183fe88f711c434185fd090648ea23cc795219d11d625f9387016d0ffe02e83fe88cb11948f644738986519a10cc1a90e7a086491d43a7832a15c492984a129d213d41d3881888db0384079446789321612230c68902b9117627784f7021d09ee261856b152e11ac13d42ff85fe463222dc46f093e4d1428b85d50be217fc01687d50ca9114e24d923b0d0617f445c4451922a0fcc0f7427b9f36064c24c84c30a2e44d49278019053e09ea224c19306b911063928a4a887f1264516924e87c302040d48aa90e6a20e42b683e0886f1a3ca8d4433a3ba2202218c56506d644f40b640ed836603b2217c15b03e910a63b7919c884b0b6419b43dd8e862f0201ec03d23810cf61ee833c88472fe49cc824702d60202210c45902ed10760d384f0883713fc39280a6882307b40b58232836f12740db4409861a0202202c41527d10ff6045857104f90f9626d820487c708142094393872602021efc081274207d21ebc03d0076395a005c8530015090e1218e8487870f0c94643d587f64c7a18dc5e106350ed626183b4801712fc005405f825e017a19fc59103ad0cb62b9847c82830cb419f40298052050208ac04102290b4620b82d10abe0e8a115d0ef0e8e1c6c2c24227844e37a411543d385662c7a1e7c795104e4c621e6d1e903790f1655f8826860f01a4183907c8787560441043b980ba03ea1dac347056a447205ac0b50b650ece8f48799110e05d42cf8ff687470a740349069060f41ac3cb874110524dac2d8400380060c1a166c00305990e6600183b282ff000c0bf4397800616f2040c00301010e560018d088723000c68343858006342a1bfc0031d710dee0018e2c86ef000c69c4365800639ca1b0c0031d750d7e0018e3086a7000c711434d800634ea19ec0030b810cee0018fe4866f000c82643238006415a18ac00320b50c3e0018f6e85f3000c80742f380063ff2177c0031b890b8e0018eb685bf000c82c42cb800637f2164c0031c010b160019040855b000c81b42ab800640fa153c00320850a8e0018f0e852b000c7af4291800637fa144c0031c050a1e0018d588507000c7b6427980063982138c0031ee1099e0018d5a84c7000c7a4425780064032123c0031f3d09060018f308477000c76f423780063ec2119c0031ef908b60018fae844b000c7d9422380063e9a10ec0031f11086e001904a842b000c7b3420f80063f72106c0031d5d0806001900483ff000c70a41fb8006413a0fac0031fa907b60018fe2837b000c7df41bb80063f9a0dcc0031e7906be0018e828357000c6ce418b80063a9a0b4c0031d21059e0018d0c82cb000c767416380063c7a0b0c0031dd905660018d36829f000c69a413980063c5a09ac0031c9d045e0018f208227000c791410180063be207dc4bf054a0daca9a80b281f3162c8778cb681ef00fc8f48795117a05d42af9272817b131c2b5827c816b0fcc2d840718cb6222a033c3370789012e185823a803b129c2b8801c806b0fc4576401f8ad62a5c286401d8336162a006c64f0b1e10c2005d0790019000e00f804b00e203e4005806700060ed47264003803e012ca18801f0096019c07c8071096200740018035016a))) (q (ReplayFast.packedGroup 6 0x1409a40b7800a337a059c005022d02a60028d44813300140894069800a0402032c4bb058d017610e937504ad007e0028f28801b121c2428272801713140e7891b28d601b45f882b12a3615249814005800a03e4054400580ca0a7400280a90ad6002c2618a970132007c03491fb00ba41ac93f80b30e821e5468090ff0b6222ec45e8471007e1a449de813f1f9e182c74081db03a20d1c00691410a8653b2059c0650152002c2618099003e1164168400b8152001404c801f00d2019400591fb070a0e4402e829d20d649fc01f81750d221d0438587950f2e2dfc45e88bf1052083422c83a1260e1834215842d026213b42ee89ce8153002c8fd8069000a01948f4879914521e5445d8099003e05d42af829d05c6126475f8b43017206a411e409980d2019400591fb01320b8c85993bd1d090266034806523f609ec9de955d035d007e8fd806900163aa40c584c3093215ac032800519f633f432681cb0d224ef41ff860b1cfe1d0423290ff0b623a940e883a3228211547e78ead03b608bc1a383b5003e150c2f9864280d301a425381a7223a1c9400280ef00c901a6032800b00d202e414e91e90f3228a45a182df00ca0a740058069017247a43cc8a2916864ef420e8fea80d34e840d884a700ca002c00291e9277a1e540f688bb27e63f5c200817480cb01a4005806504ae11c405993f31ffe001404c841d01ba02a47e04099834e02ca032c0b301b601a400580b324c2037c15580051326559c986828303da019405c406981f602cc05e82af017a03940de80b3000a01a410e80b726b901a605e80e5037a02cc9428263013201a420b80f681cb02cc94280bd04c60264034843d0ad600ec072821d03364d7441c84ff05e60284950847881cb02cc9d080e4817b02cc8ef8005017a07bc11a80b30bc215ac1538197048908d605e856b016600140dd81f5032e08d443b8652846b026422c80b3250a06e402490b90e5907be05e80990ad602cc942800503de06e40dd81f50092065c22c951683df49a404c416b894e069c6f2816b223902f693080b2813302cc04c80bd01be07ec04c80bd0166037c93082ad0ad600140cb80b3000a4f14107804f274209d49df80810772088a0cbc4a70e4a1cac2c581b101010426246827c817b02cc2538087098e14dc5bf80bd09160e9204cc09901f60bbc193820081f70f54059c00b23f602cc0b48e9301f63a3c224923081f747ec059816900163a4c13d8e8d098615ac22c82a5060d039607d8080816f13fc1e140b381ca47ec084820d082e02cc0c5800b23f60b8c2b5883903520204a0c8365218e09e402e955d061a06ba059c00523f6039405980810212083422c82a5007e002c17183610e563e540538873117613fc85183cf25b609b41b58364816747ec07282a50212083400582e300ba12fc0d4840d016e06cc0f78145016626841d040b788b200fc2b584bf016e11d43ca87970e8222f4414842b291a13fc294887b0b61042607291fb00160b8c07cc82503662dfc3a084bf232e1e64443846923da182c33c40e5801647ec23980e528663ac2072c069001647ec23980e51d5242cc12140e588e21a2407240f781d208d2005c0f700160ecca7440f7801647ec07b810901f24a040c5410981ee002c8fd844301f20e9c1b240f9aa3a0fe207bc00b275e0174005851b032e03dc1578405043903de8ca800a8153178418e400b8212002c0d3849d097a02a407b82fd000903de07b800b0212069c00284bd015210540db805d01ba3fcc01b841d093a1644a8e8471014a3ef4579874308b23d4c07c84ff07ad03de0548109001606dc0d3841d093a4ef407b83ff08b21d0c7f040a98212002c20e80dd22b602a49de83b107fd02a618d8109001602a402e80dd1fe6006c0d3915b269e1644002864d014a1d0c2388ab315e621eca80851913da4b049af83a908e90c76559887b09fe0c7218dd51d001505ae27f87250635002e084835b001605ac157915d08450abe93082f282d7002c02e82af082a05ac9f4821c82d7001408481a7094e0abc1ad85912732323c04080650821002e1578109094e069c930816b048e05d42af92c9001505ae9de810906b615940b5817507bd0abe0848395055e129ca2383b38e4a002a1cacbf902110abe00284bd0c9a029402e84a725b6511c28c8453055e27b481185ac855f4efc00d90710f79002e0028653001621ca084c2af23f60d6c1ca94190316105425e83d302120f6c3ce8887054a19fa084c2af23f60d6c1ca94190316001402483b301020f4c2c883e10e4a0d84329887310a604221f0d1fb000a0d843958ccb13ea4d242d643db87a601742cb83da87a747ec3a18360876747eca0c818b01520ecc0b480e3053a05d41ff859507a50ece8fd805d2832062c1f0800523f60a942ea85e1035e097c85a836103660eca1f0c00523f60a94a0c818b032a0d848ba83e11102208445d800c87c347ec443810906c10e568fd8167072a11f40c58517093e0f848fd816b06c911f68fd83650887017420243b38e8611d2157c2af2a3a0a9402e84bd01661e644439175014a0a9425e805d01661e6444391750f2e20a48fd8eb523f64ef474490b309020ecc98342afaa3a48c424b8443082a0abc1fcc0a500ba0fe2157c005093247ec02e91e907fe4fa43ca8743055e39e2221d1fb0902) (q (ReplayFast.packedGroup 6 0x2f6043808900fd029e2418023803a02cc965801d016601a48a7815b022d007605b80bd022e007425381ad2742323c04082b307324a14a6394e902c208ec86684bb06d627a41a4401d816e4984151841501be01a40b2803b017a045c0728377094e4e8404081a705660e6407a838d26ba007401184ff0e4a194c053887310ee21f422a84592146214c89690b90f462264135826d296202bc40482c1158e07f41b693690bba0e1c03c845d235903d6040823b01d206141b58311176a087c0b040df816e02f48ef8116817b02dc0ad806924c20a8c05e816501be08ec9cc808126ea05ac0b040df816e056c5fc8068817b02dc0ad919500d102de0d380bd27e602dc20e82b0817b11c420e803f016e03740db8ab315e603ec43d950108b2106a05bc0df016e4fcc0ad8196816f127423893b3090a4bbc27f83be80ff01fc12580bd022642cc139849908e202dc26193170ad6090c157822f021214a429b82d1096e15ac05e803f0442018ca469163104e13fc45d843e816f02f4a8e80bd022642cc139803f047a12ec23882a501ea03f448a82af0e8602dc168806308b22d5c08c8cb703c607ac5f9855d0b36177a07ec2af017a044c8598273082a126408140f580fe0a9405e8113216609cc11e8471082a126407a82af01fa116416880b70207511c092831a816f02f40c88243022642cc13984c1097611c403f824b082a126405b829d0e4a107c05592db2a4e0c6a055c84d0be6184c055844a81fb0a9411e824b017a0abc117874301fa0af427584db040a0acc63540fd99260f9464a40f5854a08f405e847100fe044c85982731fa20b4415784590e862d5c469817c80ff02f423880bd093202dc14e8bc3054a03d40d4812d055e02f408990b304e617cc01f80fd05a2018c22c84b700fe1e043bf88bd211210ac8ff84ff0c160844a7f40fd816e0d7411e84bb0e860a5c099880c81eb02f45e182a505fa03d41688191052103d605e811301fa0f4c07a82fd216609cc01f806308b2478c05e849917860a9496d82d906360abc0c283fb175103f60a984a10346147c28d94d300a61a0418c892d278e00a43b140f5817a044c14e825901fa0f4c0a984a10346147c28d94d300a60fdc3408319125a4f1c07a811e81fb0bf405e8113216609cc01f826109fe03f47e88cd105a20abc12184590e56029a07ec0fd04c237a405e84990a320bf45e182a5022642cc13980b7053a0ad414081850636022ca23857103824f1c8a082d1038a1164a5a83e902060a5c62f410382060e2c1d095150f010ad617e80bd0226160423d829184860abc1fd94bb1f290a0614080bd022642cc139863705210a0607e82611bd202f408990b304e60abc1408291a4622f3c22c82d085031264341862d09b60b6c1da82b507c5098607e811304c20bf405e849917860a9410192db0636061415783fb05220a0416c83051bc221ec11e822b25be1d0c5e6863721c50c160f281e90aba18dc313863119422e4c6498c971946171418242d9817a126496d831b022642cc13984151236138c5798cd1047a12ac23382430aca378a148c49906e6200c2ae85890b0a07945794281817a1264148828102ba246c31b8a6a850302f424c8bc3054a0abc11e822b0e863204341828104850a4615780bd0932378411e822b07b90a0639583fb0f1a3e52089c1130502056c1524281aa3a02f2110c0b7053a116434982d083ff145c961417fa93607fa076c089065102560c5801180220254155829105e600e4151809304a644044409275055a12dc16c867f0abe1d048f0409580220bcc01c829101da02040bf8181012a292c162842f05021cf4110409580220bcc14880ed02fe06040408725012a0b142178281044317f4a4b40958302020400882f3153e1e3c5078a290ede194416082c3253e473c13585d50d8e092c1e881f503fa0c5c2f58295012a21920bfc039012e1e3c4439175054d03b6148801105e600e41518383011e05fc11081c301da38a40ca8b99242e2e920bfc17f253e0e241c7885482ff1dbc851878f0fce0d8c04b408f8706091c0bf808e8523004414b82f284430044179829709762a7c12989771102168c40640ed8546062441982948023088412382a301aa0a44040818721fa1e1c008844f0555004683b82a32a32408400888d9055a03b4922429185460354110824700720a442068bbb055612ec2b281a907ae009486a829487af0244465921c84430a2411082a2800b00146a043d5800a350a1e9c0051c810f3e0028d3c878700147714377800a0dda1a6c005069906fe00281be8773001478d43b3800a3c4a1d8c0051df90a8e00282a2874b001476943a3800a3b421cac0051d850e460028ec6870b0014764435b800a3b6218ec0051db50c6e0028e42860f001476b423b800a08ea17ec0051c910b460028e4c858f001476642b1800a3ba2157c0051ca90a960028e46853b00146704275800a3b82139c0051c9509160028eca82cb00140b24243800a394a11ec0051ca108d60028f0283df0014780419b800a3c520cbc0051de905d60028f1882c7001477d4161800a058a0acc0051e21053e0028f24827f00147934139800a3bda09ac0051e39045e0028160822700147224101800a3bc207dc0051dd503e60028eee81ef001469f40ef800a0562072c005029d036e0028138817b) (ReplayFast.packedGroup 6 0x2c006819100450036053807f004605d434188f319a211c4006821921de04d411a874303120fec5f081e92971009e0118391014e01fc02284990d0606441638459004e1cf41c28093264e1e3c27f876f25b61c9c1ca4069816e01fa011c00b00460214071816101321d0c03a816500e601b403f8519011a01a404081a9280e0094574406980ea008c042809900d2059403f8399014502361f690ef26921d34a8381f1065606a418f8392810b01b40b080bf013101d628d807380e601d40b2407380da230c03980ef069a03c40d180f302a609dc042921905ce487a03ac06d1186020425292db047605842b2802305d201fa039c06d094a008c03f806901c603cc46192db02ca0204089823a80db008c03f803902c202cc03682a3082a024c52587870e4a546411d81950b120394011807f0166058403682a3082a00e40da806901261e1c12484bb0ece15843c78a0f0ca2175c1bb8a4b0d8e1ca44388a2900b21e2c85c888709fe46ec30883991e0d01b6059802300fe00e4039808101321cac17d8a3102ca061c0364073893e03bc1a68aa9025a1cd435b85d280db443c11d40598532093c160402b801603e2010c235058e0bec09a401980e60e0200bc089098a09f2005c00b0ad6005c05e807f014e4bbc25381a709fe162c00c8021068a03741da83b715b5008600580228033069c053940f0b72424c05982a3009e0efc08b4017804201b400b805900ea02840108fcf09864bb400b806d011a15ac16e80ab019202d4493802b003206a40ec8491051e43fc0b98228819312642b594de8157008426192ed05c23f3c055801700da002c0f980c9091203f2064c3f3126203f2050cfcf0156130c00580a113b502ae24c84c30ad615342a380b50b0902864e580fd0ec21d5454789bf122a278a03ac05900423f3c00b808b00da1264046856b11ae23fc146828b070606a415c82032a0223242a683ab077a0edc012890f11d2238c476835126de0f443b0881280b3008407080a100da15ac0468059051a06a4a808725215d01660108017098615ac02c81df03ca249c2d94059939603842c8891f072e217442d87ab0f8601643fb88b3137226c41ec80ab12d2078c03a834f137d02ae09781be80eb022c48381db1392250c098802502950166045856b0b2243fc0e881db03c6540499889cb13c626e44df87590679005e0108499098615ac54b847109c2064c19380210986126423884e1032615ac084827d00b21ac42458017019901660108499098615ac084806d039609ec28f847109c2064c055846104fa2a5c046864b0b9a172c02c90ff002e071c0e881e3068e0ed41c085430c864504064836e80b301b432585d10b961a94010808d0ad6002c1f6892307760ce419583e7027601d408d803700b2036ca8083470a8a114206dc08d030206a4048828d0e7e0c7c3c58953184a22fc12582350ef207ba055c1d30041028603680210016007c050847307620a5c00580050ad6130c54b84990072056c08090b3076604f40e682530f160fec3f490b902de0b040d482b90496540427f829f264e46ec22a80ab077103362b584c3152e0332050c00b00da008424c80a108c20ec2050c00b00da007c2b58021011a0aec159829713620a340d480a0819b0d1c27c82d481430b4ca80406da62e0086005809900da02cca2e84a50102008415180a10476063c96d90ad02ca13fc06d818906e9028600580210546517404080392a8a36fc08b839901de0d3409140218016506411d800b204e0594a2e808101de00848f880db01ce045a036c00b00720264046856b00da06d4151849f204e059417d8081035211042c5406d8c9a1a2c07182b307322c8a01acf751495005e87f81db03a5002e0c6801701ae51ac0e7806d006a002a00bc5d90dde132c04480a10ad64bc438c892328a6005c24f856b099602249788119065a145c92782ff08760ae48a240a1814217643a081cf0996420c8b9818b0a520334106818d096e11640b4948d023e20aa066c5d9011201bca0994530106248c25280cc814317640e780a100de514c49185750f210286086856b22e614a40c6820105e6020c05084a5078a5232086c2bb0bb21d040868083055a12dc54f812b8f1e047e443880c821b043408cc3330d6a248c2ec406d839e132c036827e80cf019c20c407d80722a7c3c7878b145222fc161912f00f903ae09f911b05bd036616f849b027e131406c80ea822701040954103898a44aa013c13d12be1e2c24790b9004e19aa07ac92303aa03d2054c193015212640ae40a9833a064ca1d80a905760ccc19a82b7079e1ad43a581930e86281463940fd803e25640da819a81f705843f5832280bb029c6a38047814e113407e8047010e03ec119836b030a029c9d292cb03da06f42b28c47253d011e07e8047010e0c2c07d80a7274a4b2c02e81f9211e1f7c3e68251041103f60dc92cb04c6029c9d2828300ca09c207dc0bb014d03362658212810f033435886a30d6a1acc35580a7010e0a8426287fb0101037e0ad81b8819b029c254808709060204142819f183a44e49d081b10e7a006c0668485090e519406f8402819b120c0408285183a005c05381b12742067ca0380810e7a03eca4b80cd07960f243718359064103369e6838107d6033207dc0810e7a100a07ac3f10195037e13e80c102f1)))) (q (q (ReplayFast.packedGroup 6 0xde00280d5000e0aec02a81508057002401182830482000c2184027894a0f32003c0050016009c003803d005601ac1078417006e010c0dd4037800a0024035802304664b3401b402b800a00f4003802b004e03540048023046e0cec2b2825f1b8602040c3809f084900f600280070056009c06a800900461a1411b833706760c542b2825f084a47744409175052628fc0408187013d001e015803d0046001ca0b8236807b00ac0058023000e08dc34280430449001e01e8063082e00ac013800b222200242b2803f000e020201fc009007207e401f842522021f943b8809702be4b3a01fc00501aa1a141328128807b00ac013800b066e1a1401e804303f500f60118223259a2e0410a9375010100ae15d80550012008c0da802b082e0ab4940845b042a21f48808032805700240da802700164444011802b007a091caae8232807b00240da80390aca00f40fa90c90682061c14a908b010100f6004846f22864a0401bc341037100ae00481b5004e008c0158223055a0d042378a21042900ae00481b5004e0aec02a8023005600cc3c78a0f0682116c123402b804e00140048203036a03540158231052900ae011802b25020902015c2bb00aa4084439845a804f002c10d841700c6009c004800b01f60aac015955d03d900ae00280090016008c11680d5000e0204206802b21aa0a0a015c0090046060a013c00b0436018c20b8685004e010c06c4027800a002c03581ed004608b49668b8108120a0a00ac00d075a0012004c0052892005400480270056001200ac00900460d940d7800b05c600dc106801504f203a4031841700160b8c25d8565007900de002836100160b8c06a8009035e4ba41498303239d002601b80810046477c1b2800b05c60024106803f002a09e201fc41700160c941714009800a00248ef80370102008c1b2800b05c612ec1b580d505ae4ba41bc8293059e26ec1a44037800a00248ef82bb00aa00dc1068d850f064aba01bc00523be008c1b2800b05c6159406a825f147e0a4c1b0843322e90026002800901a2559c0028027001200ae55d800500160344986804d0046020401f803722220204026805100ae018402481ed00560aaa030c0230466088c210824680930dac2b280492a19015e0dc829508420852024c7bb0f721dbc137801308ed00fe11b832306764dd41874037800a03449748293229a06cc040804d00a200dc011802d006a08cc120824700c2473a01ac36b0aca09b43ef87e10f9a1ee40b68171030a003c0dc8295102e1784056402d845a0a0c0c2823880570cbc0bb4009800a00ac1068063082e009c1bf802306ca002c1718565096a035400a82790012062c22c824d035e097c6e1810b01010026015820d00160b8c00a827900460d9415d8055001a145c24f8167005a21ec41c800903cd00b628b8063082e06a4040830d087206ba00ac005041a008c1b28565096a005406a82bb00aa015a00ac417031600fc22c8767106a062c22c803f004e0dfc031841700460d941268767035e21cc40d91bb04be13fc00a80811f2a0d82015c00501aa00148a6800b05c60d849a49458804f01741b0805d0d0a002c19f82e28047001406a81548043003400283ad03ad007ea0a8004803b00941ba400d81120016006800500464ebc03f8039088253a2006c0050a36008c0d188930abe21ec005846d27fa11c491d83b30762007c154814e800b00340118005093202a49f9851708d601fc0168b51003a49ac2f883b9025a008200ec00527f2008a006c005004611ac25b8417001a0014005851728322d442ea801d07460e54935856523720e9200ec51716a2175401193f300fe00e4a0c8499004a0074048878f0f0e283c6f6855f23ad007601193f300fe5064012851716a242cc013801d24d60ec2013d26b020100762ea8063007212dc011849904a255343c787870f1628a43e79089117e082c03d8145020e155c2ae8529088e0b0433b822b0c62302a006c0230d1200140698022800b0014a8e8022800b0014122800d00fe00741d98027116e008c238821903de065c3c78a2907522d0c0cd4027804a0624a0381ee803b0014122800b02b2003403f81970082008c24c8a9f14961e3c392876f288e0c7466d8340801b008c05380b707650016011800d000a0ec4034800d000a0ec41c880490046002c0b1841509320d041768306800b003400e8005004601140058499153e1e3c3c38a4b141e1c9492f8027074600ac036817508b237b42af803480db03dc1e78023093204fc17d80b9035204b4a80848f06a9009e0118499008a292c3929447153e1e1c20a84bb2a321d9c1ca855f2a0206a41ad82fb07850016005802307aa00140a78045082a126425d8a9f05661e3c3c5919b052e1dbc85c855f0aca085c136826b04ea04041b381f7011606540e092db288e05ec960847109fe14640e2801b237602bc8a083b90baa08a4260811d278e0c4c1a1401d801a002c011807f003a053c20e810100ca007a006c027001a008c053807f0c9a01b40c8813880db11640318045082a4a940d29561264e1e1c0a4810501fe140c12d8cf70ec9003601380a700fe512c022864d082a0034031845924262a7c0d29561264e1dac3c78787049e09540a380ff0a02140c3b790890eca171c2f3886521ba111437489fb111a0dc494f400d804e) (q (ReplayFast.packedGroup 6 0x129400b8015000a022400e802700a21cf433290ef0b0202040148b1116262c645698599031201ea014c0110326022c25280170112007400a805b17da00d2013c04900a200540028011094a161c2c2822b03021994a0b8199012a051497c878b117e0e8410d81fb0e862fb402d8b18803b12940088193011602242558049002e00840288015000a14a400e85870b0a08ac0c087250e7a198433294170102025402280970f1e1e1c514880b2112009c02d81e903ca00a41fd81fb08b24bf2014cb89185e4f2c1ce814d17d5009e5878b151632109c97e821b0e8607ea00ec051094a00440c9808b0112012428b84ff005214a42558017002a001401c80ab003a00c4026845900fa0a9c12380250e8601746b0954d0102009c0fa405d82560082026c4a5002e02240248021055a07ec1118415024900c6018804d055900c600a80050072129497e8827224a2afc018807c803b01ec10d801d055501460088193094a033c2b580510115013600a932700090056026805c800b00443418193002a011c008868306c2064c00a82e30e86001410684b702ce0084013808107f62c34406404f8c7218dc03b404396ae18ac31086350c722dac5b78b7716061b04306835704a20da2015c4a5288e01a48778576800b004405c852903260124341836102ce12940218099012600141498015011602a417180890c16187c30987430abe169c05e94a703ba00aa021c0110d060d840b3804180221294024800b018e064c04580a90c3e184c05e94a703d200b2008c04d002100be2528487091e19243238947010a028401240118022002c1c180870e7a09a4017804700860102023c02106c20b8c03281ae80870ebc021404180221cf4134802106be0dec0dd8297042e1dd4153402f91860046026802f0022011c04080358042002c171807b007206240898097045a1e3c21480ac805f0134040833f0022011c1b0802100e6062445b878f0ede044c94f822506ce02b2000c189116e1e2c89688bf0f1e1f3c18582510002082c08a842706f9004e009801f88e20342009c00b001a004404180190556062c04a807d153e1e3c50786510baa004c04080750696091c055801b005e089a009c021001601f40208a4b153e1e3c50786510d8e1dbc44382cb05920aac1c18297211e12ec4069175002607f4456919a801b007c04180a524c200340278090801b01f404f824700160aac01d806d004200440fa81f904a2018c156803d0092026404980af052606cc8e780350fbe428c04084a703521f3443987e7001a082415f830907ea0f1a031c1f900fa027c12380e90076008420b80630ed21f7c9c940a5803e498400c40a3894a048204ec01101bd023625280ca811711fc17c40279636009a002c005018d00ce14b8032810b004416640038022000a028c051152d01f6008829480f700441414073802209c2038c0110481018600881b880af004414340558022099a003c01100de001a002c0cd0009014e01080b700de008601080330106017402b8011010a009497c8033004201ec005807d082a176a010c0530092030400580330106129402483fd0c92191c04580550af2213405381a10e6e029406380c900421bfc03840538066020c02e8057002202140058069015a02ac0ca807d13ea00a4a03823f03120202019c053006e00cca0c807a8067014c01b926100ae014c01b8157001601f425d8011010a0d048cc8033082e06cc3c78073110e028c1498463202e02ca029c08d00de02dc046404d807e23ca008c0530022013494082ac809b014c008800b04360134106841522220e9c1118565233501360088053013a4a4c04182ac8023459c026806101060042030c1a30092014c06980a9094253a428d861304220c0405e405380c20134968801103460184029800b087a020c28d815329d21d8c53e821110f60e7c05e8029240a081a030c43d2502035404184a50346002c28d81530942407ca28858700c245b4aa140d58022013602680908023062c28d80108033020c162400d801a0062002c0f50009034e0bf8004802f005c00240d19e120012067c0ed00090336006848a819700341724007800e0e6a064c007086d031e006820481830f0400240bf800e049a05ec00d08ad02ee003853c81731c1c00240a5800e029205bd4af000902d69c580048167191400240af87de0012056ce290009020e0028007010502aea9480048153309c00240a7801a0a82051d18f00090286a3c8004813f02ec0024099a5d20012049d14d0009024655d8004811b001c179408b800e0bba044c00d04f90216003826280ff001c345407d800e095a03dc007043901d6003828c80e7001c100406f81ae0012036c0cf000901ae063800480d3070c00240618392001202dc0c10009015e003816880a3132c00240498992001201fc4c5000900f60378004806f040c002402d880e00ae015875b0eaa1d84657402b80561d643af8cd2805732ac3a88cac8047001c1454009800a46640d980c70196016c149807c800f547400280d5000e13240a0806f2702526c15d805505e2001406a8007229a06cc9748293001600240118081006e000c015802d047212ec175878f22021dbc8e7826b0466004c4c3855f007a08dc0da9431048d00f6002800d057601546c2825d081e526c26480d5094a09dc13e82f905e9) (ReplayFast.packedGroup 4 0x34c0d5941724260a22000c0110d06005c2b88015000a00e40078081282e0004019808e8003000400e82070c16005400280170ae2003c0408003116e1e1c84480310ada121400881930116014425283550c42187c0639111026e0bdc2bd841303f500760008031002e15bc24280110326022c05e808d01450006a0b8015000a008400b8571001e020400188b70f1644b43c390770072157c2428051004e00d4a25801d00021164119820f150a00f40144035812a091c0fa84ff0095009e00a8005116e1e3c5148026801f008400b856d0ade00440c9808b02860274018873d0b1213fc22f80110326005c2b7808b0ada050c010842f0ae200540028025004200e497c896f0f1e1e2c3b7912d006a043c007908e806b008403c8aea8063005c2bf857d17d2005400280170afa505c04a855f010200d420a8de6805306cc0dd804100d5009e010806127960fec039401d80424be43c78a29003a015c038806100b209449e580c300be2a4a00ec021082a0004119834103d9005e00881930116129400b8015000a022400e80270a2e12ac02880290b16060445b803105560a9c3a1805c8063004400a80050326022c25280170112012400e802709fe00a42c58181004222dc3c590b90f1e221c01c84ab00a246ec10d80c503f500a600881930116))) (q (ReplayFast.packedGroup 3 0x8c52592cf27960bec392836707ea1d7c033808080070004001803700120d8418a837b0161000e001800f80020012001c2a7016a014c00082a7000e00fc068806f08aa0034001400980020032002c01f0105000e00580eb1f4a3ab40048f648003000400191f10dde1bb419880510022001c34180d306a60d7c05d82890e8611640078005005a013c39e86650135001600880bb00a20d4c37786af0d421bcc00a8005017e102c39e802f0221003e000801100a2000c8f8868301a60a2422c835306be1d0c00a800500a6015437786ed0de6193414d85770056010c0f081dd004a2e1a001c00100221a0c00a800500a6) (q (ReplayFast.packedGroup 2 0x2740118435162e006c0558025045631245d98c5703d21d6461940098002020c006800b008e55740c540058002001400480370002002c0018a9f0f1e221c14b815b22ea004c7eb4009806e0004006800b0006003c7548065002639fa003c053000200140c58a9f0f1e1dbc514807d0076000c003801303ea) (ReplayFast.packedGroup 1 0xa60014000849f00050006000800d000e0062001c00500120004001807f001a002c28b81ff08de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39042 : (runProg 6 (evenMask 217) (s39042,get4 s39042 0) p39042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h22 h38 h46 h52 h55 h56 h80 h85 h108 h110 h116 h119 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7649,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4414,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1630 u16 16),(R Z5333 u112 112),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u116 Z2583 116),Z6539,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u4 Z165 4),Z3820,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1139,(R Z4622 u112 112),Z1139,Z1139⟩,⟨(R u101 Z1893 101),(R Z5649 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R u55 Z2831 55) u56 56),Z6950,(R (R u55 Z2831 55) u56 56),(R (R u55 Z2831 55) u56 56)⟩⟩,⟨⟨Z469,(R (R Z4024 u8 8) u112 112),Z469,Z469⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4795 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2126,Z6066,Z2126,Z2126⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7118,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z671,Z4242,Z671,Z671⟩,⟨(R Z1499 u85 85),Z4912,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2374 110),Z6274,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3352,Z7317,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7696 u128 128),(R u65 Z24 65)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5436 u22 22) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2679 116),Z6610,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R u21 Z1162 21),(R Z4672 u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1937 101),(R Z5739 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2930 121),Z6989,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z507,(R Z4064 u22 22),Z507,Z507⟩,⟨Z1357,(R Z4820 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2159 108),(R Z6100 u128 128),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3150 121),Z7149,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4298 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1528,(R Z5066 u112 112),Z1528,Z1528⟩,⟨Z2395,Z6382,Z2395,Z2395⟩,⟨Z3413,Z7357,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7745,(R u1 Z40 1)⟩,⟨(R u91 Z971 91),(R Z4528 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,(R (R Z5477 u22 22) u56 56),Z1787,Z1787⟩,⟨(R u116 Z2696 116),Z6884,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z335,Z3927,Z335,Z335⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4720 u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1985 101),Z5788,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2948 57),(R Z7035 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R Z4846 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2251 108),Z6158,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3211,(R Z7214 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z751 80),(R Z4328 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1546,Z5126,Z1546,Z1546⟩,⟨(R (R Z2460 u16 16) u44 44),Z6462,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3456,Z7507,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u116 Z1030 116),(R Z4576 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1846 108),Z5532,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2790,Z6909,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z399 80),(R Z3996 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1242,(R Z4762 u8 8),Z1242,Z1242⟩,⟨(R Z2058 u112 112),Z6032,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2981 121),Z7065,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z628,Z4180,Z628,Z628⟩,⟨(R u91 Z1425 91),(R Z4882 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2287 37),Z6224,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3283,Z7252,Z3283,Z3283⟩⟩,⟨⟨(R u80 Z809 80),(R Z4364 u22 22),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1580 91),(R Z5189 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z6499,Z2560,Z2560⟩,⟨Z3522,(R Z7538 u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7657,(R u1 Z9 1)⟩,⟨(R Z904 u22 22),Z4424,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u80 Z1640 80),Z5381,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2592,Z6560,Z2592,Z2592⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3825,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1143 u85 85),Z4646,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1897 101),(R Z5668 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u116 Z2904 116),(R Z6958 u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z478,(R Z4032 u8 8),Z478,Z478⟩,⟨Z1307,(R (R Z4801 u8 8) u22 22),Z1307,Z1307⟩,⟨(R (R Z2140 u44 44) u46 46),Z6070,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z3112 57),Z7125,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,(R Z4256 u22 22),Z688,Z688⟩,⟨Z1504,(R Z4955 u22 22),Z1504,Z1504⟩,⟨(R (R u110 Z2378 110) u112 112),Z6354,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,⟨Z3373,Z7335,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7704 u128 128),(R u65 Z28 65)⟩,⟨Z933,(R Z4498 u56 56),Z933,Z933⟩,⟨Z1728,(R Z5444 u22 22),Z1728,Z1728⟩,⟨(R u116 Z2684 116),Z6619,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u55 Z1168 55),Z4690,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1941 101),(R Z5749 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),Z6996,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z511,Z4080,Z511,Z511⟩,⟨(R u91 Z1378 91),(R Z4826 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6114,Z2170,Z2170⟩,⟨Z3169,(R Z7171 u128 128),Z3169,Z3169⟩⟩,⟨⟨(R u110 (R u80 Z713 80) 110),Z4306,(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨Z1534,Z5078,Z1534,Z1534⟩,⟨Z2406,(R Z6398 u128 128),Z2406,Z2406⟩,⟨Z3433,Z7365,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z7767 u128 128),(R u1 Z44 1)⟩,⟨Z985,(R Z4540 u56 56),Z985,Z985⟩,⟨Z1799,(R (R (R Z5490 u22 22) u56 56) u112 112),Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z6890,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z349,(R Z3978 u8 8),Z349,Z349⟩,⟨Z1228,Z4728,Z1228,Z1228⟩,⟨(R u101 Z1997 101),(R Z5851 u112 112),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2953 57),Z7042,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z579 4),Z4136,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u27 Z1397 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6178,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7230,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4338 u22 22),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1550,Z5137,Z1550,Z1550⟩,⟨(R u121 Z2516 121),Z6475,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3465,Z7513,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3780,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4584,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5547 u56 56),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2797,Z6918,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z411 1),(R Z4002 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1247,(R Z4767 u8 8),Z1247,Z1247⟩,⟨(R Z2062 u112 112),Z6045,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7085,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4194 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1450,(R (R Z4888 u8 8) u112 112),Z1450,Z1450⟩,⟨(R u37 Z2296 37),Z6246,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3321,Z7262,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z817 80),Z4375,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u91 Z1590 91),(R Z5208 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u52 52),Z6503,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3546,Z7558,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7666 u128 128),(R u1 Z16 1)⟩,⟨(R Z909 u22 22),(R Z4444 u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1654 u128 128),(R Z5423 u22 22),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2618 u52 52),(R Z6568 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3837,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1147,(R Z4656 u112 112),Z1147,Z1147⟩,⟨(R u101 Z1902 101),(R Z5704 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2916 57),Z6974,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z482,(R Z4040 u8 8),Z482,Z482⟩,⟨Z1331,(R (R Z4805 u8 8) u22 22),Z1331,Z1331⟩,⟨(R u108 Z2147 108),Z6082,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3132 121),Z7132,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4268,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1512,Z4978,Z1512,Z1512⟩,⟨Z2382,Z6363,Z2382,Z2382⟩,⟨Z3380,Z7343,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,Z7724,(R u65 Z32 65)⟩,⟨(R u27 Z938 27),Z4510,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1737 u38 38),(R (R Z5457 u22 22) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2688 116),(R Z6628 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3877,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4704,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5760,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u121 Z2939 121),Z7004,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4106 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),Z6132,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u110 Z3192 110),Z7180,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4314 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1538,(R Z5091 u22 22),Z1538,Z1538⟩,⟨(R Z2429 u112 112),Z6451,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3439,Z7374,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7788,(R u65 Z68 65)⟩,⟨(R u4 Z1001 4),Z4548,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1815,(R Z5502 u22 22),Z1815,Z1815⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),Z6896,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z382,(R Z3984 u8 8),Z382,Z382⟩,⟨Z1234,(R Z4752 u8 8),Z1234,Z1234⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5871 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2973 121),Z7048,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4148,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1401 27),(R Z4859 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),Z6191,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3267,Z7238,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z760 80),(R Z4348 u22 22),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1554 27),Z5156,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),(R Z6491 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3496,(R Z7521 u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z4594 u112 112),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5582 u56 56),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2803,Z6923,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),(R Z4008 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1251,(R Z4781 u8 8),Z1251,Z1251⟩,⟨(R u57 Z2074 57),Z6054,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7092,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4212,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1462 21),(R (R Z4898 u8 8) u56 56),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6253,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3327,(R Z7271 u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4382,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u91 Z1597 91),(R Z5221 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),Z6522,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3563,Z7634,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7688,(R u65 Z20 65)⟩,⟨Z921,Z4460,Z921,Z921⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5430 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u119 119),Z6590,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R u55 Z1155 55),(R Z4664 u112 112),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z5734 u56 56) u112 112),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2924 57),Z6982,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z497,(R Z4048 u8 8),Z497,Z497⟩,⟨Z1353,(R (R Z4812 u8 8) u22 22),Z1353,Z1353⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6092,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z3142 121),Z7140,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4286 u112 112),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1521 u22 22),Z5059,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2388,Z6370,Z2388,Z2388⟩,⟨Z3388,Z7350,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3670,Z7736,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u27 Z954 27),Z4520,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,(R Z5463 u22 22),Z1762,Z1762⟩,⟨(R u116 Z2692 116),(R Z6705 u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z331,Z3891,Z331,Z331⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z4712 u56 56),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u37 Z1971 37),Z5778,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2943 121),Z7013,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4114,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z4838 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z6139,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3202,Z7204,Z3202,Z3202⟩⟩,⟨⟨Z739,(R Z4322 u22 22),Z739,Z739⟩,⟨Z1542,Z5118,Z1542,Z1542⟩,⟨(R Z2433 u112 112),Z6455,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3446,Z7501,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3757,(R Z7811 u128 128),(R Z87 u68 68)⟩,⟨(R u116 Z1019 116),(R Z4564 u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u4 Z1822 4),(R Z5506 u22 22),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2781,Z6905,Z2781,Z2781⟩⟩,⟨⟨Z389,(R (R Z3991 u8 8) u22 22),Z389,Z389⟩,⟨Z1238,(R Z4757 u8 8),Z1238,Z1238⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5919,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2977 121),Z7057,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z619,(R Z4174 u56 56),Z619,Z619⟩,⟨(R u91 Z1421 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6203,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3274,Z7245,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4356 u22 22) u56 56),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1564 27),(R Z5175 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2548,Z6495,Z2548,Z2548⟩,⟨Z3515,Z7528,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3814,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1135,Z4612,Z1135,Z1135⟩,⟨(R u101 Z1889 101),(R Z5601 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u56 56),(R Z6931 u128 128),(R (R u55 (R Z2827 u53 53) 55) u56 56),(R (R u55 (R Z2827 u53 53) 55) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4786 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),Z6060,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3074 u52 52),Z7110,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z666,(R Z4228 u112 112),Z666,Z666⟩,⟨(R Z1494 u85 85),Z4905,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),Z6258,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3337,Z7309,Z3337,Z3337⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4400,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1615,(R (R Z5320 u22 22) u112 112),Z1615,Z1615⟩,⟨(R u116 Z2578 116),Z6534,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3572,(R Z7642 u128 128),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7651 u128 128),(R u1 Z5 1)⟩,⟨Z883,Z4416,Z883,Z883⟩,⟨(R Z1631 u16 16),Z5338,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2585,Z6540,Z2585,Z2585⟩⟩,⟨⟨(R (R u4 Z166 4) u8 8),Z3822,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1140,(R Z4624 u112 112),Z1140,Z1140⟩,⟨(R u101 Z1894 101),(R Z5656 u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u116 Z2897 116),Z6951,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z471,(R Z4026 u8 8),Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4798 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2137,Z6067,Z2137,Z2137⟩,⟨Z3105,Z7119,Z3105,Z3105⟩⟩,⟨⟨Z676,Z4244,Z676,Z676⟩,⟨Z1500,Z4915,Z1500,Z1500⟩,⟨(R u110 Z2375 110),Z6276,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3353,(R Z7319 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7697,(R u65 Z25 65)⟩,⟨Z930,Z4472,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5439 u22 22) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2680 116),Z6612,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z4680 u56 56),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1938 101),(R Z5743 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2931 121),(R Z6991 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z508,Z4066,Z508,Z508⟩,⟨Z1358,(R (R Z4822 u8 8) u56 56),Z1358,Z1358⟩,⟨(R u110 Z2160 110),Z6102,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3155,(R Z7151 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u110 (R u80 Z710 80) 110),(R Z4300 u56 56),(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨Z1530,(R Z5069 u56 56),Z1530,Z1530⟩,⟨Z2398,Z6383,Z2398,Z2398⟩,⟨Z3415,Z7359,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7747 u128 128),(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z4532,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,(R (R Z5481 u22 22) u112 112),Z1788,Z1788⟩,⟨(R u116 Z2697 116),Z6885,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4722,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1986 101),(R (R Z5847 u56 56) u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2949 57),Z7037,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,(R Z4130 u22 22),Z560,Z560⟩,⟨(R u91 Z1393 91),(R Z4847 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),Z6160,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u55 Z3219 55),Z7227,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4330 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1547,Z5129,Z1547,Z1547⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6463,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3460,Z7509,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3764,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 Z1033 116),Z4578,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 Z1847 116),(R Z5538 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2792,Z6912,Z2792,Z2792⟩⟩,⟨⟨(R Z402 u68 68),(R Z3998 u8 8),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1243,(R (R Z4764 u8 8) u56 56),Z1243,Z1243⟩,⟨(R Z2059 u112 112),Z6034,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z2982 121),(R Z7067 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z630,Z4186,Z630,Z630⟩,⟨(R u91 Z1427 91),(R (R (R Z4885 u8 8) u56 56) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2290 37),(R Z6230 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3289 u56 56),Z7254,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u80 Z811 80),(R Z4366 u22 22),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,Z6500,Z2561,Z2561⟩,⟨Z3524,Z7541,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,(R Z7659 u128 128),(R u1 Z10 1)⟩,⟨(R Z905 u22 22),Z4428,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u80 Z1644 80),Z5389,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2594,(R Z6565 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3830,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1144 u85 85),Z4648,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1898 101),Z5671,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2909 u119 119) u128 128),Z6971,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨Z479,(R (R Z4034 u8 8) u56 56),Z479,Z479⟩,⟨Z1324,(R (R Z4802 u8 8) u22 22),Z1324,Z1324⟩,⟨(R (R Z2143 u44 44) u46 46),Z6071,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z3117 57),(R Z7127 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4258,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1506,(R (R Z4962 u22 22) u56 56),Z1506,Z1506⟩,⟨(R (R u110 Z2379 110) u112 112),Z6358,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,⟨Z3375,Z7338,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7707,(R u65 Z29 65)⟩,⟨Z934,(R Z4500 u56 56),Z934,Z934⟩,⟨(R Z1734 u38 38),(R Z5452 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2685 116),(R Z6625 u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨Z1180,Z4692,Z1180,Z1180⟩,⟨Z1958,Z5750,Z1958,Z1958⟩,⟨(R u121 Z2935 121),Z6998,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,⟨(R u91 Z1379 91),(R Z4827 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,Z6122,Z2181,Z2181⟩,⟨Z3173,Z7174,Z3173,Z3173⟩⟩,⟨⟨Z714,Z4308,Z714,Z714⟩,⟨Z1535,Z5079,Z1535,Z1535⟩,⟨Z2407,(R Z6400 u128 128),Z2407,Z2407⟩,⟨Z3434,Z7367,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7771,(R u1 Z45 1)⟩,⟨Z989,Z4542,Z989,Z989⟩,⟨Z1812,(R (R Z5491 u22 22) u112 112),Z1812,Z1812⟩,⟨(R (R Z2748 u85 85) u119 119),Z6891,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z350,(R Z3979 u8 8),Z350,Z350⟩,⟨Z1229,Z4732,Z1229,Z1229⟩,⟨(R u101 Z1999 101),(R Z5852 u112 112),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2954 57),Z7043,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4140,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1398 27),(R Z4856 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),Z6186,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3260 u128 128),Z7233,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4342 u22 22) u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1551,(R Z5144 u56 56),Z1551,Z1551⟩,⟨(R u121 Z2519 121),Z6482,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3489,Z7514,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3782,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4586,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1855 108),Z5550,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2800,Z6920,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z415 1),(R Z4004 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1248,(R (R Z4769 u8 8) u22 22),Z1248,Z1248⟩,⟨(R Z2063 u112 112),Z6046,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7086,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4198,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),(R Z4893 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6247,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3322,(R Z7264 u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z820 80),Z4376,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u91 Z1591 91),(R Z5211 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u52 52),Z6504,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3547,(R Z7560 u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7679,(R u1 Z17 1)⟩,⟨Z910,(R Z4454 u56 56),Z910,Z910⟩,⟨Z1659,(R (R Z5424 u22 22) u112 112),Z1659,Z1659⟩,⟨(R u116 Z2623 116),Z6570,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3839,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1148,(R (R Z4658 u56 56) u112 112),Z1148,Z1148⟩,⟨(R u101 Z1903 101),(R Z5713 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),Z6977,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z483,(R Z4044 u8 8),Z483,Z483⟩,⟨Z1344,(R (R (R Z4806 u8 8) u22 22) u112 112),Z1344,Z1344⟩,⟨(R u110 Z2148 110),Z6083,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z3136 121),Z7134,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4270,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1513,(R Z5008 u56 56),Z1513,Z1513⟩,⟨Z2383,Z6364,Z2383,Z2383⟩,⟨Z3382,Z7344,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R Z7726 u128 128),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4512,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,(R (R Z5460 u22 22) u56 56),Z1759,Z1759⟩,⟨(R u116 Z2689 116),Z6678,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3879,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4706,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u37 Z1962 37),Z5767,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),Z7006,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4108 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),(R Z4835 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z6134,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3193,Z7185,Z3193,Z3193⟩⟩,⟨⟨Z724,(R Z4316 u22 22),Z724,Z724⟩,⟨Z1539,(R (R Z5098 u22 22) u56 56),Z1539,Z1539⟩,⟨(R Z2430 u112 112),Z6452,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3441,(R Z7376 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R Z7790 u128 128),(R u65 Z69 65)⟩,⟨(R u4 Z1003 4),Z4550,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1817,(R (R Z5503 u22 22) u56 56),Z1817,Z1817⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),Z6898,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z383,(R Z3986 u8 8),Z383,Z383⟩,⟨Z1235,(R (R Z4753 u8 8) u22 22),Z1235,Z1235⟩,⟨(R (R Z2033 u8 8) u38 38),Z5872,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),Z7050,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4162 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1402 27),(R (R Z4861 u8 8) u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2269 108),Z6194,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3268,Z7239,Z3268,Z3268⟩⟩,⟨⟨Z765,(R Z4352 u22 22),Z765,Z765⟩,⟨(R u27 Z1558 27),(R Z5165 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,(R Z6492 u128 128),Z2537,Z2537⟩,⟨Z3508,Z7522,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z4596 u112 112),Z1132,Z1132⟩,⟨(R u37 Z1878 37),(R Z5583 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2804,Z6924,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),(R Z4010 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1252,(R Z4782 u8 8),Z1252,Z1252⟩,⟨(R u57 Z2076 57),Z6057,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7107,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,Z4220,Z647,Z647⟩,⟨(R u21 Z1467 21),(R (R Z4899 u8 8) u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2313 101),Z6254,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3328,Z7284,Z3328,Z3328⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4384,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u91 Z1598 91),Z5276,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),Z6524,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3564,Z7635,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7689,(R u65 Z21 65)⟩,⟨Z922,Z4464,Z922,Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5431 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2674 116),Z6592,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨(R u55 Z1157 55),(R Z4666 u112 112),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1934 101),(R Z5735 u112 112),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2926 57),Z6983,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z501,Z4051,Z501,Z501⟩,⟨Z1354,(R Z4813 u8 8),Z1354,Z1354⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6097 u128 128),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z3143 121),Z7142,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4288 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1525 u22 22),Z5060,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2389,Z6371,Z2389,Z2389⟩,⟨Z3390,(R Z7352 u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3689,Z7738,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z964 91),Z4522,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1763,(R Z5467 u22 22),Z1763,Z1763⟩,⟨(R u116 Z2693 116),(R Z6706 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z332,(R Z3895 u8 8),Z332,Z332⟩,⟨Z1201,(R Z4714 u56 56),Z1201,Z1201⟩,⟨(R u55 (R u37 Z1972 37) 55),(R Z5784 u56 56),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 Z2945 121),(R Z7015 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R (R Z4842 u8 8) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z6140,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u110 Z3203 110),Z7205,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4323 u22 22),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1543,(R Z5120 u112 112),Z1543,Z1543⟩,⟨Z2443,Z6456,Z2443,Z2443⟩,⟨Z3447,Z7502,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7816 u128 128),Z88⟩,⟨(R u116 Z1022 116),Z4570,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u4 Z1825 4),(R Z5507 u22 22),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2783,Z6906,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z3992 u8 8) u22 22),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1239,(R Z4758 u8 8),Z1239,Z1239⟩,⟨Z2047,Z5943,Z2047,Z2047⟩,⟨(R u121 Z2978 121),Z7058,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,(R Z4175 u56 56),Z621,Z621⟩,⟨(R u91 Z1422 91),(R (R Z4876 u8 8) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6204,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3276,(R Z7247 u128 128),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z805 80),(R Z4358 u22 22),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u27 Z1565 27),(R Z5176 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2551,Z6496,Z2551,Z2551⟩,⟨Z3517,(R Z7530 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3816,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1136,Z4616,Z1136,Z1136⟩,⟨(R u101 Z1890 101),Z5616,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u56 56),Z6947,(R (R u55 (R Z2828 u53 53) 55) u56 56),(R (R u55 (R Z2828 u53 53) 55) u56 56)⟩⟩,⟨⟨Z455,(R Z4018 u8 8),Z455,Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4787 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),Z6062,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7113,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z668,Z4232,Z668,Z668⟩,⟨(R Z1495 u85 85),Z4908,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2361 110),Z6260,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3339,Z7310,Z3339,Z3339⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4406 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1621,(R (R Z5323 u22 22) u56 56),Z1621,Z1621⟩,⟨(R u116 Z2579 116),Z6536,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3574,Z7643,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7652,(R u1 Z6 1)⟩,⟨Z887,Z4418,Z887,Z887⟩,⟨(R Z1632 u16 16),Z5339,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2586,Z6550,Z2586,Z2586⟩⟩,⟨⟨(R (R u4 Z167 4) u8 8),Z3823,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1141,(R Z4634 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1895 101),(R Z5659 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2898 116),Z6954,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z472,(R Z4028 u8 8),Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4799 u8 8) u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6068,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z3106 57),Z7120,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z677,Z4252,Z677,Z677⟩,⟨Z1501,Z4918,Z1501,Z1501⟩,⟨(R (R u110 Z2376 110) u112 112),Z6282,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3359,Z7332,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z7700,(R u65 Z26 65)⟩,⟨Z931,(R Z4486 u112 112),Z931,Z931⟩,⟨Z1712,(R Z5441 u22 22),Z1712,Z1712⟩,⟨(R u116 Z2681 116),Z6617,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z297,Z3863,Z297,Z297⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4684,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5747 u56 56),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2932 121),Z6992,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,Z4074,Z509,Z509⟩,⟨(R u27 Z1363 27),(R Z4824 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 Z2161 110),Z6106,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨Z3158,Z7164,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z711 80),Z4302,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1531,Z5071,Z1531,Z1531⟩,⟨Z2401,Z6384,Z2401,Z2401⟩,⟨Z3418,(R Z7361 u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,Z7760,(R u1 Z42 1)⟩,⟨(R u91 Z977 91),Z4536,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1789,(R Z5487 u22 22),Z1789,Z1789⟩,⟨(R u116 Z2699 116),Z6887,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z347,(R Z3974 u8 8),Z347,Z347⟩,⟨(R (R Z1226 u8 8) u56 56),Z4724,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1988 101),(R (R Z5849 u56 56) u112 112),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2950 57),Z7039,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,(R Z4132 u22 22),Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z4849 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),(R Z6166 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3234,Z7228,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z753 80),(R Z4332 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1548,(R Z5134 u56 56),Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z6464,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3462,(R Z7511 u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u68 68),Z4580,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1849 108),Z5540,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2794,Z6914,Z2794,Z2794⟩⟩,⟨⟨Z406,(R Z3999 u8 8),Z406,Z406⟩,⟨Z1245,(R Z4765 u8 8),Z1245,Z1245⟩,⟨Z2060,Z6038,Z2060,Z2060⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7083,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z634,Z4188,Z634,Z634⟩,⟨Z1446,(R (R Z4886 u8 8) u112 112),Z1446,Z1446⟩,⟨(R u37 Z2291 37),(R Z6232 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3317,(R Z7256 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z814 80),(R Z4368 u22 22),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),Z6501,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3525,Z7543,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3604,Z7662,(R u1 Z11 1)⟩,⟨(R Z906 u22 22),Z4432,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u80 Z1646 80),Z5416,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u55 Z2606 55),(R Z6566 u128 128),(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R Z1145 u85 85),(R Z4652 u112 112),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z5689 u56 56) u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2914 57),Z6972,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z480,(R (R Z4036 u8 8) u56 56),Z480,Z480⟩,⟨Z1329,(R (R Z4803 u8 8) u22 22),Z1329,Z1329⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6072,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z3118 57),Z7128,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4260,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1507,Z4968,Z1507,Z1507⟩,⟨(R u110 Z2380 110),Z6361,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3376,Z7340,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7709,(R u65 Z30 65)⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨(R Z1735 u38 38),(R Z5454 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2686 116),(R Z6626 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨Z1182,(R Z4694 u56 56),Z1182,Z1182⟩,⟨(R u37 Z1959 37),Z5751,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2936 121),(R Z7000 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4094 u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1380 91),(R Z4828 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2185,Z6126,Z2185,Z2185⟩,⟨(R Z3181 u46 46),Z7176,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u110 Z715 110),Z4310,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1536,(R Z5089 u22 22),Z1536,Z1536⟩,⟨Z2408,Z6449,Z2408,Z2408⟩,⟨Z3436,(R Z7369 u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7773,(R u65 Z66 65)⟩,⟨(R u4 Z992 4),Z4544,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1813,(R (R Z5492 u22 22) u112 112),Z1813,Z1813⟩,⟨Z2753,Z6892,Z2753,Z2753⟩⟩,⟨⟨Z352,(R Z3980 u8 8),Z352,Z352⟩,⟨Z1230,(R Z4733 u8 8),Z1230,Z1230⟩,⟨(R Z2009 u119 119),(R Z5869 u56 56),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u57 Z2955 57),Z7044,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4142,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1399 27),(R Z4857 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2263 108),Z6189,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7235,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4344 u22 22) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1552,Z5147,Z1552,Z1552⟩,⟨(R u121 Z2525 121),(R Z6489 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4587,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1856 116),(R (R Z5568 u56 56) u112 112),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2801,Z6921,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z417 1),(R Z4006 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1249,(R Z4776 u8 8),Z1249,Z1249⟩,⟨(R u57 Z2067 57),Z6047,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7087,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4200,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1456 21),(R (R Z4894 u8 8) u56 56),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6250,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z4378,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5214 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u52 52),Z6514,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3550,(R Z7565 u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R Z7681 u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,(R Z4456 u56 56),Z911,Z911⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5425 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2624 116),Z6572,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3840,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1151 21),(R (R Z4660 u56 56) u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1904 101),Z5716,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2918 57),Z6979,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z484,(R Z4046 u8 8),Z484,Z484⟩,⟨Z1347,(R (R Z4807 u8 8) u22 22),Z1347,Z1347⟩,⟨(R u110 Z2150 110),Z6084,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z3137 121),(R Z7136 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u110 (R u80 Z701 80) 110),Z4272,(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1516,Z5020,Z1516,Z1516⟩,⟨Z2385,Z6366,Z2385,Z2385⟩,⟨Z3384,Z7345,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R Z7731 u128 128),(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4514,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1760,(R Z5461 u22 22),Z1760,Z1760⟩,⟨(R u116 Z2690 116),(R Z6686 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3880,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4708,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u37 Z1969 37),(R (R Z5770 u56 56) u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),(R Z7008 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4110,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),(R Z4836 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z6137,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u110 Z3194 110),(R Z7187 u128 128),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z735,(R Z4318 u22 22),Z735,Z735⟩,⟨Z1540,Z5103,Z1540,Z1540⟩,⟨(R Z2431 u112 112),Z6453,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3443,Z7389,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R Z7795 u128 128),(R u65 Z70 65)⟩,⟨(R u4 Z1006 4),Z4552,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1818,(R (R Z5504 u22 22) u56 56),Z1818,Z1818⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R Z6900 u128 128),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u80 Z387 80),(R Z3988 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1236,(R Z4755 u8 8),Z1236,Z1236⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5879,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2975 121),Z7054,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4164 u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1403 27),(R (R Z4864 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2270 108) u112 112),Z6198,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3270,Z7240,Z3270,Z3270⟩⟩,⟨⟨Z770,(R (R Z4354 u22 22) u56 56),Z770,Z770⟩,⟨(R u27 Z1559 27),Z5171,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6493,Z2541,Z2541⟩,⟨Z3509,Z7523,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1133,(R Z4606 u56 56),Z1133,Z1133⟩,⟨(R u37 Z1879 37),(R Z5591 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,Z6927,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),(R Z4012 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1253,(R Z4783 u8 8),Z1253,Z1253⟩,⟨(R u57 Z2080 57),Z6058,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z3052,Z7108,Z3052,Z3052⟩⟩,⟨⟨Z648,Z4224,Z648,Z648⟩,⟨Z1470,(R (R Z4900 u8 8) u56 56),Z1470,Z1470⟩,⟨(R u101 Z2316 101),Z6255,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3331,(R Z7291 u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R u80 Z829 80) u112 112),(R Z4394 u112 112),(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1606,(R Z5313 u22 22),Z1606,Z1606⟩,⟨Z2574,(R Z6529 u128 128),Z2574,Z2574⟩,⟨Z3568,Z7638,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7692,(R u65 Z22 65)⟩,⟨Z923,Z4466,Z923,Z923⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5432 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),(R Z6598 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u55 Z1158 55),(R Z4668 u112 112),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1935 101),(R Z5736 u112 112),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2928 57),Z6984,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,⟨Z1355,(R Z4816 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2157 108),(R Z6098 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3144 121),(R Z7144 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u110 Z707 110),Z4292,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1526 u22 22),Z5062,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2392,Z6372,Z2392,Z2392⟩,⟨Z3401,Z7353,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7740 u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z967 91),Z4524,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z5470 u22 22),Z1765,Z1765⟩,⟨(R u116 Z2694 116),(R Z6707 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z333,Z3899,Z333,Z333⟩,⟨Z1206,(R Z4716 u56 56),Z1206,Z1206⟩,⟨(R u37 Z1973 37),(R Z5785 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,Z7028,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),Z4118,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R Z4843 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,Z6150,Z2207,Z2207⟩,⟨(R u110 Z3204 110),Z7207,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4324 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1544,(R Z5123 u56 56),Z1544,Z1544⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6458,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3449,Z7503,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3760,(R Z7847 u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1026,Z4572,Z1026,Z1026⟩,⟨(R u4 Z1831 4),(R Z5508 u22 22),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2784,Z6907,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z394 80),(R Z3994 u8 8),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1240,(R Z4759 u8 8),Z1240,Z1240⟩,⟨Z2053,Z6029,Z2053,Z2053⟩,⟨(R u121 Z2979 121),Z7059,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z622,(R Z4176 u56 56),Z622,Z622⟩,⟨(R u91 Z1423 91),(R Z4880 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6214,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3277,Z7248,Z3277,Z3277⟩⟩,⟨⟨(R u80 Z806 80),(R Z4360 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1566 27),(R Z5177 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,Z6497,Z2558,Z2558⟩,⟨Z3519,Z7531,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3817,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1137,Z4618,Z1137,Z1137⟩,⟨(R u101 Z1891 101),(R (R Z5634 u56 56) u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u56 56),Z6948,(R (R u55 (R Z2829 u53 53) 55) u56 56),(R (R u55 (R Z2829 u53 53) 55) u56 56)⟩⟩,⟨⟨Z459,(R Z4020 u8 8),Z459,Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4791 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R (R Z3077 u44 44) u52 52),Z7115,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z669,(R Z4238 u56 56),Z669,Z669⟩,⟨Z1496,Z4909,Z1496,Z1496⟩,⟨(R u110 Z2362 110),Z6262,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3341,Z7312,Z3341,Z3341⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4408 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1627 u16 16),(R Z5326 u22 22),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2580 116),Z6537,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3575,Z7644,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7655,(R u1 Z7 1)⟩,⟨Z898,Z4420,Z898,Z898⟩,⟨(R u80 Z1635 80),Z5363,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2587,Z6558,Z2587,Z2587⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3824,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1142 u85 85),Z4640,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1896 101),(R Z5665 u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2901,Z6956,Z2901,Z2901⟩⟩,⟨⟨Z475,(R Z4030 u8 8),Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4800 u8 8) u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6069,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z3111 57),Z7123,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z679,(R Z4254 u22 22),Z679,Z679⟩,⟨Z1503,Z4920,Z1503,Z1503⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6290 u128 128),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,⟨Z3372,Z7333,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,Z7702,(R u65 Z27 65)⟩,⟨Z932,(R Z4488 u112 112),Z932,Z932⟩,⟨Z1726,(R Z5443 u22 22),Z1726,Z1726⟩,⟨(R u116 Z2682 116),Z6618,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z298,Z3864,Z298,Z298⟩,⟨(R u55 Z1167 55),Z4688,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z5748 u56 56),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2933 121),Z6993,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z510,Z4078,Z510,Z510⟩,⟨(R u27 Z1377 27),(R Z4825 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2162 110),Z6108,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3160,(R Z7166 u128 128),Z3160,Z3160⟩⟩,⟨⟨(R u110 (R u80 Z712 80) 110),Z4304,(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨Z1533,Z5072,Z1533,Z1533⟩,⟨Z2403,Z6390,Z2403,Z2403⟩,⟨Z3432,Z7362,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7762 u128 128),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),(R Z4538 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R (R Z5488 u22 22) u112 112),Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z6889,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z348,(R Z3976 u8 8),Z348,Z348⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4726,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z1995 101),(R Z5850 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2951 57),Z7041,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z567 4),Z4134,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u27 Z1396 27),(R (R Z4852 u8 8) u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),Z6170,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7229,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4336 u22 22),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1549,Z5136,Z1549,Z1549⟩,⟨(R u57 Z2497 57),Z6474,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3463,Z7512,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1053 21),Z4582,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 Z1850 116),(R Z5544 u112 112),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2795,(R Z6916 u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z408 1),(R Z4000 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1246,(R Z4766 u8 8),Z1246,Z1246⟩,⟨(R Z2061 u112 112),Z6040,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7084,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z637,Z4192,Z637,Z637⟩,⟨Z1447,(R (R Z4887 u8 8) u112 112),Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z6238,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3319,Z7257,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z815 80),Z4372,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z6502,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3545,(R Z7545 u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7664,(R u1 Z15 1)⟩,⟨(R Z908 u22 22),(R Z4442 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u80 Z1649 80),(R Z5421 u22 22),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u55 Z2613 55),(R Z6567 u128 128),(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),Z3835,(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨(R Z1146 u85 85),(R Z4654 u112 112),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),(R Z5691 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),Z6973,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z481,(R Z4038 u8 8),Z481,Z481⟩,⟨Z1330,(R (R Z4804 u8 8) u22 22),Z1330,Z1330⟩,⟨(R u108 Z2145 108),Z6081,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3124 57),Z7129,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4264,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1510,(R Z4972 u112 112),Z1510,Z1510⟩,⟨(R (R u110 Z2381 110) u112 112),Z6362,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,⟨Z3378,(R Z7342 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7711 u128 128),(R u65 Z31 65)⟩,⟨Z936,Z4504,Z936,Z936⟩,⟨Z1736,(R Z5455 u22 22),Z1736,Z1736⟩,⟨(R u116 Z2687 116),(R Z6627 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3875,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4700,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1960 37),Z5752,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2937 121),Z7001,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4096 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R Z4829 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2188,Z6130,Z2188,Z2188⟩,⟨(R Z3183 u46 46),Z7178,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 Z716 110),Z4312,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1537,(R Z5090 u22 22),Z1537,Z1537⟩,⟨Z2427,Z6450,Z2427,Z2427⟩,⟨Z3437,Z7372,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7775 u128 128),(R u65 Z67 65)⟩,⟨(R u4 Z995 4),Z4546,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1814,(R (R Z5493 u22 22) u112 112),Z1814,Z1814⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),Z6893,(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R u80 Z381 80),(R Z3982 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1231,(R Z4738 u8 8),Z1231,Z1231⟩,⟨Z2011,(R Z5870 u56 56),Z2011,Z2011⟩,⟨(R u57 Z2956 57),Z7045,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4146,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1400 27),(R Z4858 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z6190,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3265,(R Z7237 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R u80 Z759 80),(R Z4346 u22 22),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1553,(R Z5153 u56 56),Z1553,Z1553⟩,⟨(R u121 Z2529 121),(R Z6490 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3495,Z7519,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z4588,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5569 u112 112),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2802,Z6922,Z2802,Z2802⟩⟩,⟨⟨Z429,(R Z4007 u8 8),Z429,Z429⟩,⟨Z1250,(R (R Z4777 u8 8) u112 112),Z1250,Z1250⟩,⟨(R u57 Z2070 57),Z6048,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7090,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4210,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1461 21),(R Z4897 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6252,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3326,Z7269,Z3326,Z3326⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4380,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1596 91),(R (R Z5215 u22 22) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z6516,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3551,Z7633,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7686 u128 128),(R u65 Z19 65)⟩,⟨Z920,Z4458,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5428 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),Z6582,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3841,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z4662 u112 112),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1932 101),(R Z5721 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2920 57),(R Z6981 u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z485,(R Z4047 u8 8),Z485,Z485⟩,⟨Z1350,(R (R (R Z4809 u8 8) u22 22) u56 56),Z1350,Z1350⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6090,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z3138 121),Z7137,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z702,Z4284,Z702,Z702⟩,⟨Z1519,Z5057,Z1519,Z1519⟩,⟨Z2386,Z6369,Z2386,Z2386⟩,⟨Z3385,Z7348,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7733,Z35⟩,⟨(R u27 Z947 27),Z4516,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1761,(R Z5462 u22 22),Z1761,Z1761⟩,⟨(R u116 Z2691 116),(R Z6688 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1199 u119 119),(R Z4710 u56 56),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z5773 u112 112),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u121 Z2942 121),Z7011,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z4837 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),Z6138,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u110 Z3201 110),Z7203,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z738,(R Z4320 u22 22),Z738,Z738⟩,⟨Z1541,Z5115,Z1541,Z1541⟩,⟨(R Z2432 u112 112),Z6454,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3445,(R Z7396 u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7809,(R u65 Z71 65)⟩,⟨(R Z1011 u52 52),(R Z4562 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1819,(R (R Z5505 u22 22) u56 56),Z1819,Z1819⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6903,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z3990 u8 8) u22 22),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1237,(R Z4756 u8 8),Z1237,Z1237⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5907,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),Z7056,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u27 Z1404 27),(R Z4867 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6202,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3271,Z7243,Z3271,Z3271⟩⟩,⟨⟨Z776,(R (R Z4355 u22 22) u56 56),Z776,Z776⟩,⟨(R u27 Z1560 27),(R (R Z5174 u56 56) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,Z6494,Z2547,Z2547⟩,⟨Z3512,Z7526,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3813,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1134,(R Z4608 u56 56),Z1134,Z1134⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z5592,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨(R u55 Z2824 55),Z6929,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4014 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R (R Z4784 u8 8) u22 22),Z1254,Z1254⟩,⟨(R u57 Z2083 57),Z6059,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7109,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z665,(R Z4226 u112 112),Z665,Z665⟩,⟨Z1483,(R Z4902 u8 8),Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z6256,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3333,Z7308,Z3333,Z3333⟩⟩,⟨⟨Z830,(R Z4396 u112 112),Z830,Z830⟩,⟨Z1608,(R Z5317 u22 22),Z1608,Z1608⟩,⟨Z2577,(R Z6531 u128 128),Z2577,Z2577⟩,⟨Z3570,Z7640,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7694,(R u65 Z23 65)⟩,⟨Z924,Z4468,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5433 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2678 116),(R Z6600 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z294,Z3860,Z294,Z294⟩,⟨(R u21 Z1160 21),(R Z4670 u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5737 u112 112),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2929 57),Z6987,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z506,(R Z4062 u22 22),Z506,Z506⟩,⟨Z1356,(R (R Z4819 u8 8) u112 112),Z1356,Z1356⟩,⟨(R u108 Z2158 108),(R Z6099 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3149 121),Z7147,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4296,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1527,Z5065,Z1527,Z1527⟩,⟨Z2394,Z6381,Z2394,Z2394⟩,⟨Z3412,Z7354,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7743,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z970 91),(R Z4526 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,(R Z5472 u22 22),Z1773,Z1773⟩,⟨(R u116 Z2695 116),(R Z6708 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z334,Z3903,Z334,Z334⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4718 u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5787,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2947 57),(R Z7030 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z6152,Z2222,Z2222⟩,⟨(R Z3206 u128 128),Z7210,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4326 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1545,Z5124,Z1545,Z1545⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6461,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3452,Z7504,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u116 Z1028 116),(R Z4574 u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1845,Z5511,Z1845,Z1845⟩,⟨Z2788,Z6908,Z2788,Z2788⟩⟩,⟨⟨Z395,(R Z3995 u8 8),Z395,Z395⟩,⟨Z1241,(R (R Z4761 u8 8) u112 112),Z1241,Z1241⟩,⟨Z2056,Z6030,Z2056,Z2056⟩,⟨(R u121 Z2980 121),Z7060,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z624,Z4178,Z624,Z624⟩,⟨(R u91 Z1424 91),(R Z4881 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨Z3280,Z7249,Z3280,Z3280⟩⟩,⟨⟨(R u80 Z808 80),(R Z4362 u22 22),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u27 Z1570 27),(R Z5187 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2559,Z6498,Z2559,Z2559⟩,⟨Z3521,Z7536,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3818,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨(R u101 Z1892 101),(R Z5636 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u56 56),Z6949,(R (R u55 (R Z2830 u53 53) 55) u56 56),(R (R u55 (R Z2830 u53 53) 55) u56 56)⟩⟩,⟨⟨Z463,(R (R Z4022 u8 8) u112 112),Z463,Z463⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4792 u8 8) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z6065,Z2117,Z2117⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7117 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z670,(R Z4240 u56 56),Z670,Z670⟩,⟨(R Z1498 u85 85),Z4911,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2365 110),Z6264,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3351,Z7315,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z859 65),Z4412,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1629 u16 16),Z5329,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2581 116),Z6538,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3579,Z7647,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39042 ok39042)
