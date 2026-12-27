import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s39648 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139654890127552) (lf 155655) (lf 155655)) (node (lf 8117414157133615890572) (lf 1080971124227833896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564851) (lf 105561170116672) (lf 1564851) (lf 1564851)) (node (lf 14430134423) (lf 693632412638461966) (lf 14430134423) (lf 14430134423))) (node (node (lf 1155211) (lf 3227941) (lf 1155211) (lf 1155211)) (node (lf 55528357404707) (lf 1135024766928781398) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472891) (lf 882803943187972116) (lf 139101174472891) (lf 139101174472891)) (node (lf 106993846205060452603936802) (lf 8117288053041151606810) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 46731190509587) (lf 3490133) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416524425) (lf 9371720694350722990108) (lf 12416524425) (lf 12416524425)) (node (lf 12953526449) (lf 114361222430790) (lf 12953526449) (lf 12953526449)) (node (lf 140203907735727) (lf 114360215797796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 35737416622125) (lf 900815594260381736) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 8781641045777941495816) (lf 7449747535) (lf 7449747535)) (lf 974951))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 1135001673426501676) (lf 12819112095) (lf 12819112095)) (node (lf 8120639529) (lf 98415418064904) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 882783596988366862) (lf 6107586587) (lf 6107586587))) (node (node (lf 1216014783430647814) (lf 3211569) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 125906229469349) (lf 8855139800492854706200) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 135800021368858) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369543845) (lf 103364428267546) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3375457) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703013) (lf 900822190524940316) (lf 3288703013) (lf 3288703013)) (node (lf 8412670172896167502018) (lf 1112519963803762768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175194321) (lf 120958090969136) (lf 16175194321) (lf 16175194321))) (node (node (lf 8043618171440365453450) (lf 1026927927625547800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11879702697) (lf 900818893063749676) (lf 11879702697) (lf 11879702697)) (node (lf 1513271053890756686) (lf 8781316788803793485836) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114833147))) (node (node (node (lf 1006706695) (lf 3358995) (lf 1006706695) (lf 1006706695)) (node (lf 35736342732825) (lf 1035935128759353396) (lf 35736342732825) (lf 35736342732825)) (node (lf 138001394393243) (lf 98415686500364) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 8117261028144852451348) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 14027202703) (lf 3277117) (lf 14027202703) (lf 14027202703)) (node (lf 11745435815) (lf 900825488791437336) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 1071944679626792992) (lf 12953575583) (lf 12953575583)) (node (lf 15503794345) (lf 90170691190816) (lf 15503794345) (lf 15503794345))) (node (node (lf 10671562903) (lf 3506535) (lf 10671562903) (lf 10671562903)) (node (lf 96768634421388) (lf 8412670146501176623132) (lf 96768634421388) (lf 96768634421388)) (node (lf 1712329) (lf 6493920521460625080328) (lf 1712329) (lf 1712329)) (node (lf 2056437) (lf 120959433146436) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 109961632899100) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466515) (lf 9298113870836938735660) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 8781370831999322030092) (lf 1744981) (lf 1744981)) (lf 1711436586065559612))) (node (node (node (lf 145137145552902) (lf 3244315) (lf 145137145552902) (lf 145137145552902)) (node (lf 12953329821) (lf 107215269396544) (lf 12953329821) (lf 12953329821)) (node (lf 68723570860077) (lf 806232303759261710) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521759) (lf 103364025614356) (lf 17114521759) (lf 17114521759))) (node (node (lf 936845490254872712) (lf 3342663) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 10920724719606218145828) (lf 756690505747988508) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11806208975238779502624) (lf 1071953475719815216) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1007723) (lf 10737991712) (lf 1007723) (lf 1007723))) (node (node (lf 10330428900450345598984) (lf 3309941) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 61026049777679) (lf 9372026939125384740892) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695883) (lf 8117360100739585015816) (lf 1695883) (lf 1695883)) (lf 8121131061)) (node (node (lf 121508719730843) (lf 1144021518205829148) (lf 121508719730843) (lf 121508719730843)) (node (lf 134702322458773) (lf 7084387492795500675124) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 8781532961585907662860) (lf 121510330785941) (lf 121510330785941)) (lf 17114816751)))) (node (node (node (node (lf 1161964990027153414) (lf 3195139) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 34636831121435) (lf 878297596391964716) (lf 34636831121435) (lf 34636831121435)) (node (lf 2023615) (lf 1026937269984690260) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 8117288046444081840142) (lf 14430052505) (lf 14430052505))) (node (node (lf 17985404941) (lf 3424553) (lf 17985404941) (lf 17985404941)) (node (lf 55528894308389) (lf 1080989267981631588) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021021) (lf 936847138716516372) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 7231862351899992031258) (lf 15504007331) (lf 15504007331))) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (node (lf 7181033517) (lf 7822203199355556839452) (lf 7181033517) (lf 7181033517)) (node (lf 565315) (lf 573491) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 846773491667009584) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 17044376608787) (lf 3473791) (lf 17044376608787) (lf 17044376608787)) (node (lf 62126769446959) (lf 1080973873006903336) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731087) (lf 8117206980551277395980) (lf 7449731087) (lf 7449731087)) (lf 2023639))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 10671579279) (lf 109964250431534) (lf 10671579279) (lf 10671579279)) (node (lf 12416622745) (lf 1112510063367127048) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 936826793187917838) (lf 14832853203) (lf 14832853203))) (node (node (lf 11745222791) (lf 3375413) (lf 11745222791) (lf 11745222791)) (node (lf 125906229436549) (lf 900806797093486616) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (node (lf 61029808365639) (lf 8781532969282489057306) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822122132367603810436) (lf 3539297) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3020201997) (lf 8855274910680699322396) (lf 3020201997) (lf 3020201997)) (node (lf 8412670172895966150788) (lf 16577691740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974449) (lf 107764756545596) (lf 1974449) (lf 1974449))) (node (node (lf 18143888236557) (lf 711654512359882780) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953460909) (lf 7084387488397454164012) (lf 12953460909) (lf 12953460909)) (node (lf 16174948553) (lf 7231817308207136849932) (lf 16174948553) (lf 16174948553)) (lf 17114816747))) (node (node (node (lf 1543626759) (lf 3195157) (lf 1543626759) (lf 1543626759)) (node (lf 10625612834976808796184) (lf 878307492936286266) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1126004373065261210) (lf 1112503466565697548) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718556701) (lf 7674566191972782178324) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11879587981) (lf 3440961) (lf 11879587981) (lf 11879587981)) (node (lf 15503515811) (lf 83570937561112) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 936838887815667748) (lf 17114325179) (lf 17114325179)) (node (lf 16174882985) (lf 8781442900588476366880) (lf 16174882985) (lf 16174882985))) (node (node (lf 14429642887) (lf 3309935) (lf 14429642887) (lf 14429642887)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 647235) (lf 6051225685288554807304) (lf 647235) (lf 647235)) (node (lf 2056439) (lf 13959299142) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 51129237020685) (lf 51129237020685)) (node (lf 64325524299797) (lf 9372026947921477763116) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 6936768482219049484300) (lf 51132995510293) (lf 51132995510293)) (lf 139105067049149))) (node (node (node (lf 10268778631) (lf 3359007) (lf 10268778631) (lf 10268778631)) (node (lf 2617548835) (lf 116561655914580) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 98415820718094) (lf 68723839311925) (lf 68723839311925)) (node (lf 139652608147614) (lf 936830091722801172) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 82814444134824463330082835) (lf 3260747) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92919941079177) (lf 9371702679952213475356) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421857) (lf 12617441340) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 120957017227296) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 3424633) (lf 10268893333) (lf 10268893333)) (node (lf 105015240155279) (lf 900812295054360606) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 882780298453483528) (lf 1794187) (lf 1794187)) (lf 7852564565)) (node (node (lf 103914654638221) (lf 878307491057238046) (lf 103914654638221) (lf 103914654638221)) (node (lf 9002839869819446395028) (lf 1080973873812209716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 1071933684510670860) (lf 14832803989) (lf 14832803989)) (lf 17114718399)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 10551816850933027127318) (lf 878307491996762156) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362543157) (lf 806221308240166920) (lf 4362543157) (lf 4362543157)) (node (lf 14363033752) (lf 8117306060842591354894) (lf 14363033752) (lf 14363033752))) (node (node (lf 11611119757) (lf 3162411) (lf 11611119757) (lf 11611119757)) (node (lf 10773348927599370608674) (lf 131954482544752) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115557073053) (lf 12013699092) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328208785445) (lf 7231916395095520575514) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10182981059645553156114) (lf 3359067) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7181131823) (lf 783712105122873372) (lf 7181131823) (lf 7181131823)) (node (lf 1728707) (lf 990906279244038224) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 7674728336952530599984) (lf 1974385) (lf 1974385))) (node (node (lf 10404224882845128286226) (lf 756688304778575896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 62126769446953) (lf 1134999473396383784) (lf 62126769446953) (lf 62126769446953)) (node (lf 1958095) (lf 5903624713299868942348) (lf 1958095) (lf 1958095)) (lf 206716307161144))) (node (node (node (lf 10000375941) (lf 3293453) (lf 10000375941) (lf 10000375941)) (node (lf 7010483411371519295630) (lf 107214061633582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 864792845361676440) (lf 16577003528) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056411) (lf 8781587005880947834894) (lf 2056411) (lf 2056411))) (node (node (lf 10805698701) (lf 3408183) (lf 10805698701) (lf 10805698701)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 98417028677664) (lf 4228341807) (lf 4228341807)) (node (lf 15504007335) (lf 1071941381092065306) (lf 15504007335) (lf 15504007335))) (node (node (lf 7822230220957885309060) (lf 3424613) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538393350157) (lf 900825489059872796) (lf 33538393350157) (lf 33538393350157)) (node (lf 12027736550504384708614) (lf 16577839214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 958547) (lf 114361826410556) (lf 958547) (lf 958547))) (node (node (lf 33537051025429) (lf 774704907143184412) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466419) (lf 9297996777246626889772) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 84671790792716) (lf 5704933395) (lf 5704933395)) (lf 16846119099))) (node (node (node (lf 9597689991) (lf 3375385) (lf 9597689991) (lf 9597689991)) (node (lf 10625756967207516225560) (lf 107214866743354) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026805) (lf 9395658764) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441811996) (lf 7674584206371291693076) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 14027071625) (lf 3195205) (lf 14027071625) (lf 14027071625)) (node (lf 8486285992611741450374) (lf 711654509474201628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 12013830180) (lf 1581121) (lf 1581121)) (node (lf 126459139653800) (lf 103364830920736) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 13745439023113) (lf 3539313) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449485359) (lf 85769960816668) (lf 7449485359) (lf 7449485359)) (node (lf 1486246157188972610) (lf 7231844327605877866504) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1859795) (lf 15972810822) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1035913685531148316) (lf 88521223397517) (lf 88521223397517)) (node (lf 93091568007182266614972436) (lf 900825490267832366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544200348022960848916) (lf 96766418878476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 139104664395965))) (node (node (node (lf 10268778629) (lf 3178785) (lf 10268778629) (lf 10268778629)) (node (lf 811043) (lf 131954818703472) (lf 811043) (lf 811043)) (node (lf 68723570810909) (lf 9529876494) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556802128) (lf 8117504222524730900500) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 10403111059) (lf 3211601) (lf 10403111059) (lf 10403111059)) (node (lf 101716705222821) (lf 7084324429206577840156) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575585) (lf 1112503470323793988) (lf 12953575585) (lf 12953575585)) (node (lf 62129856897071) (lf 8117360116132747804708) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954912905) (lf 3539321) (lf 88520954912905) (lf 88520954912905)) (node (lf 131404458745999) (lf 900825489194090526) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832771277) (lf 8781532959386884407304) (lf 14832771277) (lf 14832771277)) (lf 16980549861)) (node (node (lf 121506572181645) (lf 878300894658461736) (lf 121506572181645) (lf 121506572181645)) (node (lf 417815) (lf 1080973874214862906) (lf 417815) (lf 417815)) (node (lf 134705007206597) (lf 120955675049996) (lf 134705007206597) (lf 134705007206597)) (lf 17114718399)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 1026927928967725100) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543145) (lf 806232303356608520) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 8781442890692871716878) (lf 1794139) (lf 1794139))) (node (node (lf 7527046286980775231620) (lf 3309867) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 125905692565667) (lf 6198808653873847435288) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971885) (lf 806232304564568090) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 8781442897289941483546) (lf 15369789637) (lf 15369789637))) (node (node (lf 117108525670547) (lf 3277149) (lf 117108525670547) (lf 117108525670547)) (node (lf 1342130966965370924) (lf 7084360458003596869660) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 178127595151426) (lf 13960110160) (lf 178127595151426) (lf 178127595151426)) (node (lf 202317723467824) (lf 990888681219342384) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 102815008792731) (lf 878304192119652376) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124835161333678120) (lf 900815594528817196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192783) (lf 666609715362562060) (lf 62128917192783) (lf 62128917192783)) (lf 8389615675))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793629) (lf 109964250480692) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341787) (lf 846775145632071692) (lf 4228341787) (lf 4228341787)) (node (lf 1810525) (lf 5903651739295679725588) (lf 1810525) (lf 1810525))) (node (node (lf 11879440521) (lf 3359035) (lf 11879440521) (lf 11879440521)) (node (lf 3154452519) (lf 6862963498122637312024) (lf 3154452519) (lf 3154452519)) (node (lf 8523341871) (lf 10737836064) (lf 8523341871) (lf 8523341871)) (node (lf 15504023753) (lf 120956614574106) (lf 15504023753) (lf 15504023753))) (node (node (lf 2080563219) (lf 3359079) (lf 2080563219) (lf 2080563219)) (node (lf 103915728511117) (lf 1080973872201596956) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 7231763262812585050120) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 936856480001867844) (lf 811091) (lf 811091))) (node (node (lf 51131384569883) (lf 878300893853155356) (lf 51131384569883) (lf 51131384569883)) (node (lf 417811) (lf 109962706288684) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 720652910891106316) (lf 14698586323) (lf 14698586323)) (lf 68727329235005))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910169) (lf 1135009370007896122) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 1071955127001006092) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 8781442893991406600212) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 936836692953890952) (lf 3342661) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 31339370061861) (lf 6420223628153316507676) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738221944865) (lf 11811577904) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449960547) (lf 107762877497376) (lf 7449960547) (lf 7449960547))) (node (node (lf 31338296188937) (lf 3473779) (lf 31338296188937) (lf 31338296188937)) (node (lf 7449468967) (lf 9298185919634883772444) (lf 7449468967) (lf 7449468967)) (node (lf 1925325) (lf 8781370829800298774536) (lf 1925325) (lf 1925325)) (node (lf 2007157) (lf 130856648556636) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186389) (lf 85771236081692) (lf 103914386186389) (lf 103914386186389)) (node (lf 134702591025317) (lf 109962840703022) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804051) (lf 103363488743436) (lf 14832804051) (lf 14832804051)) (lf 14093884496544902529086))) (node (node (node (lf 11342651529) (lf 3293473) (lf 11342651529) (lf 11342651529)) (node (lf 1017911383462019235) (lf 116561319559252) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 95509714816837451367415836) (lf 1071955127135223822) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913040483) (lf 6936696432321592819738) (lf 6913040483) (lf 6913040483))) (node (node (lf 15944596496403) (lf 3342673) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416524453) (lf 8412490002516081475612) (lf 12416524453) (lf 12416524453)) (node (lf 106115557105825) (lf 16577495108) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291503) (lf 7674728330355460833316) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876937) (lf 3391869) (lf 10268876937) (lf 10268876937)) (node (lf 1071961176731410574) (lf 86869472444446) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832738445) (lf 8117504215927661133832) (lf 14832738445) (lf 14832738445)) (lf 16443547829)) (node (node (lf 8117288054694580748428) (lf 954870334661230632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564857) (lf 1035937878343729216) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 666610814874189838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980517057))))) (node (node (node (node (node (lf 286727) (lf 17047617728) (lf 286727) (lf 286727)) (node (lf 1302559) (lf 107213658980392) (lf 1302559) (lf 1302559)) (node (lf 1466535) (lf 1144019866924875840) (lf 1466535) (lf 1466535)) (node (lf 1761431) (lf 84671925010446) (lf 1761431) (lf 1761431))) (node (node (lf 1171595) (lf 3309861) (lf 1171595) (lf 1171595)) (node (lf 55528894275619) (lf 131954482479200) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 98416223371284) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 87971265249306) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (node (lf 6789194545579406164104) (lf 6862972507520915324956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526433) (lf 114357195898950) (lf 12953526433) (lf 12953526433)) (node (lf 131407411994799) (lf 120957285662756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416393353) (lf 3383707) (lf 12416393353) (lf 12416393353)) (node (lf 62125695688749) (lf 900822191330246696) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465167) (lf 130851011411976) (lf 5436465167) (lf 5436465167)) (lf 974935))) (node (node (node (lf 1597587) (lf 3260681) (lf 1597587) (lf 1597587)) (node (lf 87421577519247) (lf 1135014320024813612) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639513) (lf 936847137911209992) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 8117450176030667472910) (lf 8255135771) (lf 8255135771))) (node (node (lf 1216014783430770703) (lf 3244337) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 125905424130181) (lf 6198817661073102192664) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298010295745849426076) (lf 936847139119169562) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 7674728324857902694426) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 7822257242551085383708) (lf 4094042157) (lf 4094042157)) (node (lf 7822338331541218279556) (lf 14764703795) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175194289) (lf 8781641067768174051376) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 1080971123154092056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953460911) (lf 810742497369554988) (lf 12953460911) (lf 12953460911)) (node (lf 184725470445649) (lf 5903651734897633214476) (lf 184725470445649) (lf 184725470445649)) (lf 16980599019))) (node (node (node (lf 1543577607) (lf 3391763) (lf 1543577607) (lf 1543577607)) (node (lf 53328528777241) (lf 1080971125033140276) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844221082) (lf 936825693676134412) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 84672327663636) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 10805682313) (lf 3309885) (lf 10805682313) (lf 10805682313)) (node (lf 11342766215) (lf 864774697781821464) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 1071944680231256096) (lf 17114341567) (lf 17114341567)) (node (lf 16175112393) (lf 8781388857392947822624) (lf 16175112393) (lf 16175112393))) (node (node (lf 14429659287) (lf 3539303) (lf 14429659287) (lf 14429659287)) (node (lf 103365905588364) (lf 8855392004271011168284) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399305) (lf 8117233999950018412552) (lf 14027399305) (lf 14027399305)) (node (lf 2007267) (lf 8781641078763290329156) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 109964250284060) (lf 51129505521677) (lf 51129505521677)) (node (lf 1482805) (lf 1080958476085887020) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 7674584201973245181964) (lf 51132995625029) (lf 51132995625029)) (lf 1711436585662906428))) (node (node (node (lf 145138219294726) (lf 3277083) (lf 145138219294726) (lf 145138219294726)) (node (lf 12953329817) (lf 1080971125838446656) (lf 12953329817) (lf 12953329817)) (node (lf 68723570860061) (lf 1112477078420455438) (lf 68723570860061) (lf 68723570860061)) (node (lf 139652608213198) (lf 8117450179329202356244) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 10920688686960707141640) (lf 8412471988117571960860) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 11806208975238511067168) (lf 1112519961656279088) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040943843) (lf 1071944679626948640) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428900450345582600) (lf 3252619) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 61027123585039) (lf 1134992876326813724) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794243) (lf 96766150443016) (lf 1794243) (lf 1794243)) (lf 8389566565)) (node (node (lf 88521223348365) (lf 878296495940796446) (lf 88521223348365) (lf 88521223348365)) (node (lf 6936804533563976614036) (lf 9297996781644673400884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 936825693676290060) (lf 117112149942421) (lf 117112149942421)) (lf 2089211)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 18144022421519) (lf 878300894926897196) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023591) (lf 9298185950421209350228) (lf 2023591) (lf 2023591)) (node (lf 14295834777) (lf 87970459942926) (lf 14295834777) (lf 14295834777))) (node (node (lf 17985536013) (lf 3457321) (lf 17985536013) (lf 17985536013)) (node (lf 55528894341157) (lf 125357412778084) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138605) (lf 1112503467102568468) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 7674584209669826576410) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959791651) (lf 783712103512260636) (lf 3959791651) (lf 3959791651)) (node (lf 581699) (lf 1466438) (lf 581699) (lf 581699)) (node (lf 9372026984762365821102) (lf 8117414165925346115632) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416605737) (lf 1135017068535447592) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712335) (lf 78074720927756) (lf 1712335) (lf 1712335)) (lf 206716307161204))) (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (node (lf 12819095707) (lf 954870335063883822) (lf 12819095707) (lf 12819095707)) (node (lf 12953526441) (lf 9127223304) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 9530032142) (lf 16846135515) (lf 16846135515))) (node (node (lf 11745353871) (lf 3391797) (lf 11745353871) (lf 11745353871)) (node (lf 6641602578041397330052) (lf 711652310450946072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 16577151002) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 936833390257684506) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957885309074) (lf 3309923) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009357) (lf 837755300651417628) (lf 4094009357) (lf 4094009357)) (node (lf 12027736550504854511682) (lf 15972810803) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16174948529) (lf 8781532987974186729532) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537319477275) (lf 878288799225069596) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953460905) (lf 900822191598682156) (lf 12953460905) (lf 12953460905)) (node (lf 1080978823360118984) (lf 693631313126834188) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114816731))) (node (node (node (lf 4764852231) (lf 3227925) (lf 4764852231) (lf 4764852231)) (node (lf 10625756950164884652056) (lf 109964250529850) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1126003273486450842) (lf 990868890009886732) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 8117288049742616723476) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 14027071629) (lf 3522881) (lf 14027071629) (lf 14027071629)) (node (lf 11745419399) (lf 6346391615862070296604) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 936847139790258212) (lf 12819226783) (lf 12819226783)) (node (lf 131956832239816) (lf 7231970441589584003104) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 963856090218020892) (lf 3288719399) (lf 3288719399)) (node (lf 745551) (lf 7674539163777948139528) (lf 745551) (lf 745551)) (node (lf 2023651) (lf 1071971067906097222) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569877) (lf 85771235885084) (lf 51131384569877) (lf 51131384569877)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 7231916387398939181068) (lf 64327672045589) (lf 64327672045589)) (lf 16980549853))) (node (node (node (lf 11342520455) (lf 3440927) (lf 11342520455) (lf 11342520455)) (node (lf 303139) (lf 13423370336) (lf 303139) (lf 303139)) (node (lf 68723839311917) (lf 135799216062478) (lf 68723839311917) (lf 68723839311917)) (node (lf 139652339712158) (lf 990873288056553492) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 11342766245) (lf 6420241642551826022428) (lf 11342766245) (lf 11342766245)) (node (lf 12953575613) (lf 16577429564) (lf 12953575613) (lf 12953575613)) (node (lf 62129856929895) (lf 8781641058972081029152) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954929289) (lf 3449251) (lf 88520954929289) (lf 88520954929289)) (node (lf 131404458762415) (lf 6420241643651337650206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 7674728314962298044424) (lf 1925259) (lf 1925259)) (lf 7852564533)) (node (node (lf 121506840682637) (lf 109964250300446) (lf 121506840682637) (lf 121506840682637)) (node (lf 9002857884217955877012) (lf 900825491073138746) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 8117504218126684389388) (lf 16443416773) (lf 16443416773)) (lf 2089151)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 10551816850933027094542) (lf 109964250415148) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 3825639465) (lf 806225706286743560) (lf 3825639465) (lf 3825639465)) (node (lf 117661972889752) (lf 90169483231246) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 13758603405) (lf 3195179) (lf 13758603405) (lf 13758603405)) (node (lf 99517145063587) (lf 138551552344184) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472877) (lf 9933086740) (lf 139101174472877) (lf 139101174472877)) (node (lf 1603345245797105732) (lf 792718201510559770) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 10182981059645553180693) (lf 3178845) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 7181131811) (lf 9297942725255005323292) (lf 7181131811) (lf 7181131811)) (node (lf 1859779) (lf 990906275217506384) (lf 1859779) (lf 1859779)) (node (lf 62129856716849) (lf 8117450194722365145136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404368998033204142098) (lf 774702703288090648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11215908654132681343016) (lf 6641611587432091074604) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695887) (lf 6051198665889813790732) (lf 1695887) (lf 1695887)) (lf 2056315))) (node (node (node (lf 11074117765) (lf 3326221) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 1135014320159031342) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 1071955126732570632) (lf 1531963) (lf 1531963)) (node (lf 1794203) (lf 120955809267726) (lf 1794203) (lf 1794203))) (node (node (lf 11879440525) (lf 3424567) (lf 11879440525) (lf 11879440525)) (node (lf 8412526040113556504708) (lf 6641584554839210524696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 936847139521822752) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 8117504225823265783834) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677910035) (lf 3457381) (lf 1677910035) (lf 1677910035)) (node (lf 33538124849165) (lf 864776896805077020) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 5239505895649074839560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958515) (lf 120958896275516) (lf 958515) (lf 958515))) (node (node (lf 51129237069845) (lf 878296495806578716) (lf 51129237069845) (lf 51129237069845)) (node (lf 434227) (lf 900825490133614636) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 8781343810401557757964) (lf 6107619411) (lf 6107619411)) (lf 9372081034554964132026))) (node (node (node (lf 10134560903) (lf 3408153) (lf 10134560903) (lf 10134560903)) (node (lf 10625756967207516209176) (lf 1026927929907249210) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026797) (lf 12013633548) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 90169885884436) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 14027202697) (lf 3227973) (lf 14027202697) (lf 14027202697)) (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 11006828580) (lf 35738356260913) (lf 35738356260913)) (node (lf 131956832010408) (lf 8781496943784004911136) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 18143619768329) (lf 3359091) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941189316623) (lf 1134992876326617116) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695949) (lf 720650711867850760) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 120960238452816) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638235) (lf 1035935127148740636) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916265447589) (lf 109962840506414) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879316) (lf 7231970430594467725324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1139548161054572732))) (node (node (node (lf 11342520453) (lf 3211553) (lf 11342520453) (lf 11342520453)) (node (lf 11208532131) (lf 13423370360) (lf 11208532131) (lf 11208532131)) (node (lf 68723570745373) (lf 12013649934) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556802080) (lf 114359142055956) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 97318121808009) (lf 900814493943431196) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 13153894451) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574767) (lf 96768029491236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 855780697969049742) (lf 864777996316704798) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432077) (lf 936823494653034504) (lf 14027432077) (lf 14027432077)) (lf 16980549845)) (node (node (lf 121508719730837) (lf 878304193193394216) (lf 121508719730837) (lf 121508719730837)) (node (lf 974871) (lf 954873085050912832) (lf 974871) (lf 974871)) (node (lf 121510330671253) (lf 8781641047976964751372) (lf 121510330671253) (lf 121510330671253)) (lf 17114833137)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 1035935128222482476) (lf 10805829787) (lf 10805829787)) (node (lf 4362543129) (lf 806234502379896840) (lf 4362543129) (lf 4362543129)) (node (lf 6241869907) (lf 7231970431693979353102) (lf 6241869907) (lf 6241869907))) (node (node (lf 1171471) (lf 3326251) (lf 1171471) (lf 1171471)) (node (lf 125906229436579) (lf 6346382606463792283672) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971869) (lf 806234503587856410) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 7231970438291049119770) (lf 15369789605) (lf 15369789605))) (node (node (lf 99516339658901) (lf 3293533) (lf 99516339658901) (lf 99516339658901)) (node (lf 1342130966965354530) (lf 900818891990007836) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1459221260487139394) (lf 13959618640) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1974511) (lf 11811733552) (lf 1974511) (lf 1974511))) (node (node (lf 6862900449933387776138) (lf 109964250251288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11216124835161333661736) (lf 8855220876281263800364) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271053890756686) (lf 7674512144379207122956) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523833403))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 35736342749209) (lf 954870335466537012) (lf 35736342749209) (lf 35736342749209)) (node (lf 8254873627) (lf 846753703746043916) (lf 8254873627) (lf 8254873627)) (node (lf 53332555817045) (lf 6936669407425293664276) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 14026924169) (lf 3178813) (lf 14026924169) (lf 14026924169)) (node (lf 6912548903) (lf 900814493674995736) (lf 6912548903) (lf 6912548903)) (node (lf 8523341855) (lf 12013797408) (lf 8523341855) (lf 8523341855)) (node (lf 15504023721) (lf 8781641055673546145818) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838659603) (lf 3408231) (lf 5838659603) (lf 5838659603)) (node (lf 103915460010125) (lf 109961632743452) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 78074452492296) (lf 1646789) (lf 1646789)) (node (lf 679987) (lf 13153910852) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 837755301926486044) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482931) (lf 1080973873275338796) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 7674566187574735667212) (lf 14295916691) (lf 14295916691)) (lf 1711436586065756252))) (node (node (node (lf 747680011046158471) (lf 3522841) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12953329823) (lf 1135014320964337722) (lf 12953329823) (lf 12953329823)) (node (lf 33539064504349) (lf 1112519959240359948) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 7231970434992514236436) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 936845489046913160) (lf 3162439) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 26940786647049) (lf 6862945485923151052828) (lf 26940786647049) (lf 26940786647049)) (node (lf 35737953509409) (lf 12013928496) (lf 35737953509409) (lf 35737953509409)) (node (lf 8255299691) (lf 8781532972581023940640) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4228243471) (lf 9371972895929856196636) (lf 4228243471) (lf 4228243471)) (node (lf 1679499) (lf 7674584199774221926408) (lf 1679499) (lf 1679499)) (lf 8389599349)) (node (node (lf 121506572230805) (lf 107212853674012) (lf 121506572230805) (lf 121506572230805)) (node (lf 103915996881045) (lf 954858784957300782) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 8781496932788888633356) (lf 14295916741) (lf 14295916741)) (lf 1720444884832141374))) (node (node (node (lf 13490135177) (lf 3326241) (lf 13490135177) (lf 13490135177)) (node (lf 1351717) (lf 116561319755860) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899516968988) (lf 806229005626982420) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7181475939) (lf 7231844337501482516506) (lf 7181475939) (lf 7181475939))) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (node (lf 11342749833) (lf 8855211860285916020764) (lf 11342749833) (lf 11342749833)) (node (lf 12953559217) (lf 1071964475467087940) (lf 12953559217) (lf 12953559217)) (node (lf 110620845065368920025317422) (lf 107763145932836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (node (lf 8781505959783715618958) (lf 6420241649148895789096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989720716) (lf 114358336749576) (lf 990906280989720716) (lf 990906280989720716)) (lf 16443416757)) (node (node (lf 8117414157133615939732) (lf 107213658783784) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515687) (lf 1080973874617516096) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 17047716080))))) (node (node (node (node (node (lf 286739) (lf 16913400000) (lf 286739) (lf 286739)) (node (lf 18144022454295) (lf 1135014319756378152) (lf 18144022454295) (lf 18144022454295)) (node (lf 1466519) (lf 131954818023520) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 8781343811501069385742) (lf 14430150857) (lf 14430150857))) (node (node (lf 1269899) (lf 3375401) (lf 1269899) (lf 1269899)) (node (lf 29140078370853) (lf 13087211616) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399599773) (lf 135799618715668) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772459235) (lf 8781370839695903424538) (lf 15772459235) (lf 15772459235))) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154485283) (lf 7084333436405832597532) (lf 3154485283) (lf 3154485283)) (node (lf 12953460897) (lf 135803645329478) (lf 12953460897) (lf 12953460897)) (node (lf 140203773452463) (lf 8781641061171104284708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416622121) (lf 900825489865179176) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 5903597691702104670220) (lf 7449731143) (lf 7449731143)) (lf 2089207))) (node (node (node (lf 1597603) (lf 3293449) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 1144021519279570988) (lf 10671579287) (lf 10671579287)) (node (lf 12953526453) (lf 1112503466297262088) (lf 12953526453) (lf 12953526453)) (node (lf 12765696388745191374874) (lf 107761669537806) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 9961593105864873598982) (lf 3260721) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 125906229502117) (lf 6641539518842936737816) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 1112503467505221658) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099004218327990436) (lf 8117450182627737239578) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288702989) (lf 837755299040804892) (lf 3288702989) (lf 3288702989)) (node (lf 8412634141899923931268) (lf 14765416540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507191877809) (lf 130853695766576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286173) (lf 107212585238552) (lf 1286173) (lf 1286173)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 6493947545257412608012) (lf 14027432137) (lf 14027432137)) (lf 16980599003))) (node (node (node (lf 2617319431) (lf 3473683) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293661) (lf 107214464286772) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126004373065261234) (lf 936847138179645452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555767837) (lf 6936696429023057936404) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 11879424137) (lf 3350935) (lf 11879424137) (lf 11879424137)) (node (lf 15503532199) (lf 109961364111384) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 1112496871106445348) (lf 12819325103) (lf 12819325103)) (node (lf 16175112361) (lf 8117360113933724549152) (lf 16175112361) (lf 16175112361))) (node (node (lf 14429642899) (lf 3211631) (lf 14429642899) (lf 14429642899)) (node (lf 103365704188044) (lf 954848890963263516) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027399305) (lf 81372987424776) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 130855037943876) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 954848892238331932) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538930286629) (lf 1135001672419639340) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 8117306059743079727116) (lf 46734814781461) (lf 46734814781461)) (lf 16980599005))) (node (node (node (lf 1188972293469052934) (lf 3293467) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 864779649745649816) (lf 107215269593152) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221977645) (lf 806234502782550030) (lf 35738221977645) (lf 35738221977645)) (node (lf 119861130412190) (lf 107762072190996) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 10920724715757726105608) (lf 756690507358601244) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11806208974138999439392) (lf 12616958003) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16846282987) (lf 8117504229121800667168) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (node (lf 91277957943850287122137102) (lf 1144000075715772444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925315) (lf 8781442887394336833544) (lf 1925315) (lf 1925315)) (lf 8389566549)) (node (node (lf 103914654638229) (lf 878300893987373086) (lf 103914654638229) (lf 103914654638229)) (node (lf 9002857885867424759972) (lf 900825490670485556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 990868890010042380) (lf 14832804037) (lf 14832804037)) (lf 17114816703)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 34636831121423) (lf 837764098019508268) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653869361316282518) (lf 1135032458745249888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14363033800) (lf 8781370833098833657870) (lf 14363033800) (lf 14363033800))) (node (node (lf 147337511141389) (lf 3506473) (lf 147337511141389) (lf 147337511141389)) (node (lf 10773132750418941878306) (lf 1135032463510175844) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 106115557138589) (lf 990890334245060628) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 90170288537626) (lf 1876069) (lf 1876069))) (node (node (lf 10182836931263069331474) (lf 3490135) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7181017123) (lf 8412499009715336232988) (lf 7181017123) (lf 7181017123)) (node (lf 811075) (lf 974918) (lf 811075) (lf 811075)) (node (lf 9372026984762097385646) (lf 103365904662576) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029859676187) (lf 702645114081869848) (lf 50029859676187) (lf 50029859676187)) (node (lf 62125695672361) (lf 954855486422417448) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040730831) (lf 8781289767206029213708) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583224))) (node (node (node (lf 11074084997) (lf 3244301) (lf 11074084997) (lf 11074084997)) (node (lf 10671546511) (lf 107214061436974) (lf 10671546511) (lf 10671546511)) (node (lf 12953526425) (lf 12013600776) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 1071934784022298638) (lf 14832853147) (lf 14832853147))) (node (node (lf 7600842271574514024582) (lf 3522869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8412526040113757855906) (lf 8412426949922274918424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 1112519960179884058) (lf 4362592287) (lf 4362592287)) (node (lf 13208400242012121219110) (lf 990876586591436826) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538393350181) (lf 9297996768450533867548) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027664488512300269574) (lf 15973376110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1007733) (lf 990895278289109052) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521691) (lf 756690508633669660) (lf 51129505521691) (lf 51129505521691)) (node (lf 16174817457) (lf 837764095133827116) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 7674539165976971395084) (lf 5839167571) (lf 5839167571)) (lf 17114816699))) (node (node (node (lf 4764917767) (lf 3277077) (lf 4764917767) (lf 4764917767)) (node (lf 87046201075363972919820312) (lf 954870335869190202) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1126004372998078618) (lf 990890333708189708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 87970862596116) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 14027202701) (lf 3547567) (lf 14027202701) (lf 14027202701)) (node (lf 15503581351) (lf 6420178592157042720796) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 990890335318802468) (lf 17114325167) (lf 17114325167)) (node (lf 131956832239784) (lf 846764695573987360) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 4228259887) (lf 1026906483659112476) (lf 4228259887) (lf 4228259887)) (node (lf 876623) (lf 84671522357256) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 14764703814) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569869) (lf 107212853477404) (lf 51131384569869) (lf 51131384569869)) (node (lf 93091568025198314593337380) (lf 900818893197967406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 7674638245168773726220) (lf 64327135043605) (lf 64327135043605)) (lf 16980549821))) (node (node (node (lf 13490004103) (lf 3490079) (lf 13490004103) (lf 13490004103)) (node (lf 6644080675) (lf 125357748936804) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311901) (lf 936847138313863182) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144034166482518174) (lf 9932685332) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 11879653543) (lf 6641602571436743295004) (lf 11879653543) (lf 11879653543)) (node (lf 106115691323553) (lf 107764152582212) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929839) (lf 130852622024736) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805780631) (lf 3473785) (lf 10805780631) (lf 10805780631)) (node (lf 131403519221903) (lf 6641602572536254922782) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 8117450172732132589576) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 7852433461)) (node (node (lf 121508719763613) (lf 878296496611885096) (lf 121508719763613) (lf 121508719763613)) (node (lf 516153) (lf 864793389479493690) (lf 516153) (lf 516153)) (node (lf 14295802005) (lf 114358605185036) (lf 14295802005) (lf 14295802005)) (lf 17114816751)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 954870334929666092) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825639449) (lf 666607519627640840) (lf 3825639449) (lf 3825639449)) (node (lf 14362935448) (lf 7231916388498450808846) (lf 14362935448) (lf 14362935448))) (node (node (lf 13758734477) (lf 3244331) (lf 13758734477) (lf 13758734477)) (node (lf 125905424130211) (lf 139651063988344) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472861) (lf 16577101844) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345245797105700) (lf 8117360110635189665818) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 99516071190675) (lf 3195229) (lf 99516071190675) (lf 99516071190675)) (node (lf 1342104577880981538) (lf 9371729701549977747484) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 1112510068198965328) (lf 1613893) (lf 1613893)) (node (lf 202317723713584) (lf 107763951239216) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10404369013426501156891) (lf 878296495538143256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11216124826914795126824) (lf 6862972516317008347180) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040714383) (lf 6936642381429482881036) (lf 16040714383) (lf 16040714383)) (lf 8523849851))) (node (node (node (lf 13221601413) (lf 3162383) (lf 13221601413) (lf 13221601413)) (node (lf 18144022470681) (lf 878304193998700596) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228358203) (lf 806225706555179020) (lf 4228358203) (lf 4228358203)) (node (lf 14698569883) (lf 8781641049076476379150) (lf 14698569883) (lf 14698569883))) (node (node (lf 14026924173) (lf 3506487) (lf 14026924173) (lf 14026924173)) (node (lf 8412526040113757855876) (lf 6420241640352802766872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1112503467907874848) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 114359544709146) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2080579607) (lf 3506533) (lf 2080579607) (lf 2080579607)) (node (lf 103915728511141) (lf 8855301932278463594524) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 7674476113383164837896) (lf 14027399365) (lf 14027399365)) (node (lf 1007715) (lf 8781641074365243818044) (lf 1007715) (lf 1007715))) (node (node (lf 33537051025421) (lf 783712106397941788) (lf 33537051025421) (lf 33537051025421)) (node (lf 483379) (lf 8855301941074556616748) (lf 483379) (lf 483379)) (node (lf 5839151123) (lf 6051252709085342334988) (lf 5839151123) (lf 5839151123)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3424537) (lf 11208302727) (lf 11208302727)) (node (lf 10805829789) (lf 1080971125435793466) (lf 10805829789) (lf 10805829789)) (node (lf 35738222026781) (lf 9396215820) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703500) (lf 8117360107336654782484) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 14027202721) (lf 3260741) (lf 14027202721) (lf 14027202721)) (node (lf 22542605918217) (lf 711654511084814364) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356162593) (lf 16577232932) (lf 35738356162593) (lf 35738356162593)) (node (lf 131956697792680) (lf 7674728328156437577760) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (node (lf 61026184060943) (lf 1144000075715575836) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 7674566185375712411656) (lf 1679555) (lf 1679555)) (node (lf 1728691) (lf 8781641085360360095824) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 1080949681804935196) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916265447573) (lf 1026930677881012270) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 846753700457709580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087))) (node (node (node (lf 13490004101) (lf 3244321) (lf 13490004101) (lf 13490004101)) (node (lf 15235063971) (lf 138551888470140) (lf 15235063971) (lf 15235063971)) (node (lf 95507501207548606221221916) (lf 9530433550) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556703776) (lf 120956211920916) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653541) (lf 7822194192156302082076) (lf 11879653541) (lf 11879653541)) (node (lf 106115557171361) (lf 13154803780) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856700463) (lf 8117414159328276348964) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10805780629) (lf 3219847) (lf 10805780629) (lf 10805780629)) (node (lf 1071961176731410598) (lf 109961766764574) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738501) (lf 9127378952) (lf 14832738501) (lf 14832738501)) (lf 16980549813)) (node (node (lf 121508719730829) (lf 878307491728326696) (lf 121508719730829) (lf 121508719730829)) (node (lf 93696104730989123072213014) (lf 109964048465984) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206549) (lf 130851279847436) (lf 134705007206549) (lf 134705007206549)) (lf 17114833089)))) (node (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 10805829783) (lf 1080971124496269356) (lf 10805829783) (lf 10805829783)) (node (lf 8120705081) (lf 882803942382665736) (lf 8120705081) (lf 8120705081)) (node (lf 8255152219) (lf 846754799969337358) (lf 8255152219) (lf 8255152219))) (node (node (lf 1215997190170861574) (lf 3457327) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 99517413531813) (lf 7084252369413516525592) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905906333) (lf 882803943590625306) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 846761397039104026) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 1342130966965370914) (lf 9297969746852769595420) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 125908377247941) (lf 16577593424) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175194321) (lf 8117504237917893689392) (lf 16175194321) (lf 16175194321))) (node (node (lf 8043492070650799079562) (lf 954870333587488792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11879702701) (lf 6862999537914772619308) (lf 11879702701) (lf 11879702701)) (node (lf 184724396580942) (lf 8117234002149041668108) (lf 184724396580942) (lf 184724396580942)) (lf 8255266875))) (node (node (node (lf 7231862348606289805445) (lf 3293455) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793625) (lf 107214464090164) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665754) (lf 882803942651101196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 693635711173345300) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11879587983) (lf 3195197) (lf 11879587983) (lf 11879587983)) (node (lf 6912598055) (lf 774702705234247704) (lf 6912598055) (lf 6912598055)) (node (lf 12953575611) (lf 10738393120) (lf 12953575611) (lf 12953575611)) (node (lf 16175128777) (lf 130852219371546) (lf 16175128777) (lf 16175128777))) (node (node (lf 5838725143) (lf 3424615) (lf 5838725143) (lf 5838725143)) (node (lf 846773498580074636) (lf 1144024266984898588) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 5903624711100845686792) (lf 13490495625) (lf 13490495625)) (node (lf 111830139851395718072385586) (lf 1071964470836248644) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477269) (lf 878304192388087836) (lf 33537319477269) (lf 33537319477269)) (node (lf 1532083) (lf 109962706485292) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 8117288045344570212364) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756220))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 10805813401) (lf 109964250579008) (lf 10805813401) (lf 10805813401)) (node (lf 68723570860085) (lf 806225706689396750) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 846758098504220692) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 936845490254889100) (lf 3211591) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 31338833158153) (lf 900812294920142876) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 11812134960) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 909419) (lf 936836688792567840) (lf 909419) (lf 909419))) (node (node (lf 10330428900450345598996) (lf 3539315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7449600047) (lf 1035913684256079900) (lf 7449600047) (lf 7449600047)) (node (lf 1695939) (lf 90169080578056) (lf 1695939) (lf 1695939)) (lf 8121131109)) (node (node (lf 103914386186381) (lf 1134992877333479452) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702859460773) (lf 9298113871936450363438) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916693) (lf 7674728317161321299980) (lf 14295916693) (lf 14295916693)) (lf 1720444884563640382))) (node (node (node (lf 13490266249) (lf 3178789) (lf 13490266249) (lf 13490266249)) (node (lf 24741763391523) (lf 1135023667417153620) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557187765) (lf 806232304161914900) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806307) (lf 720660607472500762) (lf 6778806307) (lf 6778806307))) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416589993) (lf 774704905868115996) (lf 12416589993) (lf 12416589993)) (node (lf 12953559201) (lf 1112519962998456388) (lf 12953559201) (lf 12953559201)) (node (lf 110621361578709332567638062) (lf 11006427172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 101715631349897) (lf 3441021) (lf 101715631349897) (lf 101715631349897)) (node (lf 1450033) (lf 900814494748737576) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (lf 991351)) (node (node (lf 8117414157133615939724) (lf 1026927928699289640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515671) (lf 109964048662592) (lf 1515671) (lf 1515671)) (node (lf 1540295949585891350) (lf 8781316789903305113614) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 139654890127552))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 18144022454287) (lf 1144021519011135528) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564839) (lf 131954818089072) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 720654010402734094) (lf 14430150809) (lf 14430150809))) (node (node (lf 1155085) (lf 3408169) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 138551552344160) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021037) (lf 936830091722645524) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603))) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959808045) (lf 900815593455075356) (lf 3959808045) (lf 3959808045)) (node (lf 7121298999747529801888) (lf 120958292295750) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9372026984762366017742) (lf 130852890460196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 3441023) (lf 1269787) (lf 1269787)) (node (lf 62125695688745) (lf 109962437853224) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302181903) (lf 639588117598289932) (lf 5302181903) (lf 5302181903)) (lf 2023655))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 878307492130979886) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622761) (lf 990890333439754248) (lf 12416622761) (lf 12416622761)) (node (lf 1810651) (lf 8781532962685419290638) (lf 1810651) (lf 1810651))) (node (node (lf 10671480967) (lf 3309873) (lf 10671480967) (lf 10671480967)) (node (lf 125905692565637) (lf 7084261376612771282968) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564735) (lf 990890334647713818) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 107762474844186) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009381) (lf 8412553052910864777244) (lf 4094009381) (lf 4094009381)) (node (lf 8412670170696942895236) (lf 14764925020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974481) (lf 8117450201319434911804) (lf 1974481) (lf 1974481))) (node (node (lf 18143888236565) (lf 1135014318682636312) (lf 18143888236565) (lf 18143888236565)) (node (lf 11879686313) (lf 9297969755648862617644) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 6936669403027247153164) (lf 16174948557) (lf 16174948557)) (lf 16980598971))) (node (node (node (lf 4764803079) (lf 3178773) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293657) (lf 1135014320561684532) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227824150620029082) (lf 936825696293617676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 720657308937617428) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 14026907785) (lf 3375425) (lf 14026907785) (lf 14026907785)) (node (lf 11745419427) (lf 1080973871933161496) (lf 11745419427) (lf 11745419427)) (node (lf 12819325087) (lf 98417297113124) (lf 12819325087) (lf 12819325087)) (node (lf 15369576617) (lf 96767761055776) (lf 15369576617) (lf 15369576617))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 846773498580074636) (lf 9298113862040845713436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646729) (lf 8781316786604770230280) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 990906273405468742) (lf 2007219) (lf 2007219))) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661720085) (lf 1080958476622889004) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 90169349013516) (lf 64327672045637) (lf 64327672045637)) (lf 16980598973))) (node (node (node (lf 145138219417609) (lf 3326235) (lf 145138219417609) (lf 145138219417609)) (node (lf 1335331) (lf 1135014321366990912) (lf 1335331) (lf 1335331)) (node (lf 35738221977629) (lf 882803942785318926) (lf 35738221977629) (lf 35738221977629)) (node (lf 139652608213150) (lf 8781532965983954173972) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (node (lf 10920724719606218145800) (lf 9297915703657241051164) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691421873) (lf 12617932860) (lf 106115691421873) (lf 106115691421873)) (node (lf 137454927306978) (lf 114359947362336) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (node (lf 131403519221927) (lf 9372080982320913285148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 103363220307976) (lf 1925339) (lf 1925339)) (lf 8389566517)) (node (node (lf 121506840682645) (lf 878304192522305566) (lf 121506840682645) (lf 121506840682645)) (node (lf 9002857885867424759956) (lf 9298023803242437673012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 9395814412) (lf 16443482325) (lf 16443482325)) (lf 2089199)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 10551681742394114621454) (lf 878304193461829676) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1515577) (lf 1466487) (lf 1515577) (lf 1515577)) (node (lf 117661972889752) (lf 7674584203072756809742) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 147337511141389) (lf 3522857) (lf 147337511141389) (lf 147337511141389)) (node (lf 10773348923201055662114) (lf 1080990367493259366) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139101174472885) (lf 9932529684) (lf 139101174472885) (lf 139101174472885)) (node (lf 55531981545509) (lf 6936768489915630878746) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10182981046451145187346) (lf 3539287) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7181131821) (lf 8855220867485170778140) (lf 7181131821) (lf 7181131821)) (node (lf 1614019) (lf 2023494) (lf 1614019) (lf 1614019)) (node (lf 9372022478413690945710) (lf 882802288686039088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738707987) (lf 878287699444989976) (lf 50031738707987) (lf 50031738707987)) (node (lf 62126769446957) (lf 9298113868637915480104) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448463) (lf 5682263784414951669772) (lf 14027448463) (lf 14027448463)) (lf 1693419988264583224))) (node (node (node (lf 13221568645) (lf 3260685) (lf 13221568645) (lf 13221568645)) (node (lf 12819095695) (lf 1080971124630487086) (lf 12819095695) (lf 12819095695)) (node (lf 12416524441) (lf 9127780360) (lf 12416524441) (lf 12416524441)) (node (lf 1794259) (lf 114358739402766) (lf 1794259) (lf 1794259))) (node (node (lf 9597722761) (lf 3359031) (lf 9597722761) (lf 9597722761)) (node (lf 8412490009117514285188) (lf 9297870665461944008728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 806234503990509600) (lf 8523358271) (lf 8523358271)) (node (lf 16040911075) (lf 10335338522) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941055082509) (lf 9371783744745506291740) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736546106338197510) (lf 15972884590) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958563) (lf 12617039932) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 878294296783290396) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855301943827497320616) (lf 8855274919476792344620) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107603027) (lf 8117261023746805940236) (lf 6107603027) (lf 6107603027)) (lf 16846250171))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 10625756967207516225564) (lf 963877535123947578) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1548349) (lf 990868891822161932) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 8781370836397368541204) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 11879587977) (lf 3178821) (lf 11879587977) (lf 11879587977)) (node (lf 15503515783) (lf 7084261378811794538524) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 11006271524) (lf 17114325151) (lf 17114325151)) (node (lf 1080990369708572840) (lf 8117414157129253093408) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719375) (lf 1080949679992864796) (lf 3288719375) (lf 3288719375)) (node (lf 876635) (lf 8781343808202534502408) (lf 876635) (lf 876635)) (node (lf 2056371) (lf 1071977664975962182) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397525) (lf 1026927927893983260) (lf 88521223397525) (lf 88521223397525)) (node (lf 93091568025198314593337364) (lf 7084387489496965791790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 8117360102938608271372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980353213))) (node (node (node (lf 92919001325703) (lf 3522847) (lf 92919001325703) (lf 92919001325703)) (node (lf 319523) (lf 126457260564582) (lf 319523) (lf 319523)) (node (lf 68723570810925) (lf 990890333842407438) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 1071938082557181972) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 11342766217) (lf 6862963500321660567580) (lf 11342766217) (lf 11342766217)) (node (lf 12953575601) (lf 936856486645727300) (lf 12953575601) (lf 12953575601)) (node (lf 69826572574823) (lf 7231916400593078714404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893321) (lf 3506553) (lf 10268893321) (lf 10268893321)) (node (lf 131403384938639) (lf 900814494077648926) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432133) (lf 107761266884616) (lf 14027432133) (lf 14027432133)) (lf 112434676557187076642734132)) (node (node (lf 103914386137229) (lf 878297596123529256) (lf 103914386137229) (lf 103914386137229)) (node (lf 466967) (lf 9298023806540972556346) (lf 466967) (lf 466967)) (node (lf 16443416725) (lf 8781587004781436207116) (lf 16443416725) (lf 16443416725)) (lf 140204578824383)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 107213927219244) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639541) (lf 806229004821676040) (lf 8120639541) (lf 8120639541)) (node (lf 14228717720) (lf 96766553096206) (lf 14228717720) (lf 14228717720))) (node (node (lf 112711552966797) (lf 3260715) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499043) (lf 5829873772398985314328) (lf 99517413499043) (lf 99517413499043)) (node (lf 103915996946589) (lf 1071955127537877012) (lf 103915996946589) (lf 103915996946589)) (node (lf 1603345245796859940) (lf 96767358402586) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 117108257235091) (lf 3244381) (lf 117108257235091) (lf 117108257235091)) (node (lf 1342130966160048162) (lf 6862999529118679597084) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 178126521409602) (lf 13959299123) (lf 178126521409602) (lf 178126521409602)) (node (lf 1657386792661942320) (lf 8781532981377116962864) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404369013426366930962) (lf 878300893584719896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11216124835161333678124) (lf 7084333445201925619756) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 8389615723))) (node (node (node (lf 11074183301) (lf 3211535) (lf 11074183301) (lf 11074183301)) (node (lf 35736342749213) (lf 878307492533633076) (lf 35736342749213) (lf 35736342749213)) (node (lf 4094124059) (lf 846753699786547212) (lf 4094124059) (lf 4094124059)) (node (lf 16846119067) (lf 130851414065166) (lf 16846119067) (lf 16846119067))) (node (node (lf 10805698697) (lf 3522871) (lf 10805698697) (lf 10805698697)) (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 990890335050367008) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 8781587012478017601562) (lf 16175128805) (lf 16175128805))) (node (node (lf 5838675991) (lf 3539301) (lf 5838675991) (lf 5838675991)) (node (lf 97318390243469) (lf 9298023790048298139676) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 76974940848136) (lf 14027399365) (lf 14027399365)) (node (lf 1007699) (lf 130854501072956) (lf 1007699) (lf 1007699))) (node (node (lf 51129237069837) (lf 878297595318222876) (lf 51129237069837) (lf 51129237069837)) (node (lf 417827) (lf 9298023798844391161900) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 6936696424625011425292) (lf 14430150867) (lf 14430150867)) (lf 68727731888189))) (node (node (node (lf 10134610055) (lf 3473689) (lf 10134610055) (lf 10134610055)) (node (lf 10805829785) (lf 107214866939962) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311931) (lf 16577036300) (lf 68723839311931) (lf 68723839311931)) (node (lf 995415378645057692) (lf 96766955749396) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 792721504878035080) (lf 3293509) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 26940786663433) (lf 6346436651858344083484) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738222010417) (lf 882803945067020336) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 8117450185926272122912) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3424627) (lf 31337759285257) (lf 31337759285257)) (node (lf 3154436111) (lf 1026906485001322524) (lf 3154436111) (lf 3154436111)) (node (lf 1794253) (lf 87970057289736) (lf 1794253) (lf 1794253)) (node (lf 9224480056518695862450) (lf 130855843250256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86322065875085) (lf 1080971123422527516) (lf 86322065875085) (lf 86322065875085)) (node (lf 101716973625493) (lf 1080973873409556526) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509764628) (lf 8117414146134136815628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1720444884832141422))) (node (node (node (lf 110511187370117) (lf 3277089) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235080355) (lf 139651400097918) (lf 15235080355) (lf 15235080355)) (node (lf 95509714830349899919622172) (lf 16577052686) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1859683) (lf 130851816718356) (lf 1859683) (lf 1859683))) (node (node (lf 1220629) (lf 3293521) (lf 1220629) (lf 1220629)) (node (lf 101716168319113) (lf 774704904257503260) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559225) (lf 13154312260) (lf 12953559225) (lf 12953559225)) (node (lf 61030076833839) (lf 103365099356196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715094446217) (lf 3375485) (lf 101715094446217) (lf 101715094446217)) (node (lf 1071953480082833550) (lf 1080973872335814686) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758931085) (lf 1071931485487415304) (lf 13758931085) (lf 13758931085)) (lf 16443547861)) (node (node (lf 6936696433977169445004) (lf 109964250382376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1515699) (lf 1026930679088971840) (lf 1515699) (lf 1515699)) (node (lf 134704470204565) (lf 7231790287708884205582) (lf 134704470204565) (lf 134704470204565)) (lf 17114734785)))) (node (node (node (node (lf 1597579) (lf 3211529) (lf 1597579) (lf 1597579)) (node (lf 10805829775) (lf 107213927415852) (lf 10805829775) (lf 10805829775)) (node (lf 3825541145) (lf 1112496869227397128) (lf 3825541145) (lf 3825541145)) (node (lf 6241869851) (lf 103363622961166) (lf 6241869851) (lf 6241869851))) (node (node (lf 1216014782356905990) (lf 3178801) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 125905692598437) (lf 702645111196188696) (lf 125905692598437) (lf 125905692598437)) (node (lf 7084401006900703232156) (lf 98416626024474) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 8117414153830718210074) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 125908377182341) (lf 1071971072536854608) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194289) (lf 114361021104176) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539944263818) (lf 107212585041944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106114751783081) (lf 7084360466799689891884) (lf 106114751783081) (lf 106114751783081)) (node (lf 184725470322766) (lf 81373255860236) (lf 184725470322766) (lf 184725470322766)) (lf 8255135803))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 53330676293663) (lf 1026927929504596020) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559963) (lf 1112496869495832588) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555816989) (lf 7674539170375017906196) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 14027071631) (lf 3244349) (lf 14027071631) (lf 14027071631)) (node (lf 11342766243) (lf 900815593186639896) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 16577200160) (lf 12953575599) (lf 12953575599)) (node (lf 16175128745) (lf 7674584212968361459744) (lf 16175128745) (lf 16175128745))) (node (node (lf 10268893331) (lf 3457383) (lf 10268893331) (lf 10268893331)) (node (lf 103365905588388) (lf 954848889352650780) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490495625) (lf 6051198663690790535176) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 114362363281476) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 878307490923020316) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466531) (lf 954857685445673004) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 87970325725196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020088513050675216444))) (node (node (node (lf 1188972293469052934) (lf 3195163) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106113677893785) (lf 954870336271843392) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064438813) (lf 806229005224329230) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616360984732) (lf 8117414150532183326740) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 936845490254889096) (lf 3227975) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 31339370061833) (lf 7822176177757792567324) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568160) (lf 16577331248) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876643) (lf 990879885126320160) (lf 876643) (lf 876643))) (node (node (lf 10330428896601853558792) (lf 3228021) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7449468943) (lf 1080949680529866780) (lf 7449468943) (lf 7449468943)) (node (lf 1794255) (lf 7674638242969750470664) (lf 1794255) (lf 1794255)) (lf 8121131093)) (node (node (lf 121506572230797) (lf 1135014318951071772) (lf 121506572230797) (lf 121506572230797)) (node (lf 134702859460757) (lf 1135002771931267118) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330785989) (lf 107761535320076) (lf 121510330785989) (lf 121510330785989)) (lf 14093884496544902529086))) (node (node (node (lf 7379454317793297612932) (lf 3195173) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 55528088969251) (lf 117660831383638) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 806234503185203220) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 7674566195271317061658) (lf 7181492323) (lf 7181492323))) (node (node (lf 29139004465171) (lf 3473749) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879653513) (lf 9297933718055750565916) (lf 11879653513) (lf 11879653513)) (node (lf 106115288670369) (lf 114354578571315) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 8117504231320823922724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780617) (lf 3539325) (lf 10805780617) (lf 10805780617)) (node (lf 26941189365801) (lf 774711501327269928) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 120955406614536) (lf 5436465223) (lf 5436465223)) (lf 1040503)) (node (node (lf 8117414155484147122316) (lf 1035935127954047016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2023609) (lf 1135017070146060352) (lf 2023609) (lf 2023609)) (node (lf 1761491) (lf 7231817309306648477710) (lf 1761491) (lf 1761491)) (lf 17047716032))))))
set_option maxRecDepth 524288 in
private def p39648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c6f350918f121e1433650818a92196c32c90810b8240c2847c5570aa642363c487850cc5422e38f8708a10b06bc81e50818afe160c8408e2b0aea15fc8428f4ca113038c09450858afe16042ab85530cde4212843c7e71ea142167a887e70cd2087c7705083825212340965033835240ca840c57f1e7540ce7f880e52065218e4a38862a0ff17a40f98658a0fb20a44b9907b90ba41e621b819487b30f64158489d8e461c2a09cc195032e04e444e8212a0ef087c83ac7e70cd141ce017807ea0e31f1c3e68756a0df17b4094506d8f6a1c6c402506b89e2140c20650698aaa156c833c3c1077e009a832c2db0519418e2f48610a0c3247c453505f8fce1fea82ec21f0cc9416e47c891d0b3a152c3255055860205dc03f5047807215d42f985229fe306ec0444feb85763d6a785c66f0b4519ae2bb80988ccf00ec29344438cd6157c33343e5877a120c1f383e5088600dc14b80ed004d3726017853d0a4d36961dd811b08520f9a4e8c26b1ef126ee03089a9906a25cc40e498d8d660b42476c8ed0aa122be46888f090b3022c3c6c59d0ac320cc46288f882c315a42ad80811fe2098432d905b02c215843c681b9036e37223c6cdcf036a3c2a2b0c085010236920b0d05b1fd63fc412d826304c2411c2ad80810ac2020c4ee898d135226ec09a83b5096613c482a87f713b21df43ad84230f1a25944b78983124e22bc42c83f502c20adc02e837301b626d42d582b9057a26b436089d0a0b713f47f850598116415e41680631d1f258c4104da59d1e36940e68e94941b28344dd84611361283623184731419412e1b982cd0e0d3fc67f88081010603743fb904aa01b40344c050558ad215843345053823a07e2828c081010601ec06b504f828e08c2823c233208e1c9c8254ff18ad202142b080830cd2198c3018ff0a09b17a40fb504b8ab602042b08083209316ac2a180d6a08f08cc040808301b900562b48561002a130c331504585f60aaa21ec3b5031610f2821c3b508790ff61fe83f90461410603c80d6a07f260c4c0503d81ca064a81dd02b011540e641b88d192ea234281bc5e50a4540d638e85aaa067064c7bf8828a06340b4044502f8bd2195a816c517205720cc46288d8a053237c4b18838a04f3e0c04f48b9930622e23c8c77d0f2140962658372a04719e43495021897e4082455c77108560eec24782a107c9205640a88ab079d3fd67fa83cea0430b041cf8372a03f15842ad901d8a8216aa80dc3291e013fde1d987611fed40660bf8264a02f17643ab4ff78efa105c7fb5015899a1c227c7c2e107ea3e3c4425013842222761fa889d10d53fb60e58dae803b00740068ffb07d2122c1574fd99fda3f62456c2b92015206640c88ac879f0ecc1e7501192f623f27f6c0f7010a02047f68085010206ec0d381bf1b5d403e1dd848f084a1dd41f348178efa216440b896f0f1d40364c18964a01710847ffc77d1ffd40267fe82e69117253c4455007877a1eb4226481b903625943c75005821619140c58e40a00723244b4c96b12d140067ea896e87d70eec1f547018e020dda7f5c085077a3faa7ffc2e70f1e3ff6445894f12d93fee1dd842507cd3fe6210877d07661d841428ff78f1e0f347facfe312cd3fce2f4812e9fe313041184fed9fda07247edc1b31b453f6604280811fb23f6a7f7c5ad102e24042e94e3b9c7606dc72f48cb9032232a7edc08501023fba7eccfd91fb53fbe7ec8e409fdb02140408dbd1c9606bc740485592d621527f5c4bd08853fa6485893f929e24fa7f3c97b10a5254e40d89530e793f964298fe392f622aa7f0c81b115e0fd2444c96b111124e64c189389f6705741fa8f8f10a125364a7894c9c73070c71c40158ad215840428083003e007400a800d0cca3ecc12c82309fbf1acc2064fdd8ef20fa27edce390386363a7eccfd71b2206b46ce4fd7836e06a47254fd5902e21627e9c3bd0f0a1eb43ab4fd187760f921f4c3bb07d13f3e0bc807e9f9b3bcc7e5c3291ba13f26041808101b605fc06e4fc79272260c42849059272260c4424379930624121bbc377080e0de27e2c27305a13f0e46a8fc1928e21327dfc62d03390f8e1dd83e29f7b0ef43d3844a9f770ef42214fb98ee61f4a7dbc0ed03393ed628084ef0819234e4b188d29ed700d47b5489d92d622ca1b2c77f09721f741b28989129e22727d9c141027e19942b480269f630cbc0458faf872a20ac4ba88a09f5b10bc7b84fab92e62242406c08b105a203446985189f530234326882f1f4f251c48c4811902222627d2c171024d3e8e46b8883923e220a7d0c97511253e7e1aa80a09ef73dec4494f9d8c6615b27bccf7901153e6e16d8f99808e018a7cbc6dd06a20c5a7cac5fd0e7a241c7c9c97b12a93e464b988da9f1f260c4574f8d82aa092a7c5c89112e620a27c4c04b01413e1e0508f858a9a0c5a7c1c8291f0325cc41a416b82d610327bfc97310b93df642f8f7b92ea20da7bcc28f105a22064b188809eef190c3b287be924b249c4924f758b5a17f27b9c5910e193dc63c382c508193dbe26487ad088d3db63b48f62854716540564295852a0a8c0134f6b8aee14927b4c4ad047e138a7b3c7850e0a3d9616686b49ec719e434a4f61812209741004f5f874e02441a342ed85fa0bb42064f5d8822114426e4f5b8cf21ab23c5c77d0f15) (ReplayFast.packedGroup 6 0x43146f38f490b06160409c8e2b1ea21f9c83b85670c66421a09cc1391bce43141be857d0a96160c77084d90382425c41888291056247c4b98975114e21744398397069238ac2f982030452135c33790791d5917ce04190ae89af13641274139906a17cc09c90c50f6a152c313865b0caa06940f381d50b8233fc6f18e6909ae3aaa67fc627218a15f42c1858119fe361c7168e011bf20234414907512e6080c8664cff8b02431467f44d7811a0394414882d12e6258c42e884b09ad33fe2be821f0c4e41ec0468829105a25cc4b1885d109642a42a58e6f1d62039426bc19708ba044209cc5f3218a20d485a8de30aae1ed42be808b106220a4416891f12e6258c453885d109604e4714858921023d2a09cc57d0136087c05b90a91ae63d2c1a8839708da340c67f85570ab608cc31c87b50a960e5c1ca84d708ae134c23482d702723aac0ea86591cba06742e080e3022142d62c085830afa38ac7a8821f2151413600580192099420683a87e704b61ffa83dd0751bd141361a182ae9fcf10942834e078a1e00bc29e85248be73f9c86288350f6a0df43138e071bc63b7484b84d9106220cc48f88c50cb6195445388d9072e0d242e0857d0a920374070808300a202b411481f70be6145c79c4e07906a16047f390c50f6a0df42be80dd01c201447708e070c4e37a4854865b0caa08a48264e0789b2020c2c18e070c4e15f484b88311056247c4ba88a710e60e5c1a480ad040608a41279081209a19527f3d0c50afa156483d85830b12378c76e8f4b212e13647f3507b9e92381c862857d0a9616047158de71ea202348548829040608a44b9907b1d5d381e6dc8e070382361a7f3c7e71062247c45390b491fb3f9c47e50e58afa42a25dac343176920d641a8f2e9bab15f486b48a581ca043241ac8a5106a375486280cb1e91375641a90e501963752872c8a51e91438e0a68128a1a71fc433450938e861d343e94dd59baa424c4ba88a121a622946ea8f491c5616247a884d121b143861a18fbb175d437e39090dd8fce1c2a4d5c9ab04b626fa86dc72115f70d0c57d50d98e4242ee3f38802906b0c8c41a8ee1037a06ac26c81a5217602046ea8e2b0a9a0d3c1cb88a112ea224c18c8eaf1cda18cc21980ed034143463d38444917b144c3ab4835864642ec6ea88a51dc220d41a788bd0ae615f41a890d71c5922f61a78e28906b434426c80810a9a0e5c450889f114625d44b98963112622f441a882108ee11ec7158f491d5e10cc1e180c7062e35d4001826704d618cc04e8efd040600cc0cf809103ae0aac73682d302aa017a868c4d921a2224286bc71d2039433e3198668a17737541be80dd219e069477081bd038a42ec0e08d991bca43562b8862d205d433e8628dd51dc2136486789751142434e1cb90d1869e38aa867c82b011a379a866c85d2079432e4ba88bca19310b42834891886e42c423b889112e622ea858c54d2161426e1eb812ca07b152c81e4f2d869213441cb4dd59baa229405f8f489dbf1eb42224e9d8e4239f62b8901c9c8f06ac0d88e469cbb3aac734909d1e8d37566ea88a5016a3d226eac083213606946dc8ecd1baa06a40dd81c31d3a39747968229213936e60418edf045242ec73e81b51b713b7e0d28edf1b7242ec0de86331f6e366276fc1a5038207340da81c71dbe39f484e8e46a1373cbc84d82030452379c8628ee109b222942a5808d106220a4415891f12e625d445388c310ba21cc1cd847b04923d2475783c3032640cc0718e6d219202ec6ba50c9829a0b6c77e8037024e04b42f481fca1373b8426c909aa18f251c460509ba13643161988de6a18710dc23b50c1918a20ca452c583114a38aa47ac5e50cad229647a821f114a3cba85fc6270af23ea60f8902e914b22947d44877928e21da7d4c8f504523b847d480af1ae942ce1a490b3072e428e4488973113d3ea626c88f50406429485d90a31bce3d343378fa8a17707040d58daaa1473abc2a58de71aea40cc0468e6d106220a4415802b123e25cc4ba88c310ba21cc23d819304920f0c071814d0bd204b2452c8f5045242e43f3822f2176229477090a30356071475650a389b242942be8f4d0892428c45090bd92ea2452452c8f5045242ec852820321721f9c117857d0a963b8475784d90356112445088a512ea251c42f88bd10ee064c23d824901c603941e1814d1cda07c4018812688933abc1cb83490e361c2c3728449165310dc5948091175d42ee02e859706fa038285cc5811ea123d62c188f51c5542de38d8802a147152c85148f59e5e429447a80b10b0215f47a887e70cd2159c3198de7210f3abc0458831123e226485b48f59dc2421c7a6866f11e942d61cb83492169428e33790a291eb23d47a650878b0215f484390a6a16f42cc85ac71b0e1542ce2a68349216310dc18c50af815a42b602880e0a15735dc854c62720e9429e3138668a14b0c8c79750a3838a1932850c50f0aee00d43508524a13f021484ec0ed1f7d426e0418f2f06fa15f46f3909312ea22841cb839b06920b4c0568017001600640288d7505b6022c77e8831123e230c84c81a5039a06d47a68fbf1d5d426623d83c306860aaa84bc1c1011923d62c18e2b01063cbc47a81a50372072c7578e6d212b03b4319819c91eb152c3268919128e23d42d14fa98a9607347d450939056)) (q (ReplayFast.packedGroup 6 0x96c12a8b3516c22d3c269877f0fba26044c189210ce92a8639087e704664364130826316c22b4c550877f097604d4436c7dd10da084a5dac21721392bee42e80bf103520ce3f483710e15111e1de84c7088d206e42e81390b0a161c2be881b10662bec5da8bc70ae6435a5e3cbc7038207146c44bc79c1207346c24bb5834a2ebc05a8ba5974a07040d581c51b5d2ebe3198229010606740cf866921a60f0476f4ba5974a07340dc8da2974b36f40da8e8095f72bec05a8e0d038a38d257dcafb1dd607346e04afb838207146f94833834a15c4313865b0cae42ac41948a793da28441c28a089067189c0d288a7038206ac0de883318f236347028dfd010203b47df81a104564342419c627016a020c6d988331b41229e3138e0d114e02d46e048a7810606940da81c71d0a393c419c2291f6d206e42e881b0ae63754419481b9066217409c858706fa15f440d8d8b1c160cc404684d91062247c453839706921c8486f85592091206e40d8833064621741be902d15f5206e419885d06fa15f42b890b30272161442e883320fa206c5d74b9b877a111a40dc229045e13641be80ab06460d0c39087e7176a43845e48b9b0a0e1dfc25c879b0fbe103c2128bc713022e943b0881a975f41f442e88330272161c1be857d1c1636fc117822906623a0c65d85711bf21c843e28447068610dc5d750b38e42412283ed0e5106541b63ab8d870a2615b2816c22903fa436a57dc37d0afa1f9c39086690c6607f457d483390ba04e441985870b0a40b42b990b2a05b080c7768e371bea08a483e8ebc906721742be88330ae642ba80ec4d9072d20ce09c85850b0e38dc419885d027216142be808301763bb47ac8df51b061364198808d1062247c45388c3072e0e6c1a482d305b602b4783800b0032016480e8d3108f60f0c816501d8b0a15f439390cd1e8a42d480e502d8e4e150415886d30d361ad2419c85d027216142c38833016a38da419c1390b0a161c71b857d0c4e21742b881390b0a152404180bb1dda37d46c184d9066202344188833123e231445388c311b20e5c1cd834905a60b6c0568f070016006481687b508f60f0c158868d0d4214647a2502d8b0a19542f2902d1e89217609c857f1e6204e42c3857f10ba38ba817c627205d217683680b110b924f64b5893ca0db217410f813921d6020c2bf906d21ca42660d290991bd606e40e58dad212a366a84cc1a5036a071c0e690f8a0db217405b81390afe35ec09c885d220e15fc875832301060df42be8d191a3a37b40468831123e229c461839707360d2416982db015a3c04005801900b2015c84c906b20d9441e09c90eb220b134485bc7e7216d43ae2c2857f1ead25562db875690bb04e42bf885d1e61225e4aa873c90bb43ac09c85870afe3d4c7178ee7038a1364191885d040608a475a889721db10dc460c54b21d9225e882813890bb15fc1918f5310ba18cc2bf85851eae15f483a485d8afe3ad421b8ee709b207142a6854b220a11dc46088bb128e25cc44b885d220544163da857f0b0a39747ab5103832e001418d51018062075c076812ea1ff10dc6a550fd829a092287dc1a5035606f40e290f99d66425473850f780320aba87ac3c3025d43ce0d281b9039639fc84a8e4890db262c493886ca1e318cc83a50ef835636b2876c477032a3dfc45d50c38356430a875c1390b0a161c2bf837d0afa38bc7ab8ee72152136410182291d6a06ac83e8ded0af242fc6fc8e730f6a40f442e897311760c8c861507d8356152c198907d212d43a60d581bd1c7d37e66fc8229215104e609c8f2ea16b022c81585490a2e190c2d28c04a103159c3854f2d9e5a1c2a6fcc083215208bc6fc48358f6a397209cc8350f6a04e485a8e2b0b1242047a850b5827202d485a50e7903e21264ba8848a19f150430b50b582721c9c09c80bf106a42d46f38f4d039a43140478831123e229c09c87b50afa3b8426c839b0a8216ac3fd87e705a6343c1be85a50ff6201436986d50fd6141c34183fb0d694336393856f219920864108963114540b62a4865b0caa06942e0902d011d42d685a8138a19b14d42d550b58ae242ce2be90af8e4e4072855c7210fce16ac843c6050cc54206390905e9097258c425507b81ca065a83cc96912453ab642e8973119d24264b5890896530b041ba484d877a111209cc1391e9111260aa903d049221744b98870827304e42c18e2b0162160c4268e2b0b02429409c857d1652080c11782291dc23d347a884d90cde07143f384d710f2247c45384489cbb1f9c700c71b0ff52ca64268581214a04e42be8ee11e9a3d4426c81c50fce1c6c8678d0b0afa3abc859870b0dca112c594484d827220d43da8579109a07ac67fc6270cb521ee462887a909b04e42bc85810b0620d43da857d0c4e213471690a90fce196c33181df028e08c426087fe909b160409c88350f6a2134101822f045215e4040837d0afa33fc6fcc6270fce195433187890b6e179c3ff850707ee361c2b685130eae3eec3d94d878dca1b8c3ab4cff8c4e15e47718eb109b206ac32d81f11cde40f442e897310e209240aa80af1aed213641a87b5027242942be90a90afa160405790ab0c4e15e40408ee309b2196c32a81a503e2077c2e08e6f1d620554072810f109621344b189471146208c1cb8349015a00fc03041398afa) (q (ReplayFast.packedGroup 6 0x249c4864901924e2402495c94f1265225e4bd8896901325ec404491f92f625e2488c97b125d18964c1862481d3260c0744869930621a23b7c91f0edd1a0648f86809187247c46148eb92c623aa405c9631015237e4b188de916325cc458480792e6201a3b7c9610edd23ae4af876e8e7b257439e48e992b61cf2473c9570e7923964ac873c8d0324ac3404625922218922a8c8e90aa1238e4738550916b23942a848b391d61542458c8e30aa10fd645a83f4908b22cc1fa484191620fd2074c84101d1210e42280e89013210c074400990120022409c8130011203e40780089017202c0044807900e00227c4c5871f113efe01785249b93143c6e4466b810219aa333c50f0ccd3ede0428fbe833f02140cf419b810a066a0d0c0850341068e04281a28547020c15140ad810602b2226c3bd0899112e1de844a833b02140ce45bf8a2216fa04cc0810131148e287852281eb0f0407a43e787760f9a7b2c7871ec91ad63c386b48d17144c34545218a1e1482294c50f0a51149e28785268a4b143c2924279877e09e22f8c50f0be13eb628790469ed7143c7b54f938b82195a0b9c40d02e60f5c0934f8f91a2207a351c62d11e917c601d85750be21a8c29446298c5618a247ac57511e93dbe0a881570572404a5dac08317693cd62a9855f0cad252648f89489dbf1864769c59320b93ade34c869d0ead3a162c9862720b939fe2ca836d0e1139e62ba85e51301393e01b82ae9c8f012c285881f106e23740308063013e02842968137096e38d615c8df89bfb014c02a840c9bf3018c0308df3883e3e3a6eac7b50c321952482c90505c1209e4628826975f24842cf4acb8bf60534307492191e2246e59a808891b7143c2ba85e50076148a460c5410c2922de301906a827304e417c8f309127159c334486d87ea1cf47c988b085f315fc79742b585f21032156c2b500220ab2111c223081918a6314875690cb00140cb485f86021032415c82b038243ba415cdbb036a39fa3efc81110c915261a48392888b0fd446688b682731524058821f0466111404d808302721c441be857d0fbe42647a48585175e1f9c83a83230ace18cc1a188331f76200c130826315962c0454d8aef026a12cc3bf886c8fbf1524058821f02721c441be857d0afe1664852892120ea159c319834310663eec6f9470d92ea217a2a4c82b0afe246c19187e70b0a111409c871106fa15f482f87b50fbe02bc4498203045e08a4055870b0e1a159c37286a70cc61f4c2fd87750ee2200c268850708561524448c8910372071473f48919dca06ac75945498afe22441c385491a9643fc46045498a92011c29888db12e6370640e8062912715f409c8445105615fc2c2891b0fbe02bc1be871120be1ed419187e7010619a422185670c6618c42fd88330e161c1c3e983490d4e1dd43b8880309a2141c215889121f643cc77248918afe224c4488d4a912715fc2a68549008e14c446e88db12ea25cc449889f07260b6c44883171d16099c6dcc0330561368e010812c8fbf0df4388905f06461f9c3ef822f045202ac0fe8ba506862bac1c3880315ae31e621585068fbf020c2f9866921320dc4319863106863eec0fe87d315de2c0456587590efe12ec3cd87df15fa2e564c389690f15246e875882a922b185c36a8fad0d95226636a86d30d061ad2415cf490272248485284450e2216647a68ee109b23b840e287e70afa152c82f87b50c9a246c48a891f12ea230c4398477049e080c3348633086e3aba222c57d0c4e2e5405b80b1027241dc490857f0b0a35f46f78331011620ac4ba881f1f320e1c2c2857d0c4e41dc2bf8d1f043e19a43f187eb010622640ea8445033d22662be862720ee15fc2c280b11bde022c418891f113242c475b4b959b7202bc31381390e2215f463c87e72152417c6d18663040608a405587b50f961f143c490bf088e37e42bf83231baa2e546e08ca30bfe361a5cac7890af232cc5ca8d87012216dc32b4df99bf2391c7574df99dc23abc6ba8e6d09b211226dccc791b7215fc191862702721c441be857d0fce42a482f8da30cc6080c11480ab0f6a1f2c3e28447068637545ca84d921da3ad26eac7890ab2069432b85b70bd2361c8748cb2972b39fc21b88c107122e526dccc7906fa36e486283430afa04e4854822904061c4482f87b50f8a111c6ea85991be73abc5d6c4371759375676e8eab1b8313648764da38fce42a46c4c0ab0e1531e687589209793143c2ba853f005e40da5d7c5851ead248685c8f489037143c2b78522827304e42c3881b1c3e15f442e8921034a02fc40d81390b0a02d45e48c79175e36166c28db71b4e06b46eb4d859b0a06a40e18e9e9b0b3b3c0db8e7898f3376c79a81c31da52f2642e857d1242069440d81390b0a15c4313865721563cda5e3c81f166b25d4415492190ba02d440d8dd90272217440d80bb124215f46b385410e3a16ac044882b12ea207c02385490ade3ca40309031029a170430b4afb8a1e00ec29249218b0a3cda40dc81b10ba032c4904ad3810a42524a3c3bd1edd24862be81390b0e217440d8afb124216144a390d904b641d43198d8b036a380a550c25b1005251e0d28d8d036a071c0e68e051bfa38d4042821b2139246648c894711a9260631386569243206c42e81390b0e161457d8e370afe08cc3f387211542) (ReplayFast.packedGroup 6 0x48f62f6812c9f473e8c147517d8b0a45f291dc82700c544ae8958518a47317ec2e08610a46f0b6c5585235806215dc8e652338c6215b2918c04b0b0e027a871c51721c60182915c61d0c3614b403081372455438e2e090e2a45f075c1018ad2a45b05e430b522b8a2e1464296852f0b8e19e47ca5153a2a615b27d4c6271f5143ae076910121d619aa914c2a51fa1489e3f38706a39b14ec8e64fad8a763eb2912c3550145488e0d091ab0339488600283169f3f16247cf521f9f02486a90ec4170f1d486e1af8f88a43309ac004521791aa23647e08827242b4854087520f808e483a90ac00100c1484e2e08516a4230104907d1a71f1e452a906c4c70341482e48f87bca2230d7c88852098dc644ba903c83f1239481610180a2a40701048d3881f103a1c347c0903ca227142c02582070012444a900c0350aee179429d852290bf0bbc42f51ff830605bc20651fd966a3fc28fdc42907cd47e601080e305620f0c08651f786de0dc420651f5815a47ce116822f081947c62fd852aa3df08a40d151ed8cce41cc150812aa3d7076c8f4c0ed0341479e2b681a10f5e21328f2c6270ca9478e291852523c31a6489751df87860a428eec7110da5476e14d8026a3b306ec8b391a6a13705ec84d46238dba0c5a113c05700b21032111c2270445188631086230ba6475e48088e8a3ab16b433c85d323a71a5449588fea3a30aec482895aa39f16b42fe85d32022241a8e6c5ed0a45472e222890f0bfa24cc30d864aa393187c10391150325471e071810ea38b006415851c39b0e3e7235bc70b0d6e1c3a8e0c17b02d210328dfc159088a243a8dec203013d46ee43b883a9f9f00ac7e7504983b6412281ec207207a027a8dcc0e5021d46de076802b0bd205e409451b58bfe16fa8d9c04b0b0e081c0d491b1813e46be7c180889f3b02147ce51ad8cba06848d5c4c7124d46a60208060a327464c04451a782aa01827c3c34f04d63e1a21dc439087621b28d2c26b06420a3407d880aa34740ac85451a19f8220ba8cfc32f01150a0e1418110a33b46447c4519b8526009a8ccc1270ef604a28cbc7a7088d46562138fd0a32740ac28c5191906e463e59a808aa31b049c094918b8ef63f428c4c77907d5461e10d819ca30b14bc8c1c3490d4e1c228c0d155011545fe19490d78dba09ac86b517d8dba22d2837c03920dd45ee01082aea2f3458c7cc4e4f9c9e0f9a098c52f20523e22095c131001e04aa8bbc83722eb2cd48b9c3250115436610d90d8a2e3011c414882d1f223a3c469893b8a5e3e6428c85170cf20aec35687691276244434a516f842e43628b6c037055e0084094516b8d4e14ba8b4c2db20b113162628926a2b7456c0445167978e02228b2c32f1f36458e5e3808aa2c307242e49030a2bf23447479129a252022a8aec85b126d456e4168e8f00c14566194808b22af20a47c0905ca2ab2ed441451538c621d5a8a8c5c9021d453e7c18f88a29b000c2974f5b906220a44088f811eb5452e2e48516a29344fc4c15147900e4516414808ea28717ec3085141a0ba44fe7c1808ea27b0954056513b8fce110a89cc695125623927c2cf8520a941762c4905ca26f14ec29250e58b12439289ac509008e204c46c8516a2673e3c28b51318b2619a2897c5db0bd61d5a0bec61f032d05ae0be816aa25b23648608088a2573e4446751299f32449e1438518a24b00bc2f69106a247170408751219f22207288fc031025d447638d89610fce438288dc7e70cc5446607281b30325445e7c0809ea22b218c41d809ea22720dc04f5111814a3dec18b510f8eee17e2886c26b062d442e467861f11613e762c88f9ca21316442b651078a7a148a87fc5c10a5143ee16c828ca1f31c8c879c505217543be41b80a0a1db3e3c28c50eb82521de415284291fa143a618b889b11d943960208f9ea1c3159c383507584ea41d286fc5470c2d436e44b893aa1b3073c84a50d786be0c5a869c70f0886434635390c58bf614ca85cc273004d42d630f8194a167072404750b1839e4122855c63312c142a62e4851aa14b1a9c2994173806e05ca003cf7f0c3e001c0c9509d9efe187c0cb8007800e22c284cc61f20f54256076819ca0fb1f9c7b950778082027a83ac69b20bf1abc345505d80820d7c05042838506201a82ac041014141260768128a08f1acc8355037869e0c62816c2fb00fd404e3348feb8f5a13244264fd786aa3e227e5c001013d3dd601081269ebb080c4664f5b8142000c18b4bb59f02260e1a78f8892f73e040208979869e0282224c1a7089125d62bf8bae92e715fc2cf401d884a0072419c595106525ae015905492c7164486f49618b2241d24afc59520ed25762c890d292b71e047f5495986423f2a4abc1af1fad253e3c08f5a8d5b1e0435645178a12145a28dc5090a35146628485188bfb1e0c2fe49338f063dd23c7c77d0f1d1f6e3bf87da8fbb1dfc3ee47d78efe1f5a3ecc77f0fb114ce28585328a57142c29545318a1614c2297c50b0a5d0f361d983cc87a30ecc1e8452d8a1614b2498c4a91eb924be0e78bb4924f0ef486848cd8b2242a2447c8cd111d21be466886e90b7233442d48e792d6239a422c96b108923164b5893090272314409489b918a226a433c8c510cd213e462884e907f231441f48b592ea22d2004c975001121fe4ba887e921b)))) (q (q (ReplayFast.packedGroup 6 0xf5409352db8392022296cc0470a594b5e4578516a5ab06dc04448e591162392969c2bb05c94b463ae878aa59f216c49452cd8c66067a163c02720ce0b1c20647a58f461e942b652cb89721f62964c35106314b1e28785750ad94b162bc81eb0cad205e3af881702b94b0e25784dea58312b426f4fbf8ade3efa24dc49b1b494afe3ba8da4a57b04240ae44478332111a95dc4ad257310743c792aba006137a93dc5830b3e49cc05051098c4e44227c1c2d5026e4ad2784d25712e50be6798927b05f2359a70ec3370131215604483f19f06486a17cc2f907e215fc2c18f09016638721f8cf2f255621541f852b78e76256a42ac85511a623cc9338f3290ab011c28485190a2e3ccc93388f111de23cc7c88e8f0a5e14b403080630f02054c39d895b22fa48341db876f8772002239dc94107e7243449943f1a556011c28483f111ae233c46c88d311a220447c8882711e614bc296806100c616744b98781026e107c15d8f330e764ad42e486dd0d521bc4458861d0b6618f42fe890b06f22434445896505c21e441359135062e0ee407d82870ede23a21f8c0470a12146428b87691e66452c2e1873b07e620747478f9111e614bc296859d12e61e0433c863b116245f437087151296242447383f112650fce3b4804700c2018c20f88551f220fca42ac41f0a5a04dc0ae92a710a10fce477859d12e618ec45a917d0dbe1b8438a894b129a21540ae83f307e22392958c35f106e3e22955d2ab256e4ac478652b7808e142446b88cf11b2234c4088f91104e23cc297852d234e0184031897302a6056415d92b50dba1bc447185b30bfa242c483888b05c209ac403831d0772063c40452b58e2a252c959c93d12121ab439c85fca56318e402385090a32145c3468769256623bc4798f911d1e4ac2957d2af00c14ace31c804712e61c4495992b5103a3e047c8852f0a5a1a9c2fd92b722fa1bc430c8f8919d6339c70f8593254a198c267822d05da1b3295bc63924c54ad602391a71f523982959c047103e2374958d1a700c214b4957c153239d4ab613782bd062d4aae78692a981923b42953c37912653b36135843984e209bc44342f988720be47668dd8a4573a3c87150dba1b6256a906c04724553b36797928f1d9a3cca844d20d21293b3602386391d9a17a48178b35011206940d49088a1e719e40ac888785c2221c34a50898cae18b4750502f808e4764284881f11ba23c4030852d0b3a054c1218089206220b48e788d30ed21462766d1d91cc110e67868ecd08723cba6edc63b0a2d1cce0f3902e88731ccc0238509211203dc21c8c37187636dc6eb873b11a2146428b87690b86376c47788f31f223a3c297852d00c2018c33c8137083e0574428893912a6256c30e917c9bb716744b9863b0e2245f46ed473b808e207c46e806100c614bc2968137083e057415d885110ae0de444589330bfa0b842da826b226910e607b80470a1210e459a88d10112022c28c851706521da479981b70c8a170c320859d116a23bc36f830d1f221a54004852d125a0ee409d80e88873011c284881f11ba0184031852f0a5a04dc20f815d0f02214421c83790e7617f2844c047211236dc6ca8dd72296233c46c88d31f22209c479852d00c225cc2fd814d0e221414402861110061e847dc50899cc214248b08f328e6743cc2f487331b6e079c4c0473381ee18e42848733166a022404581a5065242228aed15d0d2942262f480470cae186445a8ed11dee0c340ba803721120022399c0470a12207c46e806100c614bc2968137083e05743c08853087240441db873307721cec2e99134a54b189c92a50f3a1e6398221cc047103e2374478806100c614bc2968973026e107c0ae82bb10a2215c44582e1065209ac04588290872201c2da80e8a5431a3435382d30d9943ce023850921e6234428b92a11bb14a8e3168656a543170459a80890116069408381010cae018400486191d1e0c3447150f3808e142440f88dd00c2018c297852d02ae054415d8dd921e6041c07c8517226a233c46c826b21820b840458885061a0de494fc8b1253b16cc2fe50f3857614240449031105a173407e88d3228e14641708f63110f24444434ddba1e6376a94dd1bd04c94a662b38656a52f1e3c80184dca52b00c40f88098a52718cc948c1d721294a3e943928d8ac2499a945c52d251317ec88d528783860222942d2650b394a0e31681a0a50306040b6840ca237164488d5117a22e207293fc1b70c3e192a21cc047106220a441688111f223a3c296852f1f32018409b82bb083e0574428885712723f84445843905c20ca4135831506361bc436f86aca30f18cc8c35147865209ac8a3527d901620b293dc53b1e5149e63379277840e49d62c1926b0b3949ce41f88f8a4e3080c334526f8c3e49b645888eea4d723bc7c09076a22703948895269840e027a933c66f0b39499641388f8a4c73cdc79992618fce16443138662a4bf202442049d18652274292ec04723b1496e38889749d9b160c766525984d60a3a92bc8df11e549562c98664a4a723dc2cf52518ac2022a927c61f11693b362bf8ecd1e1202f470e5131843e44c2926cf81113d492e00b807ea49318cc0d0524791a2145a922c58720ee40e428c524384522b4a875c03521d548a63bc9228a483080c124523f86921c225cdc7a71735) (q (ReplayFast.packedGroup 6 0x24c71284db21ca3d1439080931c4a1ca478a84db00823cfc2c1897889b71c447c088ef0e4e136a5d6c033175921e63ab8d870a264422224c449049246ec83b485d8f9e07d42bc8cfe902b19bc2d040938e523c543888815006602d40588f3f1db2024c42e820310f23d0433784db11f221ec9cb93bf1e522eb619d809890f32174101809301623b6440a80330e523c545d680991f523b643948f1506763ca426c8e65268a0554124887920c240725d6c1a503ea07c40ef8f291cca3a9c26c815501ca0924439870d2659217604980b11db202d440a8033175a3d049c9809903ea07c473287291e2a1c449528f3b10ba17ec023852d2242469a9c9c0910b26189c85387f30cb52eb60588ed9016a20543948f150e22136c47b9061175a40769e2901c975b1ca478a80b501621c4476c84db11e63a3c40a8033012602644778f911e7e19bc79d80470afe469c2968e650bf607bc0eb84431e523a9c4a383231759136e9e38f3e812702c476c80b51e7e205402e87291e2a154c2ab8579012602547a0866f27264edc57b93af1cca05549e4838b09b54f2676c866f153e2ccc21681850fee050c33144db8e22136a9d7ced90e523c5433487f30fee2ccc26c93aea76f4edc0d68e65212a3a9a9c9c0b11db202d479f85791e8219bc04a80930e523c54388820301564e4c9e3c9731e754e4e47c887b272e3ca47c68e65272606b457b8b0b0702093a7c6c1bf1f194b2636e92c8a78b1c6c1a88f449bab0394424870d2196043c0cb84770b8237529e1c42f06054f063e28756902b3bec3948f1505b61c4405a8f3f09b74e9479d44d588520f8a147c32105b6168c47888f711e621fc8308e8f07364dec031806709b613540018043008a0554146828f10821dac40a53bf834a092c26b81551e5207bc732501d8e523c54388831f0676407479453bd872a22848308fa111ee0c5c2a6859ea43f487c47753bb886e1b7484e53b9829a094a9dbc1a5034e06fc7538f411f6e15e49dac00f01314d7682a82b90082027c0308135096e4d72936c565004d166e936859a80930124105809ea767080c0a68264a763377c1958f28a75f3ca41ed84a4a75b238441f921aa1ef002c87b53ab8b0a4dca7c5c32922fe3e2c859406580ca439c08653a98b0601042cf93a7a4ca018a9d2c97324ca3e629d1c32901153ebe1aa8faf01194e861928ddea73f20dc59a92daa73b204418d539b886e06e40cb421581e208540ce5399884e0f8a9cbc1c509ad4e561ed82aaa7273a9c9c8c1d924854e3e174827305554e3696f92daa7170d7c98f502f8afe40ba9c4c02f0a4d4e1e20b83d0a70b0ed42598444a70712ec3ee508b8b2a0db484552e58b0e4b92565c82d1d1e20a47c880470b0a0184565852c95f715bc57d53818b02167a9bfc6db227146160258f811f22461405043dd855e0ab413a83dd0ead4df61e184330f6a128a9bdc4d907354de630f81ad0325441e0148577220d4c3e29d85e5261d4b967c88f8100964b9404f92f38bf64bca9bbc0411c6a0a1c03153758ae216aa9b9c0470a5d4dc60d28f92a6df15c4857536d8b822452398c7430bf1175e3a887430bae15bc2fc45d78ea21d0c34185250bf117462eb87310ba14af620a92bca6d704f449941638c861d942eb415b82c60fbc0ad47d78f2a1f5a9b4c5770a454a8e0ef92a2a6cf01e49b2c42f03094d8e2fd814d0c21245630b860d0286245436a83f900f206129b0c1c703763b429afc0410b0620a44168f811d1e028404f806300c204d425b82b926bb107c7d9535b806a14a2942d28500c14d662a1922ca6af011c030535585ea0ab26d1c0371b460aca9a9c2e11ffa1e3a9a8c09106854d3e39585aaa69b16b42e9534b850a3bea3c6c78d01114d260dd81bd1bb14d1e0208583137726ec83b53459e523b640de8e64a68706a40445341875a1b5299fc91112cd4cf6072932ca677002c8e253398b024cde389859ea66b10dc23c5333840e0642998c037025a4cbe01082b0a65b10dc0c8532b8b0e4b92994c5830b394c9e0e38088a64b0ccc047530f8aea148288bc1f302553fce3af878e824315e40fa8098822f048408b8026976f010488b806297630eec1e08ff2974f2e9c988930e974f4c446e84b9f8f962012250c1ed09412e765ce8bb7174e11445d84b9d973a2ea422e8b9e973b115c2348b9ca64743b403043e982460fa2990c58301414c7e2c1931d808226ec050531b8e361b5288fc3bb0782447a98cc1ed262f1f3c32c531591de167a989c145004d0fa63bd83e8a6234c4478683331de54c46198832f1ded4c3e6ec832d1b8d4c36020809ca617160c05140a58096161c05253098b06167a983c8af0b3d4b5e96b859ea43b1d8490e5305917225da981c5470c294c0681d8516a5ff159c2af92fd8f0e1e1438352fb8082018a97cc037024d2036284880ca07340e47c45253872e21748309252a5ef31cc7c48d0aa5eb37f403f50358b1a40d2813c041204d22763f3889ca5e7080c33252f19f96064a977d26711e24bb6468914aa5d720b4469851725d3170432c465f809614ba32cc6590aae197a901c1a724054b9e0ea8fb6a5cb012c29652e38c66086c33252e1a132044422e864ea233187c88c491d90ce247248cc5171232192a96fc5610b4138d60209055013e018c03084b7026a0dfc71a52dd82ee) (ReplayFast.packedGroup 6 0x20444419259070e4432a5cc61f297152f631993c92026527a251c33b07b607bc25154bb800a04428d6c5e9279246b2a5cc1ad0c95526ea4d87c50f96405c9514fc584461acc7e253b78af24edaa5bc371045e0a8aa5ad1ff0c2d52ce17786b30da552c60f093169f8b088c0558fc4a95f15e431381f50cad52b619d9394856b0bac15a54ab815e379aa54c62d0cb9529e3598fc4a94b0f5c15550fda1fa185a44fc4d9035610dc1cb8865113d528e07681d70251528607681d925f1527e0ef949d8c5a067aa4dc57903be3a02a4cc63328d91bee1a886faa92f1304283549583ae50623e8ce810cae1f4431454939d0247ae3e586289d03196c32c85e70c5138e631691ea92af255c71c81bb03923a0271cc9571c7239028edc2a923b545ee007917a85e30bc41eb82ac9dcb07040e68ee4a9230804a3681fca91f187c0db864c9eab3bfc3118f549d9f08a41518e4b802e068a722ce4b039a07247224e4b9d9e071c725544f836a10dca27808e9d5b452c7569118a05740ac8a5548da4a2167aa45c6610c21522602b822d0c0603ac0b4814a8c4709ac31154878b0a4b626d1c3db1b460ab4a42c14d05a6019aa41c155234e0004086546f85e251baa40c5810afe3d3aa3fc64d0a961672a3ec3c1077a06824a8c9510e2951e607681d928f151ee0769479806e0f6c0975477845202b2457c517115e168aa3ac17525f151ce44d88f8a5bf4b7c044547180260094155546f87a60ab2a36c0ed034551ae3bc8fd0a8d31e240a3840ca8cf1e1c366546599920ca4a2b5463900e2072a30c1af0321517ea288972a8bb0f6c1564479865611e29ddc1b92775444e2c39112a3c714ec8f1503d834e40f28e4c1ad23913e1e1908f86a8231db4a0853d586464f52a2dc57f24cd205e2118816a5771d6c95d50eba1d64d6a88ec59122394e6e30f939aa5bb1d743c7516180564b72340c50922c103a61dc80e88a1b143434048438772210a404c3b910114e3e016938e8cbf161c32f53878ec24e1a8e6c039239946d631791b4a157086c855509983664262a2cc593045e133405652958af24a529e4c57927914f7624693dca7e7123c9f95369806a4da29adc57726b50fa621483e889371dd424d50758dc641d2a2bc3b5076e515636e831aa8a751442cf4dc1900e3702727ce4f055951464578518a89f20c436e939ca89b151c36a544b876a0edc195831aa80350048bf544983b646daa23d393267119064058838861314241dc83b71a12012c2c38807101649f4414883901163e241db85090772201c46788130a2e190418488ec839f073c10c9419097a099293ec3b9076e49f40445015a02a1c1a1d9c3b9076607240885395806e4e528d1d1a325b54dc628b93710111511628490308cd700d4335544382aa043284fc1db213d500640894009f7f14e47df5065876e0ecc83254418afe4dcaa1fc21b0c66074c0ce543d8b164dd2859c6a7218a1992815d02b216550ee8ff807ea87320542b093ce976b2ed4477543791022252a1ad2131e6950ce5e38066a863045401352158b824c0245ec511117946b62bc81f101da18b48d69290909f19bc2e48155037e416c413884f242950be29d90a0a85b075c92151b9834e46e2a15c2db27492bee29b86a115f5436631990d8a85318b40ea88f4a4d7160c9359266a84f233c46c88d31f02209c47980a100c60e1c2cf52a38af24a8a7d1cfa30a31507616d832100825072a12d14b02b9508e0cf81a301da0802a10c72b01ad507e2c19266a83b018c7c3c81d1f02207c7d08f86a47748ec46c44c5890e1312a0dc44f15da0f8c1f584250eea2bc422b8afea83303b40cd54178c061992a0ac7990f7d50163b194048ed71dac1e75413835e06cc6f854098ec650226c2c08501022e965d28d84a823042c322934ca81f1dec09191faa57f046c95f540d857a1bc44a7401d8ef6048c00e540b88421e3aa04c79908c21ef2a03c4210f214f7e46489690f2112d625a93dea80b1e643de5403a07e4faaa00c83101154ffe09b815ca52f1d8494b53fd88221d9c1e6881927f725fc3de53f98eb61e3a9fbc2b905c14fd63b383cea7e710949f8c7751fa14fbe08d81f6a7db1e6482153eb8f2a1f6a9f4c583204f409c04453e7a07e1f6a432cfab1efe0c6418a854f10c94f9648f8966a5731d6c95c53e38f9e196a9f0c04122ce018a9efc79b0fb5461617d80d69f0b20a47c0883110223e12863c587230911e60da8437011e11e4863882ea7bb1dec0928ffaa7b7222417053d99d1e017a95fc085010207dc95f81fea2930c948a452bf823615a42ad842903da0f9c95f877b0ca94f5e3f582210cd1024e3938092a7ab187c21b939b0fbe4b229e9c5e90c2d4936051924d072d4f464c18f14a79f070c04653cd83de04a2049c71b012510661ca8419072d4f2e79483311bbd4f260fa8baca76f077c04c40939e7e3d143948f3b012638942c0804b1e2a0d540508f8111de1c444b94093a76e377c04993c7815e35ba99fd33f0d254f162a38d6ea77f09ac7cb53b78e523c549db88f126714ede59a872922e63c52049c7291e2a1c440498ddf0e4e3cfc79d93af92e64e4e8ba88f0a6f71f2c9e053458fa21d5a996c2db065e0e6a8ddcf8112f1448602e80dea03b0cb49bd4fa992f2136e7c09314889306c410384d902aa1122049c7291e2a))) (q (ReplayFast.packedGroup 6 0x4e493355018e221ba413d857f008e516c2ce8e751e660c8c1a58e5d09b21ed4a8085192646235c12188c308ee10dca168eb8aa0313642bf827b0d1a540440f8825103a23448308f910a2e0e4c9b9876910a55406023935700c6053412182d30d9a1a9ca2088dd2196234423d8517078653fe2e0933087931ba442781551e660c8c72e84d9037a04e47a687b5008e4d5c991834b103e209440e90cb20c23e4423d839326e60f244294d898b2a53fc427945b0fce39b40f78bad0aae15646c48668a9ff3494a7ed0751cba41c4a7dc62f283717fc88d51f984f61ba44778f9111e63a3c47888d10a32145c3b4887911f221ec85e859523f23cbc9bdc7e71e9a397433781c5272e1ed4101864d0c3219a28fcd1eb23f12f0e5e18f0b9e1625cc7a652418dbe1b8489c4bc3a3d623c446885170a321da44798e8f11de3e44374827b23f221e47978f4d06461c6c33781c5178602445a751f991e2234428b85190ed21a342e088f31d1e23bc7c886e904f653c443c8e6ca3d723cc747884f02aa4d5c7a643c5809e0f1404188e6a1f710dc0d58b1e91cf42fc64888e6878b4f244be81bd09b205542bc803301060f147ae82489bab0c8c43ac4371ba90f16313815510e621d442488d11d1e145c28c80672906170434682d3078619548fc82b10f9646d401283bf07893e5e96c93570bf6208c9528877248125f60418ce711cf120c72e48798afe011c9b9806310a70b5c7b142518356094a0afc65923d6195a027cc311aae013c284815f1b064ce447888d104a235fc8a58d5d10a6360a128cd5d267223c4284825110a735141358f9684a3506c99c415f82be30b404182511cba120c9338d7e890715e4313911b0bfe0f563e287cb10f10f166c3910882bf357428488f111f2234443d85190a2e1a3434786910b8253ec6bf914b0b8635147d0887f217a057c9bd82518afe35d20afc32104d619bc6178c2b0a9e1b5c370889711ce214c4be82511ace13640e2939704a604d40af83c521f509466a2866f185a113c12894fd1a9909460f7832104d600c4076910102520f0c1ea83df029a0a3412885570c6a18dc04c875709061abc345949504ee088a128c0ed03424a442198203062a0e1412854fd835a1ef432642d985b208140af54fba83642fc6a251d78b5a475c9a6541b91e2234428b85c1219652bc6ae832101ee359c19f84d9037a0f1c23a84372836077c6a654f9a9f20ac232ec57903e21972a78c033067653c2a7cc021025d53ce04890f6809f013ca798d829f2f3e842c086dd1f2e4dec18f92951afd53ce99c88f720c223c446887130a32145c34685c129e6359ca7bc4d929eb0d441918396a9e700cc9e4833b1afe452c6a294f183de0f6ca76c12f00420aca956c0fd100d013e6ba804f25594dee45a86190c3e35341149290a55b30b4a2d8d7f0c4e41d49bd404f9aea23c44778f9111a215fc3748c2f185609ec28c85170ed24ab436f86e10d2a24b44a985ad0a5a14ac0278f62a55b234428c85170ed217047c88fa10afe1ba413d8509116a53b46b38323255a14bc001803f062e0c6c1a48437054608a46a654ef92561a52956d2ad1ec547a60eb91e8a9db4f246bf92ef0c3e3514a3c8d4ca6f71f9c88d8e010bfe4deaa75c3db266153a60a780e0a9cf4ce447888d10a32145c3b488f31d1e23bc7c8858126ae4dcc96c86a90d2a054c2d6892d29cb0de42fe490192e64e9447888ef11e60b5c4688f911d1e145c28c937325b2469c3b4894f269a24044a0434b870e0d2c031881f103a23447c885170a324dcca71c7691ec73d8c4a789391259053e057814ea9c31c44401414f98ae053aa67c5470da105de0bb94cea9bf125c158502d805a151c816414f829e02bc6f654db81e2009aa6bcffd05c92ee61dd83bf0561053e057814e957716042bf8f50931b3ff43c8414f9bce36fc6e894db029e234c479933928b637d46f888cd0a8e397411782290f9e249c1a08db11bb22e9c21b8baa829f3744a6d8dc7029e2aec4c64b6f865a0f1c5d04abb9b8e0144151836f06e20d044ac8dbf18a6151c8ff8b6f157608f45dc414fa9b6371c0a78dd1131b37d499c88f11f4210ee13589591f2d053e05594db029e36fa15bc6a723e1053e02882031bce37446e38c53045a08bc114885f1b62053c15b86b3131a099c1a0895908761716388907c887715fc2cf88f10876535c6cf443b8e1a1464348868f0a2e314462a85090b8a069c07281910012151c0268b7d05b210ea0a7cde718a6217c02885190d1a10340a794dd8e2251320a7c57f0b3e23c4386840f1b8e1464348868f0a2e37446288c5506822564a6e802b00ea01c46cf8b99157617140d380e50696053c21d8190a9bb314ca1d54db85f63744a6d8df5267223dc4a488f111a21c4c6f3857f0a8e146434686d10d4e1beaa6dc02d18a60144a6d836f06e20beca1d54db80a20a8c17d94a705f600b46298051045e50ea17bc2f705d210321a6c34b069a2102a6cc4330639535e2a38fcea9ab17d43ab54d383b206828b5c00322d61b42a68c1410819533e1eb92f8a877151ca1d54cd82ce03ac0a5507f8f9e41faa65c9490df55326111909e913f0c8c44f46fb8dba1beaa63c6610ffd529601682f7294953161ed9116a98706ac26b54c1899a12fc3ff5151835a05540729150a1e3165411490f0a97f) (q (ReplayFast.packedGroup 6 0x8a495285fb290e3d22373cee7217e39cc37387ae9047164c41182292979208e85f8e7327923cc40de8eb506a210dc1918865103a1b9c8d3476ba17e39cc0aa85791a3a346437391a7103e208c42488770ed63c0416d87af1d6a08a40ef92a31f6e179c2ec802323851ebe0aa81a701ca019408783c70b8252bc798476ba17e39cc2bc859327923cc426c8323037a092410194bd10ea3ad2373c0471e9117760308063029a0b4c998434d8bba0d3232ec5e9298916666c39152809f053c02794e889a7256c15d81591209120e1a48f7287ff17fc3ab43c58f5e112a027c04f1e36013c1e283ff1de63c942c08ec71ac6011c241945b12e63c8438890bf1cae05548d39323103e207434688d11f22145c96c93730b8217ec353861112fa4a92241cf25008e160447888ef11e623447c88e8f0a2e146496c9357234e1a4409b88d11e4a337466c8509239e48348be43ff9ac63b1c7928f1b04f6160402383ff28b6167479093c9217e3c3472b81bd02aa469c373881f103a17043868f9125463e5c74b823f26790ffe023858111e223bc47988d11f223a3c28b851926e64d5c03187690d5643ca1e2c04f1d8e358c0418f1b19b6337c1e2945b12e63c8438887e709061fea1e2c0470afe23c447788f311a23e44747851926e6018c1a5c68d0d4e0b4c147415f8afe1674073c0470afe23c447788f311a23e44747893a809f039c027815f1dc23b041a593391dda0b6c2bf8f9b274a207c40e871111a23e4428b851925b24dcc2e0868d0bf61a9c1478611085e0c0c1b7907c869723cc7478f9b1dc1057e073804f02be3ba4770827b0afe0d2c99c89730b3a3bb4388859520ea1f9c40184d1078a145c4678f9125b24dcc2fd86a721c2198a1e2ceed1cba1ed465d8cbf0b82171c2e486451c9a0d348388ed106460f1445d88bf1f223a3c46988790a310f1623d8477078610dc8808e82869b03bc8da434b8afe23c4479834d11a23a3c76885170a32452c19d85c10d1a368c726415f81ce013c9e48ed104f632ec65f8ee10272011c1a6933912e63bb483a834b0646057c40f88dd26ae018c96c9373029a0b4c2fd86a7051e526c34686111d0614642f48437119e39340d8886482bf15e465d8cbf0e1a3e8446885170b824a8c7418437062a0c64002854f032e06940af434d808e09ec65c8cbd11e223dc47788f311a241847c88e8f0a2e146496c937326ae018c3b48679026e107c16b88790d2a1c4c4968fe109a653d2073c04f01ce1d2c39f840b07fe1e1c28a8d0f069a0c0c3528cd505b64e9438886cc869b09eca73834d1a52516c47888ef11e623447c88e8f0a2e14643b48878869b09eca73878508120ffc31c93c90b32141ca7040e7809e0f1432e80e6851f1c6c36640e791ce375416d93390b2647e413583211f46039c46b88d511b2220c40888771f4e209c832828d23d63e6c0ac81531e9a34347a8937b0ed6499c7f1854d069a4432073c51701ce170440f93391baa3c2c38891f926c647ac7cd814d1e9a3d4493387e70272397440181ef091e04aa073cdd5064209ac28b85c1267247e49b182db217a21fc14683c32202039c40e887123d63e6c0a6828e81cf039c7a68f511d5e19bc0d6883528fd039e7c885190a2e1da4284857f008e516c96c88071d72039c8e753639cea516c73651f985b6142442781551e9a47ac023881f103a21fc468851704d60c84403810305193756781945b1df9239e47888d10a2e170447c887b11e63a3c85e88e723d63e6c0a681551cda0a3e7a6866f0b260a3c38887131ea21f9c72e937b10063cbc9f9849502550a3e6868d09051d19761e2865d009d25f6366822d26c9239e47888d10a32145c3b488f31d1e23bc7c88efd29ce21e232ec65d12fa4ce4041885d067e4a544738e7692fb4ce42bc815523d6207c412881d104621fc46890611f2221dc28b85190b821da48fc93632a0204e4951897d1e6e3af426c81bd1ba925f60aa897d09b206f4191839304920d2410182a3007e540c13583c70519540e1a58efcaa031704a5753638b3e52bc09c51f985b60b5c77e91179ec6510232ec50911e223cc4688e8f0a2e170488b85810dba22d430c91eb029a05549b1929503e2197419f84990255445e8fc88f111a2146428b87690b8223cc74788ef1f2221fc9b19295063e520c16d826b051a019c1e1814d222e0cfaa41c8791df94d8e7298f9b1cd947e64798e8f02aa47ae9ab806705b63bf26c4c2750d15240696c936326ad1b9e90b85168b3315fc0238900878b013c1e285990dce4ce47ac945b1ea11b9e13d88f111de23cc4688f911d1e145c28c876923f21b9c47888d10a32145c3b488f31d1e23bc7c888f720c23624a7b827b29ce3cba6c4c27b1b111b9e47888d10a321a3428b85c111e63a3c13d833b1b4647ac73b94e71cd916669e4804f0dce4ce479b84d9217e39dc0aa81bd2906540440e88231f2221dc12985991f2e3d42a80c15526ae3d42a41c9731ea11b9e13d804f11e223bc47988d11f223a3c28b85190ed21b9c8fcc7131b1321e47a846e7809e23c446885190d1a145c2e088f31d1e21249e485790066020c2c98627217e19549518657034a0f243738e771cc2390c5e1c351113d1b9e0aa948300ce0f0c16982b08793009413a856d0f4a1b9a1e2c04f078a2f0c8fc871104f636241e495011e9a) (ReplayFast.packedGroup 6 0x209ca208f99083e0aec447895905c1223e447895090f31ba44978879105a45c474782871f3124be46788d91f22209ca208f9926ae107c14391d090f321e428b48c38d4e510243cc6e901ce167404486451e42170419593191e19039e47888f322be039a1a5c08b105220b47c88e8f11a651047cc834b0a31166604385991e4a16042cf948d11e223cc18f8b3511a23a3c04485170a321a347e683d98b820f647908681039a395c6d18f0c87b317041ec8e57125e368c74b81b51e190f6608381af07b1166637485991e350f6603383d91d2d16662bf945f12e64e94a46828701cd057e0278915256e057c2cc8abb24e208cc4618f95291a21e47d8c32f1df916663748f950e2216648b98829105a3e4474788d30a2e14643b4948322ca43ca2ccc6e91f2a1c442cc4f959186420477e82db233e3ec441683491d1e018c01f9100918735d46ae89730ac2467a1ecc2d322f6230a0afc27b256e013c48a83d91576485438887131ea2360c0af804722e2022c0448331071a3cdc03184fd103e201446887cf0a2e19147ac48798b3e23c446885170a321da459a808911e63a3c4778f91274a521c9ab8f9505be04dc083815d11fa4d321ecd2b7009e24541ec87110b320c94374827b01164c04414882d1f223a3c46985190ed221e48794599985a30c44be43d9864a1ba497390811a16343c045948d106204e4830821f07b244041a4836f06e20e5c2688599250209922ccc1ed03ca4cc47a643d9a0ea342c6878595010e145404180170016006c1ec857b1e9a1664998d02b1cd94b9e9d78d74a56f013c48a808701c149c63898f071ea248fe8b28d82a42f10942065215957647e69c9859e922b02dc48a51eba42a185a48ac04f122a14247638f1b0afe47ac8189193175e170434687110a8e1b5403c8616a3d706940d481bb03863a5c72b91b71e41457617d931a922b013c8a88915288e3d4248ad151122a013a8a9c5fb0c1924562a3832501164c044168b350b82234c4788519267225cc3468d2d0e22185c0bc8914856f3e4430682b70d9545460278547064a022c980882d0b82234c28c871b0d1a185c0bc816f26ce1b5289dd2ff2121446634686d492bb189c4ae4197886e4b22027c04f0162065c6f651018b26087c056459982ea0d342cc90f58bde0f8409643d980b2015c00c821f20ea165474286270bfe19a44ae87ed081a0ad43ab869f07b1247687a891d223143d630f85c90366192a879cd0b1a1e25f284ecf9125b217ec89d5081a74a25cc16d80e6832f013c0588196a0fb1e243c28442832f065c6e8497d843e1f9c88e844310061acc45b48d783ce04a20cbc197009e235c4be506589fa42da7e3c1751f8707941ed812a9f2f256c7e394249e1737542cf493b808e24ea4becdf11e1600fc4be8de69f2b23cc7cb8e8f1f3525f62bf821f12fa0b6c7cd93a5103a1c4c7c88df50a5e1a9c88e497d8b2615fc119897d1f2e167c99c87111bea257c3f390809e173c2c2bf8de69e173e546e382db0b26087c0568f0b1bea1c4c9d28de69e170d2410f8c5318ae0dbc4ac826b1e164ef27cac27b1f293e5e47888d10a32145c3b488f31d1e23bc7c8804725b214bc9ab8063026e19e416f915d28493e562c9821f015a379c4bec0471f2a37d499c88f111de23cc4688f911d1e145c28c852f0ed225f433c94ef12153e5610f8c5318ae1ba41b780e70b3e3c2e38887e7088622dc40148d7832e235c027493b9276018a6eac8ef11e2234428b85c111e624067478f91120125f696c9357026e24ca49dd2d90a5e4d5c09b92b6920b18b410a48e7886e2bba36cc6d926fd235e10f8e850bf6379c2bf92d911be23cc99c88cd1be9065e0cb8d369187085c97348bfa81e0f9c3ba8658914b1f3c402487585de151ca348614832f02dc027414fa7e204aa027c14f009e53a40cb8f1e8f5f06ac0aa83c711491dae2848f91241a22c2373c1ef07b652b401092f8894b23a423bc90d26d5065e6bd8ee70dce3d4c3b58e73285a3ad423b8f57032e3c0445f861f1a36345c28485190a2e1a3c7a48f9b0b0a207c40e88b10e1a3e4436d9487094604ec09e9378832f11dc7ab876b1ce650b475a94890a121ebc46788d511b23dfc7d38827032e21d2251c5c70b863e520cbc61f035a00c468e8d1901060cec0f783db10462eb42e085550c9e1ed425184a5086613dc2758197081a038c02c90b88f5f50b475a85090f5e21d6798861f0dba0d449ea8323000a04e487444778ed639cca168eb50c3e164c23b8f0110ea22fe46c88271f363d2243ac2db0a12145c2e08f49008e3e6c40f8825103a41847c888751e6204e426c832d116214bc1cd83930dae1a9c388923e90eb00c40f7887f064209ac004828d01c643d23b5c155229617240df921688ef164c0d6876b1e621364191843710ea235c461847690eb3cc421b81ad0a32145c3b485c3117e04e443a48bf8646136445d8477906a11da43ac4371a36345c7bf8f91213a4e6c85a86df0dc200044748f49121a4dac296476b8ed639cc30f81ad03de2eb42ab87af119e235446c8f7f1f4e209c41185c10c9e1ed425184330fce49c485a482387b607bc019812b025e0534010806705a652b23d7c5190a2e1a342e094f08ed7452c7e191508dcf3b9c85f8e7302aa1dac7ab88231e020b6c033881f103a21247c886e71d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x24048db9556aab30ca477e555786523a32a91d52302c95556a8d8940aa8f0f6c9ca802102f2049aa91d523019e3b42a9ac8371f02234447785170c8a4ca2a91c2ff063e548c067950386523b026d1c1651b46387c17f947b23261a34a2e9542a8f731dc63981a50352070c7018e332a86540ca3d4da382ca033c705416582ca021c11980d882e708e412189ba82cb368caa38ed11e62387c2c1831f006e0bd4a93827b19d633a46b38ce509fe2cd446880890a3206943469535055e45ec0a6816504e64e2c98f81731e6e0d24276871f075d551e6d1947586523bda6d1cda3063e0f6c17a80370556008404380d903ca51d29d9d1a90b064ecc04f4da39b46551aaa9c3291ab9551e28c95472a8555461948efeaa8f23441949546aa9f46a49d9930caa8f3c042c18ccea7031c4438f93811c6d368eaa18da32a8e160c0448b350652333a6d1d5430652368c7604cd39f4e523a667ccd3199e13fc6ae55479e0235ec14393e09b47368caa3554d8b123e447c08d7b0b3e546c6ba554b9a7655267cc8e2aa61b0104986806306920b4c1d7554786523c0c0db90d91d19518e7c09054a7a70d343ab4da399a6333c6ae8f010b064f4a186c2031b4506360208063104e2edca31818d061a23b29e9d3d309fd55162e09318aa870ca4709546380822edc031818928c5550632f953f8d4e151c367553d901a54ee346944c89071a9c24149418cbe4cac9188f89057a253c23b8940aa73549402a8898aa6f130c38550b9a1725322a9ac5190a2e1a342e0916ca233446428c552f8d1a54baa8fc3672a3d54ce2a3922caa631a3417f952f8e525132a96c1d9212954ae27d8804aa535374a19552787760efc15555258f0e1b4a452c4fb1149548e9ca801921355486206843f1c71547e1b5840caa3b507c2b0c561250d546628c85170d1a1704a8c551b9f121bc432f5519806e0cd41ed81f329d9350e0e181bb1a85545e34692e78a824b9a938c2ed0da946ae84f8e39235649c2a36c22928d954561e185dcaa2715042cc5511826e473aa87c08b105a3a3ca86c54126021704406868d0b31485e1dd9216aa1751741ed93950d1a008428c92f911b2053441391a8aa131f3c0fb550781162cd447888291f02160c5e39077047a4ca2a82c33503c245ec7db5503a8ba38e42f085f50d3654062208756a9ff3e4441454f18e521b32a77c7e729dd0136295852f009a473aa77cfb51005529e02c94a6a9d71ca436a54e989f60ebaa73cf730ace1acc7da86032235538632987d2a86f50dc92c54cb8ab2422aa62c1cd036a3acaa37c33528dd4d4e2109352a97b0cd41d754a980020442a50c6a50da147ee3bc91faa217442c8a549bb808226eaa4ec7851ee540ae0108011025d13fe40f88371c69127e1dd83bd093d053e27f817503ce17a40a7902aa90b189c97254839f420c5a5e3c08b178e46a2a2ec33528b951fe3c28802a867160ca4643618b120104414882d1f023a3c04f80a106c201829eac4cf10054f4e4689213a4264c629dec58906be3d6e7ad808aa7571ed440253938d061dc436a537f8d3e1dd4156537b8b82491a341c6d50da61a0c3525145840609921b0c135096e0d846fc4865886e06d44329144a6cb2cd44689370813b0d24101809ca6c71a7c998c69b0ead4c5e0bd85ef0c2d405e2f39016a5cf1c9c36a52b787b65282956c4eb0fd6200a286c2710a1916663938598a4e3076ca5452518afe24ea90ac5190a2e1a34a7f51d1a8b2429a8b8c2db2866467a8b5c21f2239457e0ed9242a2a306d40d48ed08c4307cc98b415f8c3e1882027c15f009e3c7a84dc179205907560ea949c83a713f40e98264a05717a432c4481897a12044934fef83ce19626d1c17503ce196413293f30255235e0ba85e911ad25f638d897c926b10d4436467da55a018221dc0372135013e21d815f009e35ec7a4867d1eae368c1928d1b1a2e022c49a882920563e447a994870bf63a126d1cd7b008e346c68b8ee723b20c9449ac58522ca022c9808829105a3e4474788d32756521c28c86790b5a1da434a937f126a1dac7f7467d9e92459478080470a121ba41929173260220a441685c11f223a3c4698f9900c214648b882d305ae0534346876902723d8c29885ad026e17f4485892b0d2a19f440380fd1b4510ee05b843aa1e7144c13a80269f2b180c981443b82be454421d8f489bab531c306443b8b26057c7ab804f1dce021c6ea85f31f2a3c048cf8831102210ea7cac3490a8e057c7ab8585009e3b9c028902d05f605e4739917303760c9436e88311052464c4088f910d1a45ac18b4dd58a8e057c7ab8585009e347468c8509045a08a41178eb510be06a40449031232620a42e0868d1f221b4435391530a55368ea758e7295771dc43524951a01a1f62497c6a706970d2c8b9491587a610c2480c1790cb9223e0bc93d28697532c418415f809e24540af834b256d166630b94850da90f66928897286970d2c2bf8f1a8697358c78d85990e2214241a58f251baa167443c890107b214648c988cf1f22510496c86eb0bf622c431f888e9203207c40e8b3511a23e44044851725b219142fd888f9d0a3c821ecc68d063e3e6416982870d9a3bcc353944111ba2cd4468808907b2145a43cc08b260220a441685c112010d2e2cc8047010e1ba41a588790a324c8c46788d91f22) (ReplayFast.packedGroup 6 0x142446c88d1104e13fc8d492fb04fa03e4409449f8656398210ac509042a3eca182c157087108566d181ed063e13e424f83051a3a35ec73981af1d6a0ca478082150d1a146446788d91f02209caa743059b4607b418f84f9093e160c9098c311a8a06bc1948d4d1aba0bd410a83af0d1a1a6c34f83490a32233c7c080a304063edc0ea80f32a010406083810123524c7440f83050011484e27c81ed2426451602088cf11b23e0441393b29b471c4438f8da323260224414882d166a3e0474788f12612346c68b8d7b1eae16249bb4da38e3e368c68d8d171af639cc7ab858906520d7c27f931d11a23fbe08385169b471c7c3888583261223c447788f311a23e0474785190a2e1a3466781af020e46a46c18d4d06520d7c6ae80a305ea080ca824ccf9a8a323c6499376894312841958e1e894303a46fd86811c6631dc639831f09f2333c3469193035e380caa1869b0d3e368c3ab84410f9212826d1c0f3287d333e69d8e2f0d0238cc66793810a12368c70181af1f6755148184da398ee31cc18f9543042b18b40f6821509f20bd4a379505075e08646d1840c999f23c44798b3511a23a3c0448517020e4d5c7154c6b8b16521223bd2fb083e161c995937324623e243c18137057612dc23b83f48313107c0209055013e0ae40c44c698a0a20122a6c54b0a9a440a49dc26b289d21e62bf887891fb1b6c251485790b60572421c9730afe510449d86eb0ed505966348c6b0ead03a60b280e9271e4c02243c08b105a234c28c88291f223e049809555286511e60678ee086c7022c41688d30a321a3417f9528861b3e047c89554829f1b749de40e981d205941b18487061a121c17a8d7b011620a44168b3526023e047c888d311e21464346945d1ace11e46bf941f029e355a23cc5190ed217042c180f70c7211e46ab8049239e4cac6ba4479806e05d48588fef242a35343da83c308f1121e17a837d178e022c0a6882d11a648541ed8037178e053498085c10a12022c414804104f620b474792fb11a6146420f87690872201c0718129026616c4418881101ee021c24385d30c7223f442b884302ba061c11981fc91fb022c4168e8f25f6234c28c8bc7083e4c043b4843911160b8415c8f84890f107c21c88ff1256222c34a82e10cf60ae418b436382ca34eca87816502cf121c04540e982ca059c074950f061b1cac0458829061315042c585ab0aae4b946ba4189826a12dc7d940e982ce059404380d901d2022c4148b3511e2053e28290b72a9a360a074c23301ee14245e3808b008220a441693011f023dfc74788d325f6146420f814f24fa062418682b906123c0468d8f5304fe170c403813302ba21447f080e9096212dc85a430990523e44119935f0f02197c6864189905a234c28c8769083e1704414814d046603dc284863903ce04ac0c48f0104fe201c2d881330ba623f40ae418990523e041b1414f811620b44698519178e3a3c97d841f260220a47c0814d008208cc07b8509034a06240a7830d05720c2427c8ccf1e02346c68b8f5304fe06dc2e1835b100e04cc92f4ccf8b064a6a184c82d11a614643468e8f25f60b4c4148f910d9a1a9c32f8f4d039a0c24674935f1e610c3682a8f890b063d220a7c5c1029a0694095830d029d0d8e2c192eb013e4fcc8a2430d810e0d1424c8fee829f20b42e08e8f10523e0418684f9029d0c36186930c83132f1c045882d1d1e4bec20f88d30a3220a47c0930100821424388871f28663d5c7808d1b1a2e162416a827f20aa027c4038363026a16c40c4925e82cf059469d8167199e023c41688d30a2e170428c868d1d1e544a667c167011e121e41688d31d1e20a47c88d3b1c5e145c28c848724a238aa243c58110f238aa0b3c1670e56069406a8e0b038654847194167834a021c0458167068a333c70581a90386380c71984871c71333e98085c1263238cc0db8cce890f121c97541679c26059c70f81c1036a382c667d0d91c05059e717808b166a23c49c08087199e0b4c06c84f902ce0eba667c08b105a3a3caa54167811620c440893010b820d24886854d10b2191498c8e3282cb0cac667816702ca387c395947b01a6359aa3dcce519d251ec8c9808927c22cd414384ff0b0e3cbaa3dc1a5038654847994ccf999e034c0b24ccf999e0bd4aa9816502ce333c16982f52a861cac9f095232a65333e0b3831f28f6333c01b83db2a4e4e54a2e80210d0e1a3434f9193034a06a40e1950b025e35346bf8c310bc2540471c4ccfaaa605940b3872b28f6548ca99919301124f8459a8287199e161c77e55338386557aa91c1f32a4315042f48f3526e951ee69d947b23260224346882d28ba3a3c70982872a91059e0b38ed101aa05926d1c2cd0d99059e0b280d302ca059c6d181a503ca355c9f0919305a61a34143945d1d8146de0db8e829b47059c6d182f501aa540a6d1c31f01aa355ca85950282cf0354705416582ca368ca9181671e62547479991b703b654828dbd1b72a433a848d98f2e82cf14240b381a520624e3e2e0953282cf0bfc015831f2aae346468e83291e020f6ca2e9395271e1a34010919322c2049c0d481c302ce3ad4a908f52aaaf0bfcaab955d232602243468b3528ba23c4a0f955f86523c0aaaec1a903863ae41948f032ab705e495b555785fe555c8d981a923261a34a2e9558aaaf)) (q (ReplayFast.packedGroup 6 0xf8c21386cd0e860fec35a4d4b926a4ecc05c8d4b1c9634da7aad0711009392e2c280b91a8a355c6bf928d1fe135568f291b522a1352e05c85750bca30c461683ff8a764c3c8f2869d0d3218343e283fe9a27392c056493b84064a9249aced9017235bc732925d1bbd23f60598f3f286a50fc49d88fd1bd9241e2da88099012241c2fe48e39e6237ac6dd80f70b0a142c7db86dd1a26207446788e30c3e10dc476889b25d5238e6238c431083145c2e185190d1e1a4413586dd008e1614285806100c605640a982d51082225447192eb0c3a24d2420c5170b861b7402385850a16237c405920d101243a41ae88409a271b747db8f311bd616142858fab11624eec97586191b5a10cc1149491248521b609d84a28f3f344c02385850a161ba4aa886dd04d64c040458831105220b44088f911162201c74788d31eaa4bac9b994870b5e04ec030851906ba0d643cf86a902b21a4443648fd808e16142858ee71a2e346c7a992870386464c8188829105a1a3c7c88e8f11a6521c030876b02a623f249dc0b91aaa34d46bc81c31276161428586dd0652023c4188829102222c497586190c3e10cc9c08d4a927702e469a8d551af2070c7989325106220a440883330b0a142c36e893b25d622c46a584330c3251b2a1fd4352766011c6f6818f8b0a142c80d808b0dba09ac41888291022201c45892eb031e10cc71c8eb4861318e407b8308a55f3e4474792ae86133cc4023850b1dce37b41849325105220b481891931f223a3c34892afa55e521aa1ad3b3277b011c7738ded23b239ca9d9c0b91af54e3e1149498a70303b4a695379808e1ca430686170bf60534299805f26ef1a9c16986d2a6e3001418e536188420b829a2c50f005e419a98cca0b05122862986c1bd078e0432975c26b28a94a6e1e3829086d3020c1b482c68fbf1f7c0c85251992a32442065215805a549a7dbc3271e613ece2a386d29d3f06bc74f4e419f6607247db4e3b9c7606d40e68e40a42706a40dd8e42a40b0ca466845618ac2516a8c7c0e528c145463e49344a28b1e1c39f874b294144ae0dd81c31ce14466a9288989f970f6c182c037060906560c88195000a153c18d4f739ee606d40e68eb89ee73a840db8f329b47454475081c11d05333e02091a69927061c9cd81fd01c600048714c8f865651d25e9d3611c9a07047304bc78ae231ac41488cf26e1086610c843f03a915f66a281bb1aad13fe1958ed088f3081c7e5937886c70d8c0e081cd1dd10d8e76881c31e650c2679881c11dcd0c1628c85170d1a1704a7642cb9aae070c6bf4215878e2c6a0b3c57f0b39040616382cb0819039e2bf859d0afe23c447788f3166a2344747912901ce146428b876b0ed2170c36c40e98202034c074810102ce0bfc10a830506120d8c77381bb2a5e464a184c0e90202059c10a83050a120c2477381bb0d0240c47a985c108f212861958f3088f33fc441486271e9246cc9728eb503c23cd2184c0e90202059c10a83050a121a0423c83091dd206ec7f89031232620a459a8f811f2223c498495551e9911e617f8477105a2cd446988f10a324c2434694dc88ef3fc49938ed0861303a40808167042a0c1417f830908ee54ec8c9447785fe059c1828309034a06ec0d78e830c5a11dc46788d31f023e4447993092a0652c42ec85e708f2546c32f92311f123bb43538203069241d40cf8fd31ee511de2a391188613160c388871f261223c44778b3511a23e047f880890a323bb40d7868d1d06540ca82835f24090c1617f8e4d1ce6547473a830911e20c148c74309a6121c442a386d30daa39b4353868d2256197a182c2ff11e223bc59a88d11f02022428c81c103521a347308e430652394ca828203246239b210ac0cf0201059e6fd816701a638ba0b3c0cf1c1606ec17f8ff1166a464c478868d0a8e4e0436a410181d214240808167042a35146ab81bb1fe2464c8188829166a3e047c888f1060a35ec3958308860b4c24aaa8d74842b03a408081670a120df4020821509422f1c0459301105220b47c08f911d1e234c0318519083e1da41828c8f08ee39b2250c72b008214241be84a123b21a0465c8cbd1dd215049ba8ccf0afa06946d194348943393427f81c3094239d227fcc93191e464c9f08089050e2cd427f85871cd912862b880410352390c31684a100c2090c1208541206a2fd41d18e7706be2f4a250c57126ca207a10ac08701b1059e6fd8d3b1c1647640238e2a82030354074810102ce14241be808b260220a44168e8f11a614643b482151af639cc5e3804125f6107c182421584660df42438d7501164c0441688d30a321da474788290a122f1c02092fb083e0854182cecd0cf908566478c9326bd059e0b3810181d2128410a849f020239cc3408f5282030104284837d0b0604048c9903101124f8493e8305166a0a1c64984fe8203040427c8fb30d023ede0e38f329f6739840e68e74893f35143408d7e820306942c185090082451428c85170202160c6478c931cea54d4322937724ca4ca210ac50906fa085424f8d7b1ce63cc40e38ccfa3260c14818449f8a120df42c1849f232640c40448829105a3e047478ccf060a0cac6b34305811220b474788290ed201049f091a90cfa0a1c182449f893e359c0e38d44893f160c2848041093e071c6728ce91b46040428b4da38082) (q (ReplayFast.packedGroup 6 0x20221b4c50b1bda345c68d88a5250d0c26a8c88d9104e011c030814d0cb905ee059817a85e323f477f417b821a0df40bd836908ea0bc42b08d4b08760cac77a42f18dba16141788dd7186e30ec9de926685e303dc36e858505e2499c21c88f111de23cc1938fa111a23e449dd8e8f28ae51043c0884085e303dc2c2850b1b8a313c625830905e236ba184c3270dba0c2223ac6dd008e16142858f3108ea1284772909724fa20a44168f9111623a3c46993730f0248343cf8efe88eb238c6e1436982f60da41e4856108760cac7994439808e142c93388f111de23cc4688f911d1e145c28c944126ae018c2e3878102b21dac21c876e87cb0abc13a921287931b742c28df124ce23c447788f311a23a3c6288c550ed50da613d817b0dba011c08680f70b0a142c79883691dca49f48188089232620a441687691f223a3c4699373290e1e04354876b07c90da6798810d006e05ec36e85850a1637ac1788dad0c3e4eec2a8881d119e218c64942f18b2608a4138c633202652620bdc10d0c7209c40bd82f106d2323c21d4369821a05ec13882f11bb21b7407b85850a16371c6288c55064e457c6d88309886e4bac44a881111a622cc28b92a50a310bc631c86dd01ee1614285827b05e240bc59a88d1116a022428b851903521da42d785d311f623fc49586950e6a1892178c047006e020c6298c5705ea17a42c9862729120d34184855505e21a3428c9323119e05347c89143290d0bc62c9803705e20abc87b917b04e60da48fa430985ea315c62986e90caa1f2c1e482af0d364f020bdc639008e043407b850b1e6205ec18481c1206202248c98829105a1da49574309821a0c246e1417b84f63cc431c810d01ee1614285817b105637b48188089232620a43b48f9126e6521c35483e5a3a64d320bdcf310a16427c71c81db098e249c0bd81c125d240c20bdcc45189200dc04180ed213e029c2f491ab209215540bd90b884e3043413883450c720c7c21d858507ca36c46ec81ab086e17a423a8f7f1f563e44a2a9487000a17ec49d819088eb011c40e88bb119e23bc9ab85190b3a091c346951508e910ee0458b35205d0f9601b808301da427c71c81db098e0ef442687490e8217a421d91ab025e53242aa805907c909c6798831f021a03dca30882b0dba16142858ded1a2e346c75a9097289e40c48c9882904e21da4a36c15f116151868af810ca86b259c3c553bd91e223bc47988d11d1e1daa952c6910d1e057a950d2011add496e9008e64a4ab1704951521384e61ad4a78518f8b82458e29d936897a723f477c410d8166043245fc429117d243e8bd81a0918708a4334410d821a02e46bd810d27792296414882d1f2222c474788d3241921e62fd8614893f17fc2fc4477a2c60182086c10d017234dc086849f10f204346df43b38c6608a492a410d893e02e41d984771a8a1614487856105ea02e428581bb1fe22ebc8c99031105220b441787110d1a17047bf8f91109621dc6bf88a50b26189c3668d670d4e14bc29580010bf61844332814d040608a408682491a9a11448c74477808e11dc2b091d9205e2cd446880890a2e170473a921329622f4a23bce4d05ea1614340925b0b3e1c4477488a517a611dc8c988290d1a3e4446186cca4b723c44798b3511a23a3c0448517020e4d5a895c0f3236943a617a8d50893f127c1d98b6d1bbd354629d94ea974323cc4b9449f8766127c5d08d509b2719bc9c64d5181722db46b74ba1a4ba2e844758e64974349742c2928f1ce9127e1d980b9093e35445b6c2f5156f1ca42be449f8766393417a8ed911d63ba40e4925b093d23ae350930e8afb1a8429d86d4893f4b6c4148f911db2510435086a7287d0ece1d98dc701723b044758d5c87670ecc28a88fd0afa127c1d980b91a6e21e6023858518ae314c6cf815525de469c9918df1103a3a3c3468f9111e65104a4389730d4e17ec38885930c4e1994366822f045a0bb23a1c04711e223bc47988d11f223a3c28c94412542018a2becdbf093f0ecc43c83291a9602e42c286e9291a2164388849f1a8a15f445287431ace0f1c1a28aed174207dc11492a516da182411e8ab69a971584285804724ba40bc59a88d1011644a428b8519103a1a441408f91100e521c49ac13b239d21e61d98879121f02e46ab4879865221e21d9c93507663c0405c8d5d008e243c6c98db502aa44ac030490f9d8223ae92e8e52876724d46a590e9286a0ecc1948dbe876750d41d98dbe8c7b0f1c5f443b3808e1614285808b20b25234414882d166a430416982dd0e223e44747884b11e25104a4380610b3a1a9c3c086a90dd604dc47685b30bfa243c486890910b625bc491815d0f2219cc31e861d0c760ecc47483cb11d61a34a1fc53b0d9d50d6a1a8329287d50d6a1a943f808e44ac8d38d9ea257161474788f324ce37c429d85750bca4c3c291869d0d32003c62b8c53225550d62c2928f0116497429d8acb0bca39d29bcc6f10c4543a68748ee6a64b03948a350e9a1d237b2946c96925a144ae31486550f8a46d43ab50e99ce624d46a590e9203644ac94650e98aea17948748f31264a322c644853b261e1a64291800f1aa94c9680d81bb251b011c047882d1d1e469a874c5e50b0a0ccc84b8829105a3e44747853b26f13ede3f187568e870fac3bc87429c97003c8da474387d6) (ReplayFast.packedGroup 6 0x143c040874f0e8e0ef41dd866b173a01b4a70807491c7308416d8cc68b6b17b488f41f199b616d465d81f118e52296040850f006a419a3b5c5ed26d107c60f888a5035223ec3b588e301111dae18f876a91f707c445281a9011a081c4148f812462342a471c8a5040e07c40d488291f0248c49f48c20914b2294685804b03e2160c47d88e3105123ee654808d034a1e7a452c1f1063e2104616876b8ed64812420c0870b2e017406c41f183e22294420858311c73e0404f82031013202465448a5914a314c0f8881d11de238c47d879f195123eea0f8ca7184e075c02091a71919238e0628c52916709ac94d48a598a607c4431c309195107c60f88c531a4a031493c8c2c9083012c68541f18802101420183f718a607c49289203018a30b20f8c03103e120ae135911290130ef41e085508f3f18cca3e478d8b2243720f8c1f117611dbe418881122fd1dae17992148cbb2cd44688827225116d62da8cba8c4b20a44168f911d1e14ec2e2c52f26ee018a2daccdb0c4a19742da80b9185916d62da85c50a1e020c01c9067007e1dac1dd83c10bda04b40a680610b2e008462c857f103a3a3c7c888f324ce1dbc626476b80720eec1e085ed025a04bc310c14d034a456a2e2c50f010600e4833803f077a31049c78c9f035202244168e8f00c2053431045b59a1616d42cb8021008e1dac61a8c59234e0db440e8e8f1f2223cca2089730d4e17123b5c57f0b2e00841de925d251e325c646836d0aea179431391e50cae3b3ca8445b58172165c6088c130b6a30840dd857f0f1a19bc61388cd0aea179431388f5045254248f2465d8c4a336c05c865d0f3e1dac4048c2c8ed70ef41e08c4119061a04683862723de1daa404c0b9080a0fdc0c2857f008e202461a91a7103e20744688f910a2e48e42964809880610041fb840524ba49423cfcc1d187a320492e8cec8cbb189466d83bd0cba38e43cf8c3d193a189c0d4808910523e4467680b9183a165c010857f008e14b49448cfa8f3f0ef432e8e390ed6314a3b7c0470afe189c945476b817218e46858c2d195206a448d902e8cbb314c69285611a1518960598cda8c430eec1e0923c8b6b02e4619802118410c260ef83088b6701449a245518c66068a27fcb3708ba2c7a23ac1e1061101d69a2936900a20372036c06d00ea419a220c0e523910d7631981dd28f90c26316947c860b07d42bc93e285e303b422094d28597254c47d85d4831f1de43ab415f81c6448a086c0b3017200846ab82cb0042043407b830902be063c27f835d2a050b2e0af8021021a0c1417882cb1b7e3b6418f80470b0a142c65e8cb91dd2540c17a85510dba039ca2e88cf0d1a22c431f9192861300846df430582be008408680f705e236fc0c7831f2a0607cc1ed83691db23e3c18242f182be0084178810c831f011c2c2850b031d0bc616584ff1b7d0b2e02380f70b0a142c6df818fa0b2022ca468829105a3e447479441290e01843758137083e22c40ae85b302f75394428415f9dce0086059802102f604340c7858501723eb40af8d7f059624849334021804205ec9d980b902be15846bf415f817234da026c8d11f9500860c7817b021a02e469b8d6f004235741948c2f185618e407b85850a165234980808b105220b48608f9111a6457c28c8d4d0d221a3c0af88ed0dd60132010c0b905e20cac0108d6685e30bd405c8d6f0b0a022c2f48829105a3e44469862122be14646b38d4d0d1a53c4353914d289d063e9d9817b81660bc40c7817b021a0c2423a835d0b0a4a3c21c86990b6a23c459a955f011516d69478d251a52167c38884fb069a3d5223ac5ed0a760d8c5658088831f0434178817b0612063c1ae858508ea23bc7c8948711e63a3c478804701ee142c8be8dc71be209ac30f80611016054c48345af8d4210e223ad2671be1063e07b84390d42371c6ec826b008e16142858df10cde499c0c788f111de01840048f912776054c4839486887300e42f6853b0a4d0c26184817a831f1b7440f881d1d1e3e847c888f32882168c3788dc7064e44320bdc10d02f60bc46ef8585251e03dc1be8cf31e82063c2f486211e5110d685286d2879317ec2df42f18dba05ec023810d0b0a142c17883c917a637b480d8f011f5a3d4c94381c3106220a48a388111162038c97586190c3e10cca698eb487930d7479f402183e60f6c19a80370bd20bd4097802127290da61ed8037008e3e6403082d3029a3dd49ca435d85ea1a84a2e42f1821a3cc41788ded06fa03dc195909710622044a32818f8656425c4168e8f10523e444188811008e1614285818f290e14bc7cc806104d6188c97587830d560b740a9880706ba10dc2da925e86133eb408642f19e620df413d8ded031f1b7402385850656425c4188829105a20447c88e8f28964dcc03087810d56054c6fc835d086a0c620bdc0b302f604340c786dd05e20c241e485611a963c0a184c6dd0b0a142c18488cf1162186483f43098a2e170431042f185e20cd41b483091be10da6023902f11a21542178c27b0b0a0df421c418f82f61b7428a810d0b0a11d40c7836905e1063e086817b08ea011c0868ded031e3c0223ac30908e915461ed85190a2e3f2c34685c1034a459c2ee4475866a1b7402380f70b0a142c7a982f5272a5174133868d0a32233c7c888b1100e521c30d861f0276)))) (q (q (ReplayFast.packedGroup 6 0xe1c4b94007836e1624103800710524a1a44ec59111393186730836321b23dca62fc3251e19317686c8e9a989f14fc8504acb91e22b2c4774c4d85b6018a21dc5610875312e25b8f6e988b02cc0274c4185b64bea61dc59f24ca46a261bc53b0da530d637291e298673a3c469912725f530be03186a705a650fa615c57f2509309e28585170a323e6c90685c30b8e1b644764c218386452260ec5fb2605306e2c690ae9833455c9434ba980722ea260bc5372069304e2c49224982344cc8d44c0fa0524caa5e9c5570aa60294979932a979f1c841bb4bcba9be0aba5e1c4cb06f52ec6896851a975314d42f6881a972747f441b4b7b8c5a076c32b42f18c6e0bc25b5c67b22710e5e1aa8396966f013c06d4b33817a043258fc71317852b363898f8111de2052565c70d1f0211e255cc5090c3e2ae255ac83711ba23c455a4ab9916220a496a436190523e048728360956b546c9844ab39efa06421eac62722361f9c2ff83d50ff52ac638985810b412a761039230953308ec96049938f0219e486d49919bae36540d98da69277143c2ba9108924300b48e2807e828b16f40a280f4913700cc70e486790ce226c881491b9e12510248cc20312c1245e29d861691c7079c0ba88e283271c340c949078e26523247fc58320a923a60158fa491c717a409548a5817203a2431d33924e643920a7c325029d20ae2e68f628eab1704320c17f21bd063641b898281f701b40c68c2d01f6030c62940fb831a30b403680cf01f633d40438597031a30b40f88c7319b60d3c3208755011519061f98cda83e302e4027418d831a314c07d8cf503e201b41dfc0bd01d107c62cb8cdb009e20ac63988290b0625ea0c6c06d031a032466d418d81f633d42cb83bf07760df40278c730b0601041a780a1106e20e44688e8f0a324bec34682d305b636e466840fb8806101407d809b0b06063466d834f03e230b402080a1106e2cd4320882b99b6314c1f9808a8eab20a47c092f68c83016c45241f181f6063466d834f013601b40618c5322ee4bda0c6c0fb1a16012c2858583013607c4287806d0806101406780c9185a016c629864120ce0c7c04292051952549c169818d27c103ee3aa8c7303e2143c1df83c10106009c01f85b300da30b466d80fb19a20b6c031881f166a467c404c0b118a503ee0f8850f077e0f0404180271a1616cc616803f01f60c7c320942f18a503ee1df83bb01f51d5603680bd18e519062bf808b0b6b20a44168f911d1e14b4030853b0bf6053430a41f183e231cc01785b5185a0104201840508020fdc01c9251007633442c1832904d6022c4148f81013e080c685850b100e039440445b5806a314a0f8c02f03e230b228fd0a307290d7616d835116f507c603681f1017a336a0f8c03518a600ec66881f1029a45c20f8c03b19a200d4629919f166a23c41fb802f08060df418181f10e2214ec36a851f0c2d07c64b98d0a80db165c0f8837d00da0d740278cf501c216ce04185b287e70c9462943b192ce1e3a1aec59703e20df403680dc862342b4151413b8cde4bbc2e4854b123101d62bf92ee80db07c41be807500da02bc20083f719a204ec2838d0b18e6260c7c088ef267242dc696413b80520efc1dd833b208901b60368cf503e20c84135837d0b2e0ec4284804f181e342c639804b13060d3c41b88391f42234400488df221a145c28c85b126561b8436f876911d204ec1f940ff869e49ea03ac06d03e20df42cb80df03e20df42cb804f19e901b61df83bb006a01d4036833b01f71a84159406d83e20df403a8035114a100c200840500da03ec028837306ba08c418880ff195e31fc6328c9b069e069c103809115990c461dd83c103de01a409340ff80ea229407d805106ba32ec201840107ee10149288d0b18e620ac65440fb997607c41be806d19a20fdc2018303185a07c420283f700ea03ec0c288a505b6324401f83bb02aa017c4c88ab30122207c54c80ff243103ee0f785b480db23fc2cb81f106fa01d4452803f006a100c1fb866b0242218c0ee81ef00da0c0c06f80a901f610141fb818503e209ac1888c191962326463e82db0a1603946e043118cde0c443208c1319060b6c2bf93a724cd19060aa8c2c86230fdc201837d06060ef455c8ab113262ad418882db11c60e1c60b857f24de168207dc40507ee061465b8c8d184e055491b406d80ea19ac0f781dd034a00d409081f106fa229401f850f0102100c200840500a201b4034823106e64da42e0826b0c8203ec6538c8d1a0e444c637464184d632c46308c9918fa142c4c1816581ca190207dc66f01f631ec62e8207069e2daa07dc26b0776059462f8c9f069e142c4c18ab5172620dc07d800882cb1d4c3a787470eaa187c072864b12263e047bf8807207a142c0b248ff83e20c7c190886380ea19ac0f781dd034a00d409088a5195e333464d8c7f0cde187c431918f0c95218e01f8913122e3e047bf8e8f207a319402891a7183501d6673807503e232ec1be840107ee141c452859701be029c43148fd91fa08f411a8b3291fb2b0c11c8a9c90c713643a78747077a0eec19188fd01222e745d487d3086e218a47ec3bd0782066c87d8ca880eb07c465d84d906fa10041fb8507114a165c20183bd077601441b98c7306460d3c03a8bcf1796116c47dc091160901d620083f70a0e) (q (ReplayFast.packedGroup 6 0x3e049ae4f33a5ca20726e0c1b71b813cbe0408d1a9e531b942b6424b90f6092a786c85f25e93c262b98c649def0cfc3354df98aae37e277ac04f01b93b4692a85169d9f161c9958c730bf6159c88d4ea18b164dba5e3c627178d398637593728263012c2c38130916f1c6c85b8615296622da674c29d19d10afe15f80268fbb1bcc25c878f201a1f72723c5ed2459204e1db83b91025387e3f584cb0cd138762ac92989c031d8490e920b12cd262636e911084f31a1c13c47d9807210dc741474d8e821d3435247178de61f6438b894d131137e67dd884d01da18dc6134dd9880e0fe41814dc58b062b2ca0f4dc18afe0c3496a4db9a46249cc0b34da78406359e3198d4ba93254b48094d2d91a248aa692c3132131346e01a8d19986a15dc2c88cec9857011c615493b9b0e24ea68bd2e51a0f159c8634baf8b1616aa186d44523262ebc186882899f7012c8624ced8a1e48cc8f14c358ab230d2151c371054518d631b86351d6d16e62dd85b9034133ae3cc87bd260a410a674c42727e1339e3f38f588f831f0439687c289c313941f684e097c311bc2308be096c32c541c38b6099cb1d84668cff524392f8e229846b08ca2f8a666c50b008e3702663c713274932ee0e181bb1cbd317e1958c5e9533106c54c402184660082175c2eb294d32de01b90f49967075c8754cb18a1645f2622c321277d02d605a8c44995f03b4844450d8dbe14324aec22112b9329e2c8913a993f014ca664c9d88424fe264dc06d1965326607d8d18992f161c7234c938b2e494a630c59121a5309e04291e687bb2ee41ee45998ac240ba01ccc610b323c3401c80c11e61166601c8f3118c202fc01c8f3118c2163c613936f0b31309e01c8f31016a31822cccf331da2318401c8f311bb202ec6b39287105220b48608f911d1e234c2cc8f3700723cc4630858f19d233948668f291e5e1614613459998c200e479885990176359a2ccc0391e6231842c785410e3a3cbc9ba850b1e6640d42b78573017e3ca46ec8ed106c64a1c8c99031105a1a342e08e8f0b31320629a88da98c33cbc01c8f31190215c42b98dd90ade3ca42ab85531c3e3ccc34092e518c232464148088991f162c9a74c8d8b8e3d8a640c0391e6231962c590ae95a70b6c8cf8f79105a000c9ec4acd805e1a8417d8527055a503c83945b59b0e11e63f0870683fb0c84a5f4039807237640fe8479015e387a23cc4791e523cbc01c8dd903fa15dc8928bc9220e170479980c31da219bc2da85db0bd6143c6758ce723863cdc48980c51e19244e2bf8acd1fad16d67998e611da206fc750861f0c9602bc4898e1f1f022a720fecf2f1ace11e479480391bb215dc01a80810a1e33ac673853b23c6428477b81fd1e1a0b6c9d287131e6e1f8470085910f4907f601c8dd925523cbc6b3804708f23ca401c8dd90aee15fc0fe926711e63a3c8d38c6483fb11e479480391bb2480479940399e5e11e479480390b6a3b440fe8d6724ba15847308fad1e6507f6768857f03fa39847f88829105e3e047d38c811d42323470f804b013e080c319896115a532367f8882f1f4e11e47948bc91e6615fc6408ea11b2602e4786871321e23cda640c57f08f23ca45e48f331b2619bc8d9948f1c3e1ed405c8f0d0e26397479b41fd88f23ca4768853d179200bc04385ed02f2372464081fd025204ac00b877900fe47b48ca4c8188f23ca42f68dc902f22f24799853d005e15fc076812d0ef232047e88613084e02242fd8fcf10522cd401f8f9111e214cc40a86a723b9320623c8f290bda31fe3508dc895a7486c79b45b580723cbc2da8d67016e387c06791491e1916d62bf84791e52011c2da808880732b4c76884791e5200e47508f73035e15d4632d1cd1cc100e60d286a31c8200e40ba85ed21612b4e0d284791e5208cc6d186a306c511e62cb84791ace31945698dd901d231fc7688f2f24ba15848178e611e662cd4044915f1b4531fe2cb84791ace319456983bf1bb131f6020835f264131ee31392c498df3e047c8894095a7165c23c8d6718ca4aa42cb84791ace2b4c7508c6f24ee311470f4c6f95a63a842cb84791ace31943378f33217e398490180b31c3d2b4e23c8d6718de3b44569866f1e6642fc9518e610b82055428b8f2f11b2209c9ab4ad398f611e46b38c6f1da2165c63280b31c3e2b4c9944c7b98de3b440d281df03ae3ccc09d8e6095a723cc74784791ace010493a91a704062b4c7304c6f88f2359c2cb80c918c911e623c8c7b1da111e6797859703e2387c2c1847918fa3a8454e8f8111de167c0628c6e88f311e4730859703e2387c79785831bb24d240748c6f175d31f62cb81f11c3e160c23c8e6125de3ccc79792a30b82031428b8c6f260d11e62cb81f11c3e3cbc025858318fe3ccca8e941f1bb223c4477870d1f0211e463e4c7fa17e51246ec91b31d4131f6750922f013d31ee2cb81f1018637640748f2f18de317c1ec4c6f9e1a165c0f88e1f0e221c4c79b8f0d0b0631bc5da859c98df31bc2c18c7380961f9c2c881318e161c1c1a486a7026131be025850b0dd2160c36b8979106e20e446888b511be145c31d932b0bf6498a632cf0d1e62013c70f858318de167c99c87111e6e3cbc632944125b21a9c2fd87e7223616448704c6f8082160c8dd88ee98cb010447088df104e20fc47980632642) (ReplayFast.packedGroup 6 0x24f40d2940f0f46249c1da84c1112e506408f8865208600542148637034a196404c80df24524d6c02789c513163b5c0d58ea4938b3c9c74d81ad1d9524f63d190430e4e1fea3d1c3b509820694821940f0f463cd485347a3834a10a49f883b50982225c08f90430f460a744c847a3a0860ed42608897034a1dd43e987a32126047c49e89918c6e02624c5c1c5037239ea49ec01510ca1fe421483b524521b5403d85410d9a037c41986b4912f21941da84c12086249c21484d5030a00b40d288bf1fb201a444b4899869e227a44bc1a5117e135496686370526264404c8297004e15742b1866890cb13c41da47499e62072c0dc8e3e8e7f2e343248b908c6f154c2ab8668876b10a400a83b488bf005421484bf076b141c80d9216802b005431b82930aaa156c21483b51ede117c39f84d5023e3e3c15f94f08e7f117c00a863705260ed42aa855b04e614143a2445f88be18244938a210c6e0a4c39f8259112d1d1621482c3004e135401681848e7f00542aa855b085218dc14983b51ede0eec05c826307560eb40c2908f05863ed416486cc8e5f0cac43243b5802a155c22f86090aa6249c510863705260ed412c8664876b117c00a86090aae154c0538664852710a408a874484b309644ee405b88c22bda00ac29308be18242148fd10e7e0eec7da84ef28d61d24510889900b60df4a0782ed29e200547c789cf13b61cbc4d78287068a26ca149c27b1442016c1be940f076a0a4c17a872e8527262c3a48175124e045451089dd010624f421483bb05863dbc14982731f6a1ca4a33498b927a1d2422f8609076a09ec510805b06fa503c17a872f074627141618273112d24f651089270e9205e40ba845f0c12045444c8d850a82036402c8897a086110a397c9af138e1cbc3af903d26a60aec4e9472f936e26bc7d289c6876b1d24510805b124e503c2148b45165629648218b65076a1cbc3b4876516ae2d8c91482a115fa2b9444b92170ff21e1c25a8b5f16ba261c37782bb121324f43564897965612fc1838b10876b288402d845f0c122d2c52c904316ca249c595940f168a0ed42608ad526d624344c584b4876b016c4938a2108be2cac52c904316ca1e6c3048b4b076a503c5a285ad0f06276c4ec8175022a10a490b8787096a2d744c28987112e242433c936b16ae2b547b78d85814e277252cc05b124e288422f8b2b13b62764a078b450c122d2c5a88175022a03dc13982c300b2277456a813d26d624344c584b516ca1fd45b187650c86473a4e2c9c513b226b47d289b49443117c03d8a0d885240ba44cc89b0752135408f80988c6f0214493842907761d2408a811b283238e40d08259098227742b1863711323ed417680591f1e3dbca7848998e521cfc3c28a0c8e93117c21485051b09016e394805a844709cc157405b8756088c3bc805b0e921e1444c8a0d8fa61fea44cc4290756088c3bc83e700b6249c71c8a0d0a0a368c62b45bf8aaa158c32b405b877610a41d5822328d61a6c3bc805b0c520f9c08a845f034a503c30486590b7e4f02276cda31fe9016e21483ab04461de41f3811528d60aa41d48899034a117c493807b1442101c27680990166155402d91da9443117c1d58429044651ac3bc83e700f6098c3048927075204540d28a210552226490b8a59013202cc2a9855713ba1992111c6cd28ce0ea444c81a508be249c214903d04c601ec0c28541023e38ec11180990166154c2aa85591f1e410c02d870b0586393e34486b4844704540d2842907762e9406c94190342088c2b18f8e9c7710a41d481a5281e0eec32c877527e2393c1398fb493233fb44c88e3b03923a7a4c8cfed132136162a38184913315a42ad808501020694a0786570a0a2e9222fd40f1132156c2b492bf04c6117c32b8d8488bf0e8c1d483ab11324afc1be8927281e10a44e289ad136a117c9f8827b1f4a276222fc45f0071422615c93529f4b0ae47d24d53821a354a83fc7870da1412635a86d091331ca444c503195ea2c8c2308b46941b0ea494a489991321de439f83bb0daa13bc176489988520f9c0ba84291fa20bd450683a3281e369470e8f352a4a10a41f38fd107761b54369869b0c52195c2aa8f8f20861c2c44c4a0d88523f4417a952508520f9c6d28fd107763ed41398a0d206201644e182c2a06310a41f38179077640c47da4ffd9ffa4d82818cda508520f9c7e886d31f1e15742aa90af11360362506c4291fa20eec7da827307ce045408f8da5124e0ea451082af141a296444d85551f1e1b4a506c0c51419296606c8ba500b206842b18f6e94430334506d24917492776260903088bf28345108a5908be2772822c5bf0f661d5a821c7850986485a81ec4bf0f0e0b3490b5031a49208c2276c4c109da50645d2502f84be046c0c2501b8e7e05d41f350139b9206127facdb1035636fa7f6cff51fda363c0dc8d9c9fdb06c47f64ff5838e38ea3a2c3e70e8a03d27ddcb59164e118457c4f8f85923e3a7d5c6490c8e29e27c7c2cf0585249e21484bd1f1e141c7f589270e521fea7d2c75f26a53e3e12c825f1f1e12f47d290951f753e962af8df98ac637e2426c4bd10993e3e21484bd07ce1d044264f798de23d8a7bacaf715fe190c57a4f6fa3b651aa161c11f28610afe16182be97870b040558bc29eab1e6c81f835125953cde4168e8f1052))) (q (ReplayFast.packedGroup 6 0x3c82493c06f124e00524c8c26313ba2642444c4e7075a22224eec26313ba070c131801507b6540a4eec1c3039239324e0cb4716462d14a0493e525a1264603780151dd206ec4938e7484ef504c75c4077802a13ec00a848b091a11f4247842904c601ec03b818507b60f7c4c888e7057e09dc181873f050e27024e9c66b013215cc06f80b51df52706821801504c610a403d818507b6122c246848f09d61fec90b80950b5219ac06f80b5198909de03d82630c1209da4c8c01504c610a403d818507be01dc304806f0916123423e848f132209de13b87f71382150407049c1822a414404c855500b63e3c366427784c6102c08a905100f60eec3fd80950b52026406f85550aae156402c904504ee0b0a4c8c4eb1a52485a324c64917be19145ee46498c92191c5ed40778852047c03b8184931715cc04c49858b0630ea4a8c04f1e29249e1ed955e857f274c15f48e79eea249c4738bc4924f19243238bbe8e7f249c39f86470c862b7a493cb8f17221914573473f8e7e2b82473c645178122fe2b5926c912f15a42b1802691130ba436a4865805204821eec3251f990ba67b886ca80df0054246848f08521964091806f09fa0612037c015091a123c32c83e9091600b403782e9044501be00a848d091e19641f4802d0246122c2ec860b10ca15a42b1862d0c5603d403783dc90cb0054246848f0cb2181c821865b0aa6198a1eed07f07b901be016806f23351f7619286708b77051407a85bb0c191e6e0e492db2342044a3a2c5bb0bf11c5e1319040857f2d645a086431699016e2ad8555057d0056214801500b6101c1318506887b12cc21e40ff809603fa2e8c4bb27d513b6231941488bf1e2c83c8672876b26f44e389e113b61d7c3d142939382270c013409580f6098c2d480e080b7005402d900f012a0ed4260840920860eec83587f902f203842a0825f8c6e2eba04bc6f32595016e04b809504be13b48218927281e10a402d922905262c9c5ad8b4116ae0f9c3d14293a81e13b404b809504be0a4c1b2c75d0ed22d12149d40f124e005482183b5094e13b404b809504be016c1b28293053a0d1a149d40f0ba2503c22f8293168d117e38b8b2b16c61e6425a864308be261238bc78b0f462594a018b2c8ba32d945a48b2f16ce1e2c321879912ce117e48f87ba86cb2cfc3b4886485272d1456f940b2806259202dc097012a097c276845f002a249c01c8293281e40c42e8865900b60d943218dcf1d2a0cac4734365965a0c1c57f429380720c8c1b2940f124e13b404b809504be410c01c90310ed20ed4253829286cb0d9401c467195fe2bd45808aef15d62bf456b87651eaa2594a054365812e025412f84ed124e3eec214946b054209eca07892709da025c04a825f20620ed4253845f20860f9c1b245d196062c4c2308aea86cb0a4c1b28b0308c22c4a1f3c75f0eca2d8a1b2c29306ca2cac2308b6286cb1e2c14b896515b62ba4171d03f09690a4e57f8b0115fa2e549f5425f84be4fba04ad40f012a15e4149849b23c90a5e1bf90888527098c04a940f05261fe432c4293812a117c2768097052615e43a29295052e503c1da84a72086249c32c8b2516aa33a43cd8716852f025431c808109da0ed4253845f20860054493940f085222fc32c85bf01ee4a549f88263245233a414b827b0ff20b0c03482e315b62b7c44b8ae485c70d941f3855116562d943cd82e28aa310847f943e792ce25bc80889250ba219c405a859701bd0d965848b49168a2d0c5a084210eba1f7204ac4ed076a1304253845f2086249ca078429012a1dd424d93f104f61f4c3fc87930aa20f9c1b28b0916922d145a18adf096a0ae4210838727b6261a38bcb5516162cfc5a88b4f15c21d7c379895128150d9604a8775093610a49f887d30f261fe41dd83b5081241ac13d84ed0982129c22f9043002a249c1f38551112e0b8e5b28b1116be2b9425a86f305720e1c4c3871706ca22242cb809b22420b8a44bc75f0f1625944b6903f111612d458a8ae916c20ae49b04551893610a49f8803319d226421f3cb2f16561f6c4c3896925a2501c59382a115b5025604a8179012a047c214940f012e0eec1da840920d615444c59043002a0f9c181829d013215cc06f80b501261fea1f3c3bb076a10248358095023e025c2a884c1208600541f384290ff61544a07898b25ce037c027809287cf10a4914899080b72c9402d8b52812b10a404b83bb076a1024835855109da117c493818500f6135414987450852061402e83e70ef21d6413d809485cb4c6c8244095812a4d9c1728adb15b20c1c56b42e596761e2c210896d12ce222c48f82e505722c345818b1328122baa3a2c429030a01741f3875909aa00cc13d808126ce026414b80690e8a26dc4ed89af05721e2c21094d68aa3046c0fd4097876a130400a89270aa2155c0cf81a31b4a046c506877909aa025c1a1889693b300e41918dd0812f025c44bc2fb22f515461da84c1124e503c44b825f0936369408d877909aa4d9c4ec8f6122f615424ecc62d0ca9225e49383b509824b32432cb51164a2d543d1c78b201a12d2276c1a5076a13044938865112e50643d184ed007127164e28039038a06e474149d393a619143238c0a93a730243248c0c938b00e477481ab1d71262e9ad92290cd51e8e44b81790f4524f603c86d08f47) (q (ReplayFast.packedGroup 6 0xce433545cf8af2026226ac2b9070e4d8208dc11b09a9149e808891f0a4e173a3cbc4ab25711cf63b187970cf61cf24e5c583013e49cca0f49c18b8231ea4dac633033926c62c8908c935b16444678d0703e526460208583284d210e7c88842887b1e6421e498b84b602ac06b49578b16169c2b6470181561c02333c6a10a76199a487c30b064600e20c9c193106d0c2e1928dbf06fa0c7c1908ec100660c2c74181dd0cd6262c76c80b51c16255c06f430b864a36fc1908ec10616382c05a942f1db10c2e1928dbf06423b041be830b121e355c4ab8c4f1db1255e4ab89831dc1255e9e48ee9106e23448a58e4d02f20bec373490f81364482185c31f064a36fc1908ec127923ba401980c71316355c0f780411c9a0c2c57d8ed886170394284914b119e3dfc403830b213107ce97288ce81df03bc01b81f307b617840974903a1da4bea474d339222d239e14f86ca8a3f147c62248bf80824bec4d48f9e915b23c444bcfa1188922262b78c1a8f7f20c44088c448f671c6c3f38f2d216d1e6e8ef812c8edb14fc46d474ba5b201842fd814d0bca18423a2c58b21991cde082815d2002487238bc41d046e4b02343c3db006e53e22e9c41d048a4aac7f945bd89965342208c6310cc50f3e208876d2822119c4818819079d16ee39687370ba515a60488200829305249894537826a08f495e448989122e6a293c7370f7d137e19192c8891f0a8467a83e987d23262214c6dd0b0a23b21f4ccdb0182336c07480cd18a50f9e1d4880485870d7c1948f5a85430a8464c42a98bca15d40f6898080ef010403b42a18a6e15bc0b08bae8537181c2914259988a204441e8fd682c31c9c64c414587760f044744123a7be137a08fc6470f7d03ce7bd9320812b3e8488640779f024c82037c34f18d901a625b81351fc1016e02085830116541c79b9058803b0104991401588520054247848d091600743bc805b04c6061409183db00d2025408f806f010613ac0a2921700b20b0c343807701c22ea435240958f121d2c3c2860d00ee02543fd406989f6005202dc17f003a0054245848d08fa123c27d806907d20f6c150825900b603cc041855b0ad205849f18fd9135a26c41c6837f13aa26d45e78fc880b70a841ed8779089e008c2aa856327c61c5c0d0805b0a4e271c4ed89df137a26bc1f385510c861e6a079c259002a0fa41ed801d05520a6c03484fb091e009c150877907761a8434d854711121feca9285bb01e63eda172ce651bbe06ec76c425988520054275848d08fa0eec00b80511bfa096483e41458a1e144c3524069803a1de400a848b091a10a40408029013201a42aa81451fba0b9403b4145802a122c24680290132155403481210cd6020400e877907b6476c3a2801507b6122c24680290132156423e8069003a02042aa91db0aae01ec3bc848f077618343c481450b7a067c33087b326611cfe81d851a8e2f144428785550cb617e2293c9cd1396476a1cbc2a905361de41dd91db117e225c1cb43e9803a10a40bc8fdc872f1ecc45e43658c664e02172c68705850afe28786a4844732742109008822b1d7c3c540778cd61a92037c0df1316035a02dc9570ce236bc6ce81a71b79007600a848b04c6016c091936707d210a40c28071044643dc00e917b21e601ec172405b802a123c246848b00de10a41b2811f022a0f6c1cb809900ee016c15f82630e7e05e44e94077802a122c2468365023e0e5c04c8555010201dc29383db07564514456405b80f2016c18142bf802a1234037848f057d0e5e0378015091a123c15f801506ca0f6c1cb811f0852045438b806f091612342478dc70e7f239c143873e8fbb02ec0f8406f80ee0d9408f8527002a0e5c037848b091a11f46f880990aae4e043ee8f40915b0d9403b801509ce0eac1d692171f1e1b3a3eec0990ae6098c0a680b51dd23d4c75c8e33040e4d1c0bc8d7e8ce319c47ed8d908ce306fc0d68d8e8c933c7c1908f0086cb0e5c0378015091612342148263030a404c1b28649018a10a400a8263030a01c4246848b00de0e5c80983650c92123c03b8af30132155c05780c708fa13444738e751e423ba47a98e33034e160c75c819f040619c41a7924c8ce31c443898ce70ff519266df8df11bbe367c2e481bf15e90d962148263030a01c402e901326ce0e5c03b806f002a122c246847d091e1f7404c80c50aae122c246847d091e1b4436a903d0fee19243388b3d06ca2cec3d18b208c9322b439f864906fe395c0df8ec6915b39d47908ee90642069c781890f1d711f766df8df11bbe367c2e481bf13822d023cdd3e5282919c65718b5716b22c343ad82b906fe402a1cbc07700de0054245848d08fa123c21482630f3626449b3818520261b541d6805d09a21b4436a903d0fee0e5c57e8af915ae2bac338875d11590e5e4738711010e1f7476b8ec51dea022c38e80bb10623bac7049061072d1f7604381bb0fba398a4c8c263010e01dc00a8429023e04541ed85270e2e1b541d680870daa222604987dd8e4e3bd238bc26300f20eac38b830301c2163c02d90ae8f3701dc00a84290f360f6c043888907b91e6e3ee807704c610a40a683c326ce404c3cd9341124f0c9472b479b8f36172404986d491130eec44447dd80ee2644131806f002a249c9b3848d091611f424786d10daa40f41d687f70fba) (ReplayFast.packedGroup 6 0x28a44f594c104b60dec283844f096a047c525847f05250e8653a8a7705a6361453886bf14e61d6c5ca87950df217443eb8a2913d61ba41d04d858e221fea696c4b51495341e3a1945a99df0e3438c4ceb883a114494b4ce987761dd43ab4ce788ca283a672cb571005335e228803899a332b490e878f0ebe28ea329c4c70cd104960928652998b158c28985110aba42348384cbb8ac6008c3d387c503422e92656c11d0ee6194a53cc77316ad194e28785110ca617e24e6ca79139932a619580389943108415d8ffe993b191c33942a5854a2e3a516ca85211228b25c7c5130a1e2e3a0c7c5130a220eec0c744a9895233aa640ca1108d2282a604c71312a101be0378c0898e7144c5a34c6d95ea282a61dc5630aba086c3344c1788461e3a37cc6f925952a2e3f587fe8ec7144c28787590ec61d6c3528a8a89bb12a422b84dc931709ec5464841846621020cbc323032d1c061d1898a874b0e9438043cf82160f3a214c50b0851303629e8e469817108c9ff4be188d62f8221ec46308792f0e1648e4e930315c44c04ae18062528a1d0c3a117850bae1b782ea8a7314e45704c0987d2335a2a5c54b2419029e0538fc490eb0c0443a4881910246925efc58718e52f762ab94929083026c4204bdb8a1249f2566c53f159904ee0df813a979f0c24a4d4a3f94ae287c1838a3093fb013c06f428b947e27f44f8828b13d92f162b1855d043a505a239c4731366118c507447388e611844de46bf94de1afc4fb4bc1890a3faa57ec50f0a221dec2fc4a79947a042c53c499d95fa28ec082899c9723143c5c88f3b1db23a9c732832104d63c548898b9b816638925c8c50f1df52a36289850f050a0a1c5238a8d171f1de43524b8da7423c52158c02500261dc41584995886e26525b3c4bf2a6d2d962a08bae96c70a2c77d4b618aaa004c1d4809896bb15540098b5c96bf377c1948efa96bb098404c4b5b8ee617e237fc5130dfe3d9251fd319050a0a1c51f47bb8f760d7c1a88e1496b303ec6774b578f0a1e8445e4b558c8627325a9ca9308d629925a8ca010512290a5a7c20323612d361929180969710dc0ca4b499f023e44a8d45498a921c225a3c2c50d690ac63ba82b0968b151c0704b43871e0e2c53886c714012d0641b8d2d1071114e5a0845308ae288a5a0ca1108c2299a4f1c9e31422116451b49e388a61144505499593ce294411e89988efb118450489ed1416278c15c811b143e1df44ca4b3f95ea282c523846114692bd657a8a0f08de296a57ac45908ba288a3bec77d0842327457a89708b4319bc2d04b3d871a284259dd231057201a444282e0861b161c1868088965f26544d9810514152cb69408430965709ac593c2db199927560d889d4962b164c04186311e512b9e1af930a89ff13fc22884691659056e967815a8fb7086c96647c3962a2b9c0e081c5037a36723ddcf17069e389a396c72d0fb516ee4b3891f202225b44958711100a1f0c3dd8425089e1cd42dd869501ee2c9a08fc75b0f2a047a593c27b07c50dee1fc83fb01560dec37487d6964b105c96e4b23897e0e8c5904af388462bca590c26321912c567228ae71b22072c6de4b138f4e1f4a185c30b1d8d2b9e5898cbb15ce375a589ce451b6d2c46042805329b52c360608b32918718cc2c988c28b7b10b425f85bd081a050c3364b09857a3de21e8c0f707a1113632187c08333066422644c78332131c2444499893233a2245c4250916141a581d0c9089e3fda580c37f27ed2bfe29e90729357217c2a392f4844f089c05645379faa057220ac98f135626e44ef89c7082a14dc0848fe527e92bf60858107132d062e0c582391d052be64d789b90512273a57ac13527092bce3b0810519a12bbe3c382cd08190ff61fe949695d31c1c166870a95cf06fc0e28d9495cb0ccc04545a18b062b2c2d0489d8e3e1f9c85b94e7113917d60ed90d48bc317842fa906c95c726a497d4959a86e31121eec3dd12b2371a570c02f10352b663c48614922f087c13247d189fa2012154c1750bda245a13bc1af055209dc6a647bf8b061604702427784ee06ec0d78e83038e069401c87cf09fa05fc2a38615298e406223bc7bf233d0aa60dd81af1d0611dc15480bf1c050aa615481af1d6911de15481af1d6a071c01c8ad90a8206940d782770ae240d423b8ae119521f42570c789194232b430a858706aa053498e47d19d021f442ec915088ef06bc13b84770d3615c42a0903519023a9c0d7827708ee2b642b8804115c236243538ae30c4e4d92571c83711ba3e7c32f8eb095c3159c9b288371f3e3af256cc1af03763a0c06a8e9688ef09dc0d781a515b211dc73c8e8888ef06bc56c804115be3a1c192847695bf026c0744ad984ee06ec0d78e8315b206bc56f804103763a0c19480d51d2211de980810708ed2b7e0208ae095b3456456f8ad895c30cbc8b44adf8ae2305a56cd41d01aa3a6213bc1c904ed0aa60e482a904ef021c13b42a9838e00e40dd81af1d060aa456c4adb9d6e4c3a569c32f15a52b6656c81af0b2e017404380db0b2e013c7534ad9837606bc74180bd01d23a9a56ac6290bbe361c9634a598e2647e2510c1ef175928362aa855d215d278620b8ce488f3159428985110aba1a7c35c84790ead277616d88be93ab039430f85c92296233c46a8f7f1f823e9c97049d383ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa445e82b106890e7603787f50f0a1e84149809709261d643b987710f96004c011812f0a8e0f3c22889fd01660df41d3839d0f862be44d789b72112276a228c55501be0df47f582f908a228dc524845b137d114622889b908aa28d2228c46708a226f21e7c013004604bc2b186bf0c12095c0ce89470de61be45228a7f150a29941e789da8df304544b2897106f2232c37c86ff137228dc4f284550e2d1bfe2b18023033a335c4f48a61200a26fa37cc9e726d6293a379ca3b149a335c52f46bfa9160992249cc9916ad01be3fa87850f420a4c04b85130a2241c43e6849d07d20df4027837d080610041fb844f0aaa144c287854701b62eb4352830306e61afc07d849300de27ba35fca9114863fdc5a88a888ca7151c04b45d381f6332a232c5630aba1f8c331419988ca299c0cc8a3688cb174c52384651445174e2358c80860f26cc4db8307137917464488f3089c3299c53289f5146e284414281991fed13761c88b3c89ab10dc50744b98a26143c55d44af895e3fdc2288ce6895f290c1c78a0a89270e1c1c88a2688db26f44e389df0b925052223c38714110ec61aa919c874b1e1c49e8ad88743280c4f089f086f7096c334430b8f12183215cc85f0da90a4e289851119d1088e03c93c283330f0c2378c8082830fec2139118824b1d6c20e920b0761048e0a08614823f144c2888fb6823b1dc45ab409794d6025c52e811f023a29cc20e81230fe629d409293df004a004c00d802309ba13847b48a4b089e11b44f587ad088e0a4a092ca7514ba29cc20e80250026006c0118245047e0a4c4f584cf0f2225c446584dd14961eb40cc412394ba29ac539841d004a004c00d80230ffe048c122823f048e0a4c4f5899b0936131c51c8cd11496400c498412394ee12bc539841d09c6231c81f88c912d229cc396878e823b025c08f812314ba29ac539841d0fe629d411182b90f2225c4465830b023a27ac960844f08d2503c51c411d94d6025c52e811f024629cc3f98a7504460ae420e8791061625bc49280250026006c011811d193a0a4a08ec14104ae0474092430b804a004c00d80230466091411f829313d604740a08125a6ce27dc1c28124857329cc53a8a5d083a29ac53486431fe625bc49282b9047e37544f542b98ce629aa111c61714ba1fcc53a85130a22088c23484571472292c3bd8fd2844729ac5398a5d0fe629d44cd824725761e5c4f58125874a28a2091ca5d14d629dc2578a730ffe107409282231336091c091422394d629dc2b1855d044629a430386628447107425780250026006c0118ff30ba625944b88293207e232c961823f13d6131c696412582c2158c2ae812504460ae424d8a3908a2194c52542b9889e158c2aa80250026006c01182930cae119c22a8a3914961dd45894223889e0094009801b004632b4a07829308ce28e2092c513004a004c288801b0046185c3b98ad90eae1e9c525845108aa28e40928292823f025c401811f012e201208fc11f012e2974a3f85130a222d5c83887751472335c2e8411f812e29745388a730a26143c1dd83bd0e8e0fa451c8a4b071211445148f671fee09ec35286ca812f047c3fa811f0ff2088c08f8555004a004c00d855d004616ac539843d012e0eec1fb840114722c842838417133608cc12d826113d60a4c09a8736812f047c53b8a7114e615942ae82b9061628a438586f3070e0e0c4fb8a1318e612645378a39057a48744b28939207e1ab439a80968617047c111855d0aaa16ac538843d07420dec215830a887b15540098495092613f404c8ef486f729c41d0811f0aba15542d582230a26004c288801b08790ae608f8a7714e215742aa85ab0446144c009851100360ae41d0837b087b5494838804f16460c2c03f850301bd0e8628986e90dde3d94537437b8856159428985110aba0c2c83892fd19c50c2e25f8a731646141c4cd825b08461e444f58965207e4e0a15cc11f14ee29c42ae85550b561dfc11185650a26143c2888a290e161bcc6718ce120e2013c70c82b905a631cc365868d0ee2240c35282fb1ac90ae65398a710a1e27dc88c9393057210841fd840704f6141c59084d504b6266c442806913d5088e08f83a3075228a45098481060e292a08fc11f04460e8c35f4223823e1f9c08f87f7044628a42898f6709860dd416086d2844729d408f8a730eb61fdc26182231642266c60b896511720dec283842b06161b4a1bdc563004a004c00d802304b609844f58293033a10f44a38a4a8617144c1fd87e70d69088e53a811f14e61d6c3fb8a710aba15542d584c314d6113c27e82231336305c25c89671426247c18583831e3e19bc3e0422386f629d408f8a730fee29c42ae85550b56130c5358563029a181c0a183a114d2195400a89f70c8628e41c382b91e322c0c1448223008e4c8a1bdca75023e29cc3fb8a710aba15542d5851306f629bc7b38a290c2a098c1d089f7070e0ae4111805d13fa1afe51483a909f6284c18385d19fd6292a1bdc11f0fee15742aa85ab06f60e8430a44b9889e0094009801b0046122c2488a3915e60a4a1d0c3ab00f2098c4fe437b8d4e047c3fb86d2823f0e844fb8a7514ee1e5408f8a6f14e61fec21086ff0f2228a44b284b927cd047e53a8a770f2a29ac01280130036008c53987fb0eb60eb43c5896512ce40fc48f86f90ba2) (ReplayFast.packedGroup 6 0x2d6200ac015052d01be2bf816724ae14ba00ac06f002a025c08f87ff0e5216a40b4854708a202440e881e9128e0a1401c411f823e1ca404b816900de025c00a87ff04aa095ca4542558ac61574332860904c9047e00a806f012e1ffc3c285a90d7a181439481690c16013c38d86c902c2009400d837705a2095415885ef023d0ac600a806f0ffe099426785630aaa196c3c28afd08622f1420642558ac6157412a8664852f01bc00a8804850b005403784531492296c2358a0e84c70a145204015802a098c04b87f70ac615748434263802a01bc04b87fb04c609849ee8297056205a217cc5550aba42bc5a242ab8eee144c0128013057e1b1c15542638ac601bc2aa865b002a025c305860504c61fec17c84fd09f605a217cc4c300720be44e489db131e1d6c60b896f1faa0dec4a38473137a0ea422e89b915fa122c07b823318150dee2b180231fd6068217cc0390ac6144c288802308e20be40d0819d1fa6096c3bd8a3d0c8e265c1218ee885f3158c2ae89c504b61992158c3ab074653a401c8feb167d0a5e1d4849126a1098e0378a93002a025c302856304c615743fb866284c7025c00a806f0ac6155428987fb0f0a130c30589a708461e444b682b11116196c13093dd148e098c14b8491076a1f8c80b42b180de005404b860b134e18145408a8712da25bc7ea82b1148e4f7457e89df01ee090c60542b1911601bc04b80150c0a2a0430589a7026e108c3fd84c30f0a2a1c08a89df04c2098c14b842d092217bc1da811e852f01bc5028a2313162c040b483a31465098e0378a87002a025c30589a70c0a2a0409b811513be09841d58168822b108c1218736802b0dec037845b079e0a5c00a8a7d14f6271c3ad878b12ce247c2768a4d08fa3faa00ac37b08be005403785630aaa195413184c30562116c1e782971cea144c28885cd05f2277c4ed89d7022a259c2dd891f139e1de47e98ffb089e11b217cc107134a268c08a89a712ce247c28985110eca16ec4d084ed0ef23f4c4cc429788b60dec00a826300de0be41d68296882b10544e343ad889e130c15885630aaa1954011825b033a251c1d68e75082b26744c7810913710be622d837b0986005413182b100de158c2aa865509a20be427e8e5f133a10544e6445b802a025c1308168860f288c5468a048563004c01182b1060d098e04b801504c605a2216c4910ad10eb653e89c708c6293217cc015052f025c0b4c5550aba42bc22d401588be0dec2aa855d07560e8c1d480150a0a13ec857837d012e15540b4854705f105a67f5806f0ac6155432a83ad06fa2cfc0b48b8f04f6522c24087b9052e190c21644818046158c0d18ee9132a3ae2216ca2d13f50a5e53d8a1513f20a5c515416980de0eb40128feb08e6004c1578763291605a21d6c3ad152505a60098025055e2cfc57a877d14aa29445268a5314ae27cc32185bb0aa100561d4802507560df404b837b00de1554009842d00f613ec7f58a0d05f22cfc00a816907c647ec157445f8fee0dea1e7c3cf14fa277c3228a86879f3eac5aa89c6860f004c011812d060e3f9a1d6ca0514fa28cc511898b0ebe0a5a1cec74302cd0dee04b85630aba0dec037839d0ff60eb422d439d80de16a43fd43078026008c84142b184c204a2037c06f0a82025a0a3c8a7073a28041c789f480df01bc0a38803060e01bc2b1855d0ca60f3c12a8668828f051c1838261012e01f41d589fc828f0c1c130814706fa117a0a3c30704c2025c22d850109de0ea41d1806f07d20c1c1308097068a051c06282b088ab35346bf8d571b8a34ea21ecf4d0cde3b82158c0b5004a15742b18013003619a4331860328d21824302823105a24a8c57086b9055e0ac47078e511dfe3afc9088d5a85630ac476041478a0213bc2ae806f07460ea4183849504c2025c2b180250026006c011908d0cd2198ca3481470c120b4430286b9055e26ac9f980d9025a230c0fb434584f612e49f9828a860f01bc2b1855d00460d1422a8803087a12245b083a3075213ec9118481060e32ec5d287cb211a22f2244c34508bf116c04b443d80de1154401834508020fa41da837d0879116e2a389fc88ab0d1432983cf8e5227f21dac3f707d20df4283434580de158c2ae8669091201bc00983cf08aa116c04b86090c0a008c0948789016208cc28985110406096c4018c3b0e22058436486c30d7a0a3c8389197076a117c1a28ead0b921efc96b445fa9020d142cf88f111a2145ca298769020e269422f899e891301bc009845508b6025c3048605004604a43c485630a2614442ae8c3b0cd2096c401816120e2465c79883b50e9239c40d88eb288b7158c037855d0cc511562df856300de15748438096879f0f3c04b854708a31ca459b43cf80de158c2ae837b10050e761c5837f144d0d167218039037239d2158cd5d1e06213c729406f80de1e143d08293012e15540128013056201f436382b3068a0f3c1be839c879f0d14009806f0f0a1e841498025012e0ac436382b300fa15541e7839d809e00e459b80df1bb202640e88b5d09120e721e7c07d0aaa0eac7f582f9073b278c5248ce714690ac615883458f0a144c2888c9920e10ac603787850f420a4ca3884b905161fcc28986cd1ece3fac01c87f5075e278c51f8ef3095e2922037c7f30f0a1e84037839d0122194c59b837d074e)) (q (ReplayFast.packedGroup 6 0xc7c2b1802302120cec3da8293244600e43e28ea71e8206e499a410991be23cc470883f0a1e005479d857f19f21554289809111363a0478a8f411306499c71280b11db101f628780151e76025c2a38d6f008e31341f38f148037025c00a85650a1e1574353810901263cec5068f3f00360a94366807d074e109c14e8d6f1e2a3bec1818047189a0b04747870911e64ce47a2401b803604745118a1f0eb6005428781091e7e04b450c8679031e1a4a096c0150a1e024c50e8cf90776025c5c786c704f611e44f68f450576502c3898ffc823b04241dd877516ae006c35380150aca143c2ae80930e0e3d1408e82a509321b3208eca1d0dde2892084c01b002a144c2878511021204740b48cf519f204b4838809103ae00e47538fbd09a905a60848169012204b604b80150a1e377c9e286a70a1e0054049801b021206940cc86cd19e63cec67c8cf5023a1e0404b85550a26004c2ae8023008e023c4168e8f00c2053409687770d4a09ec23c8f450b0a0d847128b0d1e2a241c8578f3e8333143c00a8f3b012e0b4c03e8d6f008e415c0474169823a03dc00d8015143e282c5118761243a27844b68967089e3204636892b1fc64e1c13d8169204628620b4c50f0e9a213208ec1090d4e0054287809319ea33e473281690d9a06640e58771023a22f440187c504c210b20e5c091012e20141d4826105f10666353850f002a024c0b486cd0036025c50f9471141612e477d921d078e0aac5118967142a247c2268a1682d3143c00a8f3b0212069400d809705a61b1c03e8d6f008e018c40f8b35011e377c0488a1f1432282c33c875d267e2c92084c109025f025c0098023025e182c0934109802a143c7328097002a158c289850f0a22008c67a8cf91e7605a40a6807b021235bc7a0804700c2207c3868199079e41c401c81cb1372271c081922327363a9a0b4c50f002a3cec67c8cf50126006c35380970aca1554288855d165e0a140b482970bf242bc2a388050eee3cfc6b784d107521b340238f1505a6018c9d288250e2641842a48f44852f05a42aa85131d010a164ce841484af12c47f041998c16025a0c7c9112869058e2a3809682171c6c913401b8d4e006c032c31f002a1554287801301261b340328efb064e00e45af809903d207740f78b9080cb143c00a809700fa35bc169831f004a004c15982f50a1e005478a83c31e76011c18f855500262e341918099007206941ed81e903ba399476c8ea702aa0394032401f802a143c049401b82160b4c18f801f0036008c12b8125033251c434f8163050a331414b818f05621f8c1cb42b18a2614447e9847d0ff90a5e00a850f19f1058e0b1831f02160b4c09282570d4e00542b285130a1e14442ae8a91071a0a5c08e8707152a1bbc67e90711e550a5e00a850f007254ac78a416383320c7c08582d3024a095c04b80150a1e113c1428a91071a058c5a98cf91e2a11e41d18f450de228c20b1c31f04ae113c1428a9102160b4c09286a7002a1594287855d023a1c1c0b18a94850b0c7c08582d3033251c413d82bb0842263418f8257002a143c1708b0106fa2d0c1c693cb145e298c5ae84bf1fcd066618f82570216025c289850f09721d343528b8f05561d64142844f0332213459f428585620a5c14242b1802a143c9a58a44852f0e34169831f002a143c7fc8421281632845238a3b12da259c4b8894d123e232c79d80391e2a33bc38a844d0f82011c27d8b0d09c238946158a9913961392142ca911ff2290a092c5130a1e004c3a395270d49042e18f80970a26004c12b810b0e8e0afc36395268217025c36382970a26143c5028a03050a00e409286a5171e1ddc4f883a113f238040858799135e27cc23f8804824b280414b8a05050a00e400a850f19f20c7c04b8555002651c423c818f1e8a1e4c378812513de27d41d1848d01322e32142c0150a1e280414b8a0519f2025c289851108de11844f889f30ef22e3c7e9847905090a5e18f86a7012e00542b2850f0026157436184b90d8e549c500811d0e0e0a160b18a0684af1b0c04b411f8afe4b9498a41098ac6155432d81690b7d025e00a850f0126095c2aa855d14d2047c0848a730ebe16ac04b88bd050a2d5c3d38a770f46292a142ca6b04ae29a42b1855514ea1954321828482c71bbc7a2410994e61d643c58967202225b4495875904ae29a400a810901ee175439c829702c629d214bc759002a1dc43498a6c8213047c12b8a69002a143c14b81091cc90a5e4b3901104ae29a400a8a75052e058e0b18a6a82131d043a380150a26143c01280130a221f2c3b89071052629b451c810b0212270c4cd8f6114260acc5b1429792da24ac12b8a690ac6155453a8655052e113c1588a390216042423789c313363d8450942b18eb200543bc8a6d0d2e09ec9cc86d4852f005412b8a7512ce1d6453485270c8629aa12bc0150a1e095c3ac87730eee1dec2f78a7514e629b451c84170f1e25b44b38e651256247c34b8693078e1cd43de4257823e0a5c04b88bd04ae1e9c5258a7914ee12d44c3896908ca181c539899b08461e4212bc11f052e025c12b42978aaa15742d54285802a143c7a04257917a09563f187fa822b2a0c5488a43022a275a0b4c50f0a221dcc2fc87c51179047e53880150aca143c2ae87870f0a4bf45378a770dde33f204bc0150a1e) (q (ReplayFast.packedGroup 6 0x256c28c435b8afe142c47888ef11e623447c08f911d1e3e24a20854b0dee22c2155c08100da0d6c15982aa86f7011c2bf850b11e223bc4798f811f223a3c7c4923128824b6403182bd096e04f416e8845088a21ac4a186ad0cfe22d430f821085570d6c01a85771dc205ec09782ab0e22011c0368597197e3bb40868e0b1692207443e806305a6478c8e68d510fc63934346880309f600e419388b286b73b840bd812f05561c441be806d06b61ba476c8cbf06f61a340b48e0b216e2f7c44e839f0e060a3a0b4ccbf02d10dee023857f0a324c8c46788d91f22209ca2092d91f06018a1adcee102f604bc1558711008e15fc285859706b63b64776810d1c162d241ce881d119e018c28c851705a61a3431d86cd0d4e510446e88e1116a20fc3768f8886c32144a12435b9dae165c775810d1c12011c1ad80f3186620e2155c047123625cc9d286a711e223bc47982d305ba2344747806106c21c7c61b86e90afe3e4496c813705563ba21b0c97311de3e042cb8eed021a486c705435b9dd6043490d8e0886af159c6c385ff0cc504be0978ec116da05ea17cc0471f023e449908483288104be76c812f05f10d162b5855907a90c1e8f9822685f305ec77082978b2e0a5c08680e91b7d0a5e0bd806d197e36fc776816301d104be76c812f02f63b0419b80330af202cc040837d1dc20a5c15642d78c4e26c41ea42978e2201b465f8e0b07aa0a5c77642378af2020416b412f9db23b840bd82370e223b0401983370b2e04bc374810d1c160a5e14b82d0825f3b840bd8ec1046e1c4419b82f901660c1c17a806d18c604ba183c2f51cba42dc5ef937f09f61b943e942f98e2200cc19b837d008e330466180b31c1a0b4434693230a32240c20f88cf1f022cec99042d185ea0abc5e186cc846f3b0419b837d05ea3b642bf897311de3e4496c88f31d1e246c01980470a16514c96b9357274a1a3420f813705760abc1708267111a3f5433e815c813f15fc90d809f106e08dc2ce42ad8afe514c96b897312364e9433c876911e60aec7478887083e4d5a0bdcec702f63b84023859705a2243c17c8dbf22ca41640458ec1070e20a47c0932111d60ab217cc17b0af202041688cbf054a1c4416bc06d07a90b46770942b1dc24ebc0bd82d105ae23ac6da42d79dc205ec90082d19db20b3e2bf8f0a85930ca41ec42bfa8a6538c96b417b9dc205ec15f82c91d8d042682c948d02120b4c38886a7186d0b268b28dbe857f3b1c023857f0b2e36fc760890f20b2523404582d3070e1c444148f81264215f4156ce0b009e3b620bdcee102f60ab415f8ec682a302040a842bf810201b416d93a5054a0ace65f8d1a855b3b840bd942f1d8105ee0bd82ad1d8d0ac638889ac855b165c7cd82db103e20749d288d10e263b6402785190a2e31bc705417b9d8e3ba40bd86e9008e01b42cb82ad0e2232fc76c8ec1009e382c4c885192296145c3468e4d0b8231bc40e8bdf069a39742ee87751b0d0ab637480470afe4e944b9891b05be23c447788f311a23e4474792d900c204dc155ced91f2e514a0bdc2a502f63ba2152c7131dd905ee2bf897311de3e4496c804711e63a3c030813711e223449d282df1db24b5ca1285c302f50a7616b88e8852f1a34149c5191692233a145c31f01e50a167cd82db13222074481826398de145a11bc8d11bb632c20e5c2db198d06662bf8973274a514c96b891b11de23cc3b485c90cf23e44747869525b24d5c49b8137083e215a0c7c57f12e6514c96b891b11de23cc3b4867905763e4474786951ec6521c9ab892d026e4a9a0b4c06d02c70db444e4147802600d461a857701020db42ca81470ad905460368d1a81e70d7c07990d6828f15dc01a853b23c63dac3d586b680fb185c03e8614825f164485b87e71cba227427d850126fe547c3e986030821027e020858311de23cc7c08e8f0142027c97d91a906b60d5c09a8df2825b02e46a98d58824b0d4416d83210a3d047615782ad04ea1dec3ab4115876e0ee4403409791fa08fc11d8237153d01f63bb895480cb187c8194025878e52ec94d40238be6037200fc6a5054215d475b86290bbe195a00dc01305920b3c013401588d24ff2009c01f0036025c01180130d8e1b040328a1a8027008c00d809700261ae409289ff012e1ae45478a1b071a00542878cf91e763c5401284791e8a2c3471293ad0cbd009600a850f171e098c77d401380460054287802500261b3415781151df60a2c08e87fb084a143c00a8efb060e158c2aa85131ece04b478a94e90072462c1938655142a01f450b412d8642287422389ec823b008c08a86cd002a144c28787fd1ece051c1d78f14822b008c0098025055e1b34a3380150aca144c28785110aba045467a8f3b1df641c41a2828b00724fc41fd86b50e1604c4712832706da28744f684dd1e2904560098025055e0054289850f0f421fd47b38293028e0ebc1458eee80fb190c7a04023941a0c7c00d80150a1e008c03e81631e7635bca20804711ba238459a8827107e022c6ef8091025e39948d3806300c23b640a880c90162045478a8e25070e3e22084d44129fe022a03ec0150a1e3cfa011c0150a1e3cfc28780151e760eec18f801b012e151c6b7944111ba238459a88270116377c0118efb00fa1dd49f98ce48047024446e90cb002a143c67c83c30776) (ReplayFast.packedGroup 6 0x145c28c8153047a1a44288d2310a1f473c607450180da1404719836d1a522272280c59709df3d640868e32825b15fc096866f00ea516c47888ef11a23e047c88397092a012c6e289cb1f12012432f932b0406083415e878109da34fc9498d4889db142c6158517022a13968df936a892b165c0278e12872f516c4778f911f0223c44688597009e15fc28584dd0d1e145c1cb804b1f12012432f932b022a24cc3c082bd0946242c30e893f116a111636d86ac872f34ec2488e16825b04b4781848512e61c4427286e9135a35fc79085170a323e6c637881c825b165c027849509ca012c2bf8445090a25cc0b38397025a13b440f881d047a23447c08f9116924c8c4a08516890b12e46bf444589ca15fc07b848512e6059c1cb844509db2edc16d8f20888b08f422284b526ad13962cb804f1c651386007924a89bb5144a2d44d582aa4e2a25fcf811f222d247c480490cbe4cac15e92b48973011c2bf88f111de23cc4688f911d1e145c28c92d926ae469c3489510896b2d2440e44b1a4363602257c83b10ee4e5a24acf051de20634708449382aa30aa165c61f249e52e432686db0eca16b41654491a8b649947cd448d912e20da245d1f10c25122628c85170ed2170c5b544858afe23c447788d11f023e4428c851700924cac34891ce8907187c658444ba8b623bc7c88f810096272c7c4865f08964caa23fc091163511e660e932a888b080c10392931d750eae0238c2b2882018c0ac867905763d8c3898886831f063c9d243979b021c4c6b042a5926a201a096c0471f36469c72a40ff81fe3b82011c59300da165c169830105de0e548f98349004503fe152812d0e3e11141cb853f05fe11e407f41a38b22022c68b882881ff0a940968445072e0eac07f8ec10172382c0258bc90e3e14fc17f95250a1601b4a81826b011620c441488831f02201c9188f8901c6080c1a484811c9a039474184710c6a06740d18201090a11fc1d74481805e10e42f681790d1a1e6a23ec53f08f31a8436a44718a7e0bfc097c71f0da904b62228397054a0bfc55b82a5025e165c0968e0b00963bb41d58ec12a0603ca237c59701b91046101834918c10a96152846e84f31c2c0558636829314f4028802f0b2a020c89281790bda10e44b58fcf0ab20bbc36286bb25fa4054309840d04f20522152cec7088a04bc1d582a51aae0144017859500da32fc2388ec10cce0bec83a82eb205a44bca1d86070fde1042238c06d005e32fc61a853d00a20c942ca919f08e211ce3888833296647fca1d8f9510bd11c641890610f6511be2cb80ff01b9004e0098b1088db004c58a446b8026255a080c01302010526009814888cb004c833446380261e92230c01322110b1e00982c688bf004c613445d8026470a22dc0131f390a56009829484e7004c2b640278026009a08bc0130a7e00bc17d807f0d424e2408b827304ea4122152c3ab088a04bc6ab845b0afe3b1c77682a50a7a1a8417d892f0da1116e7638eed08ee3b02229c53f0d424572228c02b2a8d0eb62bf83ac888b111476c444da2ee3f5a222c12f0b2e0eac2228d57088f07c407444458b2e013c7638e0b121e121a20ac41501b910c600c94a4882b014484d43e7864e435a0a0c14107c50eae07f8dbe82cb1c4c0b242b38e222f7a0c6c58307cd03fe07f80c5072d03fe07f8ec682433a045ee87c50207405c32b40ff831a18e41d5859701be00a407f93c902420c7c5e4810282cb0d5493d41039dc2382c0b286e90096142c65e8cb91db23b04135834f1306105441b88390d221a3c43f8fa111a2002446f910d0a2e16c432f932b0dc2264c146810323ad05962228e0a81ff06341d5859701be2f2407f8ee082370fac08d85e70c2d03fe76c818d056610c40b2827b01fe32fc213d075179d03fe48786e901fe1c444d687d9069e260c41b88391f42237c18a865f04de145ca71851882cb0eac0c6859701be10c4014804b0a160cfc94a93b71d063b04726898304d60592159c4450861063676383ab0b2e037c22382b31dc23ba421884270a163ba421885831d06187c226871117be1b5c45a818c889b03fc218444ba6d60d4c7f4894e888f10c47708445854a03fa213c0ff0e223b644d6914b0a2e109c72644318756382a216c02903ae03b40bc896b2319109e2e0817915c1105e47888ef10923e0408880011f3d0ace0368081056510562bf8fa328a614641c3903887eb445485a43e79fae49cc99b43cfa836361a1dbc7b108950eb66229473266d0eae0578397825e355a1bdc6dd0c3e10dc43384288557011c28588ef022a23bc1bd8f910f02510214bc787293908de19c812082f720a44168f911d1e1d2a0b4c8dd0cba2382097c237025e05ec770806d1b7e32fc14b8ed905563bb438f81691c16227485b8bdf20421c0c61b42ab8b2e04348ac8e0a846f08dc90082aa846f0aac097817b1dc20e5c38f8cbf046d0e9e47888ef11e6234474785190a2e018c13f867c872f011c2cb8eed021a382c1cb828b85164a521cbc5971dda04347058ed9008e15fc2858e4d072e167c5a4881d119e018c03085190a2e0b4c346827f01fa53c41d0c0090d4e2374a20439f864e03ca1cbc0470afe142c47888ef11e623447c08f91022a3a3c7c4923128824b6403182bd096e04f43c082dd07ea11144868943072e1bdc94f43979db6)))) (q (q (ReplayFast.packedGroup 6 0x1c44a268fb329d21a647b243978136165c1be80dc85b30df45d3834707c509361a08af68297165402880b900da165c3198229062242440a541fda39a155c9c04151804a03fc6c58df11b8e05446ef824d1bea37c407f8dc703fa34dc017839705b10f8e01c820109b20f1c5788aed084a0f8a1cbc0510172315c036859704520c440a5c2a306de50ec8ff885f0c0603c40a542d99b8e03fc6f881fd1a6e02e41a08db107ba06b4337806d029207e457b424d9be2371c0a88ddf03fa34dc05c8dd10cde158a0fec66f0b2e516c24888ef1ba230ac7c8810d02aa51046fa8d9f0d4e532c8e641518cde165c0f883971a6e04346fa871f073904b63018c9e804b054409680ff004a093416c81fd01fe3714234853f26d217042bb866f005215fc036854b0a2606fc90d88371f0242f44778651102a1ed438880c50ad7337c12a91e28a27145402585690a25152e03684af018a13760408cdf1a3512be0628f2488d3031474b41fd83fa152a04ac321069e025441b41fd80da14fc2bb8e0708d24da42e08913095e06fc346866f130620dc41e90bd0c96153c0fe44af8aee381c29f936906fa02042579125192a346a257cd311cee075c2b58ef688d319bc9b485c1095e244c23444af953a481ca5c44698102112e75e8cab1a350b66126802501fe0544096806d05b20314779444591e223e485e884910f61944089846904a50b6666a80811226346c783404988960122126c0ff02a2009416c812d049a11142258314895337144e582030ab9112e025866f09ba516c6dc806f11e223bc10588d11f023e4428b8f8926561ceca06444580920c560628f14809315fc40a88ef1f0201247c48f91009619bc28584dd00de22bc995868f022a1e0415e89330946242c30e893f088a166a126c0ff05b2012c337857f0a16244c2a587110aca112c25781bf08823a9c2b6844f03ba09ac4bc8321069e20dc41d90bd1f42002443b8317062a038c2a784330c9619340cd85cb01fa080c254824c8adb15fc02584411d4e0df403686330a8e258472e90b704564e4c8648874895f012c337857f1cca15b475384af007209ac4bc8321069e20dc7d0831508660d92257c55d040612bc918456d809619bc014857f153a081c8e488371076038c85e887702f252e49cb85c1279a00e2225c91309ba516c478844b248d15963378f4500ea36e46e28e7704064a4c75e454b8afe2ed440a42d98cde3bec03a8db91b8a080c2b2402582a204b416c854b015e122c07f80af18ee020403680250e26346c71b40258a7e4da42e085771c0e1a74346866f0afe205405788f111f231dc85e884910fe3e8443d94b91c0618d4012803903ba09ac1908c451c6e15ac6fd81bf0c96153c18d845d086616e22b5c5e305e23ada012d397004a080c9488dfa8a9702bc70942d982a204b42cb82350b2e0b6424281f10917031470b44859c4a02e478a42d981fe0b6438884850afe165c0f884dd00ea516c3468dfb11e223bc0bc88d11f22151c36585170d4e170424542d981fe12142bf881511f221ec47b906111e242f4337805d0a16165c0f884dd00ea22bc348868f18e231d46fd85c10b8605e45708e03035a187c927864d0dc21cf44a9885b12ee1ef480e94c305b20942242c0af1c49115671b81f11e8908d670981f11df505460968151046a3c0a012c32d004908d611a82b3818a3c8211ac18d1eb2012c2bf897906420d3c41b8f811f4223bc886859f0dae0aca0a8c12d015e38ca0a3cbdf0ace446c2a58960825b03fc0968485028e08d407f8d5d009635bc22a81511b06244c6b1856993a60e7c01c4455813611520a8cc3102a108d6025945b24d649e447982031d1e469c2b2820da8b623bc7c08f891f22510415e87810afe4b644798e8f11e242f4935820b041a012c337850b25f646a408a82dd046a472a2b2ce5325263a322aece6525263a9a295c36d052d13b63c087830a55051e07f812d090a13b403685971ade357469d8c310aba358c08681471b05157607f866f00da15746c18563915a2ac22aecc311e5d117e0768caf08bd15562e094b889db011ca2d88f31d1e469c27684910a262e6c2bb80b30aa347346fd45139cae48d478a44eda8b6011c4798e8f234e3bec91a8e52890b04b407f84851e0613b42898d7e804b06f4012454b8bf6080c96c9029246115262c892ff2119144e0368f410aee00d42898f591a520542289c7291a52012c29d91cd23c639d43a087e31006469c27d8ffb103a00e45a4863c89db35fca0e8f20890b04b4781848500da165c6948e3309de051c7a0448580da35fc7908f411f36207c7d08c451eb234a4797425189b20942096c57f01fe1214337807528b623c447788d11f023e44096809b0096272c7c480490cbe4cac101820d057a1e0427685019a8a4a4c22a412d81fe121409685010a2615240598d3a8a931c7c68380fe8a27165c28985279a76147e0868d828a27516c47888d10a2e15fc26e868f11e63a3c4778f9100ea19bc2cb80471856510496c8063029a054c16a87810b82142c499890b127e1ab40868c711bf6128c57086db249e380a280d45b0a261402269c0471856510403184d30a31144e38f87431ab914062cb8e13021a3c1a242c0ff025a0df428084851e050076922823d00391216025848502ce25cc2bf8d7f097e207446791a726ae) (q (ReplayFast.packedGroup 6 0xc5687391b8816b02d47a042b3809e3d02102c1d70676114200ac025002a081407f8df51be2362c90f945a840b50bc1d582b301fe120424282051c4a244c18a420585f6031403a866f040a244c6dc8dc51d2e48bc72b4205a8b601d42bf8dfb1c2e1c4c47b906111e23e8428586dd06a232c4a7b924f0c3200e470191e9040a52b2242c66f1a7635bc6dc807504061402240c5651c6d0ace1d58f591c6635fc0c682b287931c447d943ab84f603fc02383ab023719bca2d811b11e63a3c8d384a91c490eae1d5803304f603fc7198f41031a046c0c78f21003a1c4419b82d18d1a0b421d5c27b01fe3d64337811b1e8909461e48dde82a3013c7a241178106014408b4015804a05446f88251075600ec07f866f010609ec2cb86a11bea34dc086853f00a20bec6e8938900fe045c55885c1029a367c47888f9037e42f4424887b04a6192c32881130c3a00521d5c25101fe00940a88df128b6011c4798e8f234e1a84165c4391b3d094607f802502a237c41288ddf0b2e0e5a128c66f04f615fc2858597008e516c47888f711e6418474791a7023637846cb810d059609446e942cb9b961c4ca7b4251a72236a4104c6dd249d081613394d882a3054407f82050cde50bc7a04205840a50bc9e342058afe142c07f8597008e08142bb859d19e633dc7a28f4111e223bc479810d181242f47c88e8f12364b648d386a91cca50b475381ad05950816a1780470afe03fc2cb8cf319ee3d147a0810d24ce3c5460488f111de23cc47c891b217a3e44747887b0d564b648d38e65144250b44e280391d4e135c12894b9040a082427241518b2e03fc0a8866f013613bc02741518b2e09ec07f83970237059c4798e8f11de3e4447888d10092063c28b85190b8e0eaa012c0ff004a046c0a8820c88ff15d42f2853b261e148c34e800f001a11c68da893a860b217c9c9415182a201b4182857f1bbe362c2ba8bc9239a34dc6cf81551eba26ea182c595010615fc62b8ddf0aea17945e4853b239a4c3c69b85231b3e1a6434e8047001e469c314881d258e3e441828d8682a31ba431c806d0b2e371c0a886270b2242341058d8b03e611c497285190a2e1c4440e868d0d220f8c69b8547216e233493084c10c060ae21f1c15f095e46a2105c5950c4e42340b1804e82a3371c37486390b2e082c0a88d3703e2362a106c3e3041a046c01280ff1bea377c2ba8bc9239a34dc26a8d9e87c7083408d802501fe18e46fa8dc7096a06341498d372a623742106c0ff004a046c6e383e31b1608345e48dde841b189c2c9908d00da165c6fa8d371bbe043402385750bca14ec9878dd10a461a64106800f1aaa00e21f1c5971b160f262128df482370094131811a812b02544c1436b890a35ba182c3c925b10b5e3868fa10329098e1318579010201b4313859125ca23bc4b9871105ad098e131806d240215e4040828b81260b5a131c0ff04c642fc1458305016a031469d43058af202040368597009e31dc38d83d4851702d41f18dfa84c70c149008597051608d4131428b8166384a131c59713f9057e02591a702aa207c40e932311a2098a08dc02501fe0dac08d815f0901085601c83eb037a08520afc30502be4a8412c80c50921057e025857f0516496c90191a702aa207c40e8e8f137621245a488f30406168c11c847b03be189c951815f033911ee9008ea6860b480477d411b86d603fc08d847f097e031431c84b5052615e431390bf1a8a12e41828039078e06f42888b49108e22ec46785170b824a8c8f28d4d0f6a0394889930d0502091c23d45118afe4b5c4b985c111de4a8c7c08a9d1a9912e66dc8167040e23c425c8d4c897f03fc31c836b023611fc25a82930d1a06340368d630a8e42fc25f87111692233c9b68516897f15fc96b89730b8223bc9518f81153a3a5a25cc8d11da112d61498691009612e40b389731692207446791a726ae145c257c153047a144223fc18d1de642fc7298141018a35720a0c18d0096469c25a82ac8237189c78390bf041639dc2388711060a11fc6c185470282046c257447f809615fc8d38469097e20720a0c039078e06f40a0847e88e315fc96b897328be31bc477411b805221942e7803902362dba234c04b003a469c4c8826310390a4e149945e8417012c6dc816700de082c47888ef11a23e047c885170a323e24995868f057a24cc7f486ac884b0434027436b81fe165c1b5847108d212040868425015e4a82248d2011e2908366268821041912069008f4488e3165c1b58471072e38dc69d83ad09150e5e0f8839688e302d41f190bf1bf511a69008e24884b48042cb8f451e2a302409243e3808e469c40f884911a2145c2e094af254600e43d78e02872f147c027436b9c263c1c900810d009e3bea106c71305b640720a8c4b902cd0126023857f02ce01bc61588f111de05544688f910a2e1464296876923a900960a8802501fe37c46e380491bbe0f8c1cb8dd1041a03fa187d12f084a3722106cdc71be2083469b857f061e36c462b806d06cf11c40178c350e3e14fc22d851d084a0dac1b394b4884b164438486b70d661fc4a5a43f582f203b40ec906e861f09ac025850b035a2a741038441239220dc1fa8d9f01c621fc927830f09010f8e07f8df1072e37446fa8dc7041a34dc17f804b0afe03cc90d839f063e00e47c088ef102a) (ReplayFast.packedGroup 6 0xe9c0b380470afe3e6c16d9339103a33343398f9104da09a449189090a5d06c60d880e504d610dc405886120f512060648480897b20dc46e88f12aaa25ca240c3b90902165c25e914b11b2209c0278e8d1c06310474b44bd82fa390a240c57f0a1612048a585c901ca442c46791351efe3492240c23302fa165c72b804f1bf6394c2408284877303241dc84b98186358a25ac17d1cad0ee62cb804f0772030c69d43b981860ee2257c18d0096142c4c188371072234400488df0a2e1464135826f1056197a254c17d1ce90ee66bf817d07711296721914b1d71128e7538437032e40dc7a286d708c10656103843703560652248c9911306145c28c88391f021da474788df11de0a7497d417da17e05f2245c0c30913021c012448583a2461a240c713274a0b6c0cc43b993060ee441b92ed1a7d0ee6135804b0a16260c04a883710721b7c37088d10012237c8a5851707724cac60a886c87cb233c8a543e1867207bc33543a1865a00e212dc61904e505f604380150186021c00a80c907420f940be8087002a0f842408d630b222ed44b98711216e2f7c3f3825b1125120611986e9055625cc388804b01f6078c01889ad0a92145c28c868d18de207487192fb01d60b4c1479047216d0aae47888ef055623447c08f910332145c28c8f890cbe171c58443e187420f940be86e9010e00546bf8f2107c242021d0c3e5246a0e82237d41d1df50e86049817d010e0e8400a43e581f605f4043801507ca25cc228c711216e1f9c12d84f10a062584221911d0ace180c577878c87cb021c00a80b107ca05f43748e171a764204388874287cb021c00a80b1246a38921f1ce171a763e6c70943e18e220e865ef835b8fce159c550896082bf16440af417d810e0054061835b02fa360a1adc087002a03240438015018648d40be85971ade358c027818d1a7505f60438015246a05f4058835a86f706e41bd435b810e00540f1823300620e7406480470a163c8478a8cdd19b2385c1ad89730e222d2440e88cf26ae438c03185170a32038c169841f0b8e1a343668ecd07410e76389933911de23cc7c08e8f1fae3e6c71281991c6505f691a8087002a165c7a28f5902fa38dc05e804e82fb078c018817d01923c920bec57f02ea34bc695850b2102264438885170a32170485881290c220e7475e80e30bf631bc32292d9103a23747cd870d249e05f43ce8488874b165c1288df506af37440c68d8a814f480405343158b2651da168c04702aa0c548d340a7a79200cc2bc8639014e0cdc059889b252a4edc0d280ff00720b441d283571cca480c75343a59b0635346a2921b086e081c0728ab286af0bd413d8049003a1a341f242d186fa09ec69d8e251bf6011c0aa82ad26461c4416840a78b2e029c151c09b01bd029e13d80ff014e385c69d8e251c6e046e389818e814f014c2cb895080a7165c02793c9007235bc0a8805306a2011c60488a3113e3a3c75391a7235a496a029c03909b2165c01c8151181253d200ac02501fe0054029811b05960d5c17d86a10a7e04bc2cb80dd0afe029a125c3431599029e02882eb0d4214fc17d802d0cde01b421c80a715fe19c40a6857d074a1c44a1d8815054623e4101824a814f1a8429f82fb005a01b4175805115fe060c1d2943b014e0a8a1abc2cb01fe046c012801500a6516c1f0871f06ae23bc7c8865f0d4e0bec7d943e186ae026c23743579b161f746ef42cb804a0054029835701fe046c13d83e11a6e1a84025945b11e63a3c16543e19a6e1ba42288dde86af03fc08d835728b50eae350943e86af009400a80531b1623cc74788ef1f2203fc08d8025002a014c374827b00da0d5c69b8c57008e51048d384510d4e367c6ef908b006e30d21abc8f31d1e03fc012801500a60d5c3508d37008e0b2e8d382ca86af009400a80530b2e013c6ef41318092145c00e876907c5046e012801500a637c205ad0b70746227203ac7110261014ea1780ff00a602d413d807502350be62fd82058c66446a03ac2fb009615fc93389cb1b8a23bc1018f811f223e2432f83490d4e03140bb820505f201d49e842f99306395a102d291040a52542af85671fd61c3a0bbc9831d2d046e025809b0236121205ac06d285e02d20afc6310dca09ca05acd290b2202d46bf82fb0e361f9c72e8bdf289a1dc41ab40b580963d0469486e904f601240af818f003a39d4388868d069a26b43f38bdf0a2e0be46c385c1103a0f842ee4053a85e0eac07f806d016a19bc374827b1c4a01d4a2d8dfb11e242f42288d3b05f605dc01c8053091505de0f783db040a52b481585551c05014e17d945b11f221ec4778f9111e242f403a8dfb18ee31d4638866f0afe142c0e284d709b2080c129814d026a151c84d84e1007e014c02a806f0a5a05dc701924f0c3e52e433f864d0f6e128a0bbc1d7292a05dc59884bd08191146a2d88f31d1e23bc7c888f111a219bc02384d30a2e510428c80630b8e214a1d5d42f01fe02d405980af0b2a19bc2bf8597009e3c540498d6f008e516c47888ef11e642f47c88e8f0a5e469c3538e65075600e44118a210b82155c2ac94b90e123a9c05592908757011ca2d88f31d1e469c2bf88ef1f2214bc29688f910f623c46798cf70cde142c19184d9272e080c2ae90cb217a493ca5c90c30cfe1b842d68765094902d6719942f0169))) (q (ReplayFast.packedGroup 6 0x2440ef862d0af2196c3e7833f276a488a0cac1570122077c3514177856638ca0abc157010e030c00a415782ae05dc13d8087002a02c40648e331e4235fca1784911e81055e04380150186021c0ab80c90595055e04382cb02ae08cc158859703d202c40908d3b073a42ac71b415782ee07a40c38233056209ec0be815704de337478a8cd91ac6452c04f819484df061c025816504de012c0b28f45130620e446f82f92655055e1198e651a8a395c0c690ab02ad03e607c800885a31f8c75b42b1a85e05de0bb8087002a02c406182b11c2634ec04380150192385c0e58e36856305dc0438015018602c469d8177010e005424080c9016203ec70b82db08a24e920bbc08702ee0052155cb490515055e2bf81571ced05de064817684df452c0cac28b119d05de0bb809103a2012c0ca826f0cd60c7c1558ef301e63c92155c2330122061c02581651e0e3e6c40e828b9f023e4409e426f832a05f42bf826f1e2a395c79085c922960e9c96b428780c60a1c079426f832a05dc119809b073a3c1c1428f44832b12e40bb804b02ca030c6c14177a15602420abc2ab22960e9c2cf411b8b2a17c483a86a115aa14a2053c6af0dc61a2a048c26f032a05dc02e8157014e055c08d80910af203ec0408cab051509be2448195819202420bbc091023603146a640918122046c74b41318bf6498208dc1770466055c2bc8087004a00cc098826f0166031408d81951a760b4435090fe832b480c0ca426f826205dc1198087004a00cc04881570af205f472b8c4f0d42065429485c105a104c60ab81770466021c01280fb0af2020413780b3018a04c463b80a705171c7c1ea41318af208cc0438025018a226c0d293c9153a081c41b88390e1a23447478039267a08cc043802504f618e40be8e651a8a029c374813084df02442cb812102ee08cc04380250b2e026c54e88391f02237c477865f0d4e037c4b982fb079105de0ab920101fe05dc0ab81eb018602442bc827b113602c46b18f151c2e0ab463d85c1074e145a0bbc0ff019205dc0728157018602446b18ef31e2a09ac4e0913482ef032404884b48243254470b4091812248040ab411b8562055a048c15702424f2413d8091023603fc31c817d007209bc0bb8e431d4e380c0a08469009109be048812102ae017408d806d06fa15e40408597009e0a2c053417784f6011c07f850b02ee03940aa82d1234e112440f881d1d1e38940048f9111e64c8c2e6826f11d105de13d817d077102460ab809102ee2f246a6417782ae04849e4809106fa15e40be80811a9a390c75380390fba380c0c68ebd08c21b5c0bb834f064612bc41b8005290502460ab80911792065628a92a08243046c244409186fa165c048804f278d02460ab811b0242065424493c901ca01b407f8c771c4a34ec01c84370646151c0488b1f097d024631393c90af2020483a846102be405c1e2865701222eaa0cac12106fa05f46fd817d0b2e1292090c11b01fe2a7441b8fa10e1a055c0438025279200e419181948237055c08d81210a2a11ea090c11b01f6055c0f580c306fa15e42cb8d4d1d4e32ac0278e03031a3af40909075283a1244744411b82ae480408d42b18a2a05f492d411b82ae07ac2bc808108de00cc9e480b10b9e00e418f811b1c4a260c7bd84a282370ac40ab81eb08de02c42bc827b01ca030c25484b7023612fe2578e36896f03ec2578c7720ea0482237c0b10562039406184b71ade11bc71244b789522cac2488e12895312bc69d42b1818605f4158827b016235141dcc3b91cc90ac61be817d0b2e0ac4252c04f1cc90ac60be8dfb018605f46a2941d1ca5055e0438015018603240ab426d901e153c9ce415783d23ae40ab81e9095203946bf8f21165650bc781415782ae3d040f4c087002a03240f4826d02ae021c00a82b1285e3c52158c2b1285e3a9a158d42f056202c471244938cde124a189c66f01fd07a61368157010e00541898f151d2e07a40588e1683d33bcc02584a5007207a4335831f19b603cc26e8f24894b06cc072817d089e0f1c29d93690b8217ac08883eb108e2c6c7c8825d089721e49954313810e0054189844b0162380a225c313010e005413680c3089612060588e12889703941358b27016234ea189c15706263a9c0258165010203ec225431384da0ac6072804b0afe142c4c188370e1a493c84c8313001109b6043801504da05f40588dfa84db055c025817d04da059472b426d81f605f40408e65192a346c73b4211870e4bea0abc08702ae005209ed2311f12197c99584b7057a04f410892b310d5055e064815684d309ec248415782ae05f42cb8e751d72013c79080e5095e38ca0abc0c904d209ec119817d0afe165c285826d008e066402784812296233c46c8f91104e4b64a20806100c61e0c09b815705760e9c70181b3056112062cb804f1cae0ee62488dfa874f233c7c89441008e23644138063057601842bf92d9026e26445a492b48563452c46a8fa71f82233c7bf85c90c3e039475689d5221642643278111270a1e743b393fa84db09a40be857f0b2e013c1368e971c86129470185c9031a4b5c1588ebc84db187c136914b0b9203940d989d5119e235401c8f7f1f823e9c0f4833b213204449be864e84db05f40618d4484d303242408eb90772011c24084a90466142c0728f211e06) (q (ReplayFast.packedGroup 6 0x22c59a88f1105a3a3c4148f91260220343b4829d1f3104260a4815700260424106848703e60e0c1c68f8910723a3c7cc8d5c841b042424a801282130524009919f065e20b42438e8f0211052619280130292083428a8597090e08d2106c32f090e467c59a88f12602170428a859702ee516c32080fe8293004c0a485150b2e2d3411a41f38afe25cc4778f811f223e2432f8353057d05260ab857f00260cbca468487101a1c4434680fb0a2a165c22a944d216e4984466830105de1304a3441098b2e013c1f140138212004c011c0531ba1004e08480231e4a04240f980130292083407f85611e41083629d8d631e4208341548e56841b011c2bf81c925b625d4414882d0e223e4474785c480270424779814903e60424011820d01fe14f401780530afe3c8494381c30cde20bc96f88771f4e1c44606801304a64c4412642538d32337c66d82590c2e18340a685ff04a641c4268880484b31a6466f8cdb0bb61474838856a849b08041a38af68027337c29e802f19b64e24a2686cb0b820bbca5c86510d6a3a5c3da8689100a1fec00984c310bd08360a481f3021202dc7908e170ede098a0f9c1091de607cc0a48109041a03fc7d68d6324ba395a106c14903e60424a14850b1f5a358c72b8e97008e09dc99241f3979205220e5c8b11f2239820a4cf15021305240e5847700463d140a481cb08ee05240e5802322ca04245e48d82821348fc0f98c0d0afe467c7ac832f01fe50e4388866f038634c4036853f005e20bc43b88291f02014c73b82d9130638dc0288109255a164c1a08b7f06020bbc594830683e7467c4148f81016e260c71b41cb8292008c0ab8f06832b19bc0e192de82af15fc52c414982920244012802300a604c4389942b029702dc69b41498122009401180530292055c12c8df48293014c0a48d8d039634ca0a4c04b02ca04c60298df48047008c0ca813102963c540298e2503e603fc0a48efb0a8e223c7328e5d21e21f2c3e781f7042907ce05b81488297008c0ca8131029607cc7898e15016e03fc943866f105e3e9c72e90f10f6a523c74841f382620654011814b1c4a07cc2cb82b283e702dc07f866f1df6467c72e90f1105e1ed46698ea682973c540a4c20d1df504261698391277201fa011c1950262008c5e480530b2e038407d853b0aea1794291800b261e1a6434e8bc9061618a447a81a5011220b474783e30b2a44f41b783712502185a011c1950262014c07d80231e4204240178cdf1c2e30d40418595016e052407f8e57029633b474b855712320192084c0530afe358c02383dd0211008e098819501f614ec029857f049a00bc184919f065e20c4417906110ee0c4407f81f31c6634a40418595029230d473a81bb029633b40fc855700461c443c680ab12c107ce2bf83090622014c07f81c30cde0cbc01780fb0b2e07cc06e431181f614ec05b8c7703d10c2601780fb0a763c0c7098cd5016e01440a48c3501fe394c337847327190936098819500a6165c126830922ca0384187c0fb1a7630c44be43098612158407f430981f6384c66a897c849b3c0c8b28d7e83e705240a581f90499008e028806d0b2e008c03f814d030605bc8fb8311040609241a08ad7070a2baa0cac13100a63744012805302ae371c029857f1a6e362c7cd821f213a20720abc0b71b1504c609881f31792065478a8bc902ae3bea17cc0531bbd0b2e3e787d0841b45946b741f383e6065479081571e0507ce0f981950262083478a42ab8e161c243f686af061d098e13192d51d2d083666d802f19be30d404d80530afe165c10687e71cae063441492da84c74b6c5728e5707ea00e2106c2a901b907ce0ca81570262065477d81f3184203fa0f9c0fb02fe14fc56c81e982fe22da0cac131004a03ec0298ddf005e315c2c890b70fce05fc61a871b0a0613c438587071f2a2bba0c6c04b1f023e440508411246105f62ab862f1d6e381a0abd155233d04c62cb80530136036a081c387229d02460298dc680f744bc30b405382ae014c03d8033066e4edc048407b80a60324244405380a6165c03d81950241014e0ab809103be014c01485cf063e030c07f80af020601ec09893c9007238dc26c83510e26324a098c0870419014e0ca810302ae165c098817d01fe014c06f417d82ae15e404881df032a040c03d862d0afe02c432b85c11c4a38dc38992d6826306540818087026202c4106410382ae024431680810af205f42ca82730dc61b940ef8597009e06541848cf9020505f60c6819500f6055c04881df02fa15e49e4862d0cb6488c07184b71c4905f60be8dfa831b055c0c680c304c506360ab818d0162098a0c6c195026301ec0ab809103be18b42bc8f931c4a44cc1f1407b82ae15e404881df055607a4316807b189e3c5409888cf03e63e042c8921b1e4904c67c9851680f7055c15593c9007202440ef81e9018603fc04d817d02620ddc0c681bd13060d3c41c8b0711be01ec23c418d831a39da098c157130620e446f813126550aae24581e98136055c04881df0c5a061c2bc8597032a07a413d80df04660b2c78a8d6305560ab2165c19503d20b2c13d857f05f212447a2871309b6439217cc27b092202440ab8cf9084d0aae32b85c10a2e0aac46742cb831a360c618815701220ac6184826f83be18b42bc86570bb2179c22e41e982ae) (ReplayFast.packedGroup 6 0x377a03ac20d002600ec350853b0cce14942ed85eb0ab2155c2a9809f002641d404f805301f6315c3ab87ed00ea047a142c54703d10a0610680531ba2014c07f8d3702fe151c4c1883911be112a106c0531b16027c07f801300a6165c140820d1bbd0a0607d907500761a8429d86670a4a315c897855702971fb489840fd8bda3f0a04fc0531bea03fc0a580bd013e014c6c58053002623ac6ef804b06fa09ec28580cf1a6e06bc15692fb23522d2420f88cf0a2e146425e87691d9a002407180fd1b3e00dc46b409f81fe052c05e80531b16014c6f8827d1bbe3154628801306fa03fc13d80cf013e34da13ecb6d0025052e07f814b00a60d5a0c9c8eb0025052e0298dd102961c4c2bf897311e223dc47789491f224b642fd8593043e064a12ed2ed106d094e007932e83271b741a88cb10dfa18643ea866c82d3233493082030bf6303c91840919b063c944528f44804b03a41b540219c2e02dc6b1401f832648c2009c01f00a6371c009801f004a0084048805302d2014c02380bd1b160a4c0d782868123024400f80250026014c0b4d0f91be902460b480210026007c012804705f206bc29d8061029a2b64394850510061f8c04841af903a3a3c5a48ba082d3004c00f802500a602f46c540918a760df4247806100c60534169861723c23542010c01f004a004c02980cf1a6d007e009837d0afe165c00f80e902d206bc02382ad0396022404892870042166402488d10486145c28c871500c2252c40e88c51f223db49b941cb8afe20a44168f911d1e234c9b98f9926ae145c28c82bb083e19e43b48886835f05a4009801f114a35720b4c01f0afe142c0488561035e011c21d81690b3249742968b3511a2145c28c91290d220a04152881c835f02449d180130b2e007c0748b3511e225cc388823306fa0fa413e8396812303fc00f83bf0025007e00f80911df606bc2b0925d1e063eb47294159808e15fc414882d166a3e4474788f126e64b6403080630b3e04dc0ac82bb05c24ad4442810906f24a720d7c013003e024477d81cb035e357417f8f0304a6303472942538386012c119806d0afe3fc46c991b110521c441018f91050906be00f80131aba02e470940f38e3e09f2048c01f01e606bc009837d091e03fc12980910afe004c1be825d1e064b5496d8e8d21b2394a12ec04b0a1620a459a8f91022a4dcc3c08c9684a7033c6ae41cb979235720d7c01301fe007c05e8e1281e7007c77d405b817a03fa00fc1cb00b60ca40d780130396007c12e82530afe50e4388808b10523e047c4834900260a841488263009603cc6c1429185fe15fca1c8711011620a47c0923104063e44150804b050b30dc868853b2a4a513434c84430c1a1f8c8974253811620a47c08f89069220c440882a104a630a444e917f1b01094e04588291f0248c41018f8906920a84142871f194e094a142d4011eb109760e581af002603fc067808b10523e047c483490542012c0798d8304b31c7c131424da1661c220d7c1cb035e016e420832900b508d62bf850b156a2cd4044863f116a1bb43758f8920524dca0d7c0130396007c7a0804b0afe35bc06780ff250e20a47c881ae839708d40e582c90e224e8c023857f0c49072e11a801f049a004c0e58233054215fc12c81c30cde4b7c388825d04fb0db4131c549113909762cb80b90a4d09662cb80130466043405c82a11852058c6c0424d8026007c11a81cb0afe38cc0e192870cde20c486092df049a34ec2bf81c30cde4b7c38882350a76004c15082ff2a4a02d471b42538b2200bc61a853b0555093613583291022220c1be94570852188c9bc8d3b18ea187430d835905fe35443468c0d0a1a49641488dfb08260f2c47282e68397072c07f4235803e08d42b08f40846b004c19480ff046a011c1be857f01164164a468831105220b416a88111f223a3c9b992d900c204dc9bc92b4846b033c05e8d38803f0ca400f417b9e8a0434712401f803e004c029859702f62f2411a809b01b108d629d85750bca148c006800f261e1a745e4808b00da15fc185824d08e208d2126c82d1d1e20a47c880470e9508d62cb852682f7022c4148f91003e03fc009857f02f6012c4208d6f035f151c17f8729289a3ecc34186a70eee454c299417b811620b474788291f22007c07f801306fa15fca46817b008e497482c937325b2018416a85fb029a054c0d786e9256906be2cb8e25021a418c733417b86fa0daa09ec1631ae1007e00f80130a7605ea00fc01f0466014c11a8d6f16be016e025857f0a16022ca46882916923e047c881150cbe1e0402d813d035e4c9211ac0cf002505ee1be848f261e179434e8699061618a447a825d0c2d007e11a801e8123011c2bf930f0bca14ec34e8699061618a447a81a502f6022200fc013019e024469d80470e221414634947f173e1f14712930f0bca14ec34c801f0c42185a048c57f0a1625cca46809111e223cc02393a512ea3a3c712827d00c215d407c8550846b02f400941cb817a02460678d3a8027024400980228213142c0e540138026024428a80530b2e04841ee8486812308d40848090846b004c08483ad046a014c2cb8d37050a083211ac2350e220eb408480250026014c2cb8df5041a26b43aa8516846b0eb4009810900a6420469b8013021200942bf875525ad08360278d8a8293))))) (q (q (q (ReplayFast.packedGroup 6 0x307c2cb837d091e043409e402581ce0df400a8013004a06d407480bd034a03fc1b180910b320cd40264049802609ec4798e8f0092073e1219356836b0054009827b03960222012c025003a35fa012c0e706fa142c01280470336059c037881311f1066e00a857f0432004c13d8561033218fc3228517119e23647c88109104e4b649b98f9926ae04dc15d92b4804b00940734169852600e2012c0150ac203fc1be80bd0049039e00a857f01ce05a415581a503e63c4c7118f270662071c0e081b5120e398c07f8ea51e8603b410b916f02ea073c2c88df9033507ce0b4801501ce07cc155c1691e820054155857f011220a47c893730d4e25d40b4928f01fe0acc712916b1e890ace2bf8f9125b217ec38981091dbe3852155c28702d305a407380150b2e05dc0e6803882a7165c0a941698b2e05dc00e85970432054e0278d3a81cf05a40738f4102a60052152c101044d0a767a0801503923992073c1690b2e039c0bb8293802a069400e80130afe15840db824b01fe0c7c7e588d9104e0da46a6829182ea4ada073c59702ee00542cb8681009e37ea037c047002a01bc3c080e684974c04322885882d305a47a08015049603fc4ba859702423894389906502a10a1e00e8d6e8497158400a4169802a004ca2285c102d203fc7e38597049605da13ac015011220b47478975002609ec0238063071a072a125c015003a1a046a282198afe005404488291f2213b459a88f1105a234c7479193288a011c5ed884283070c946a041698b2e15840bb41578a8e223a097d14f1fe1045e1ed81e525f101fe0bf86148047006c35a401d803a008c010c5af002500760118015004202e4074801305e603ec029807f022e007204fd539213501fe00a8021017201741be802500fe2ad459a808d063e005401080b901d2008c00982f300a6426c00c93952761008e010801305e62adc00a8021017203a41be807f00ba014c012809f10a9008603f8013002a165c01081570eda008c0d2812f1e2a048455a848711a20c7c7e58c5e825f04bc03f4157804203ec00a80130046055c72b8cdf04ee071c0dd8039043203fa0abc01300421db401180fb002a014c0c18cf91cca0b9413b81c7043200e2011c02100fe004c02e801504f615fc3b6824b02ae3c52010c01300461a8421c807f002a00840b4809101fe02dc22682508043004c01186a105f614fc02e80150afe395c79092db10523e44a2694cf0e221a9c6c980ff02fe008467d861484a337ec0e48e32804701fc02e8015002609ec2bf80231e2a00740ab4023802601fc00a824b0306008c790424b802a165c4ba830d0e2604820b4c16900fd07ce0e1811f823e03fa0b4c05d002a004c13d857f02af1c4c36e832506a202344189061129220441ca84190df61bf4098d2c925a60b8c442412f82ae005208bc1170466070401c833501de09d49ca409f819e0b92048c1c3037639d200ec01d1e8101fe009807f013e00541be805d012204bc2d78e76825f01fc04f801506fa01740488131002a01fc1be805d0122004c179857f019e03fc6c9871108f9027e04f807f00260bcc350853f025d045e06780fe813f005403f80b901f603a467c80b480ff0054009807f013e05a404f81171e49008e0e481c3036e073472b80ff00463a5a0c7c6a105f641341254117802a452404f81171c6d05a60b4876d1eb105a60e481c3036e073473b80ff00463af208bc07f022e04c65e48f58822f01fc00980150afe1a8417d8117016e39dc07f94dd1b25027e03f8453002501fe04f81311e8a01fc0b48e2480ff004c17580fb05f600b403f40ef99f20b940d480ef1d4d04c604f8015031e121c0f98f2518be004c83a8cdf002a0c3407d825101fe04c472b827704330864140c2fb005a151c0bf902d25ea015427a83d31659094666f91b303763a5c0778e5683e70054243801305f609ec0f9871107063e2441b883911a2237c28c865f0d1a54fa0c7c5970242060e00982fb02821c4400a83252a7905069d78014803b07340e181c9036e00e407f8e65003a3a9a04fc09f1e823c5400a80530afe0504712914902a7070c0e481b701fe399486c8ea6828302dc07f926711e22cd45c693ce823f07340e481b718ba396a04fc0150b2e013c08f8f211c2e027ca8e80fe823f0054009827b023e121c0f983831f1220dc46885190d1a050208fc597009e005407d817708aa31dc2b0811e82830054243801305f609ec0f9871107063e2441c88df2a8104c64808012813f005418680131e42370434081cd1d2e395c011c039003b05c495b4015802600544758053013e04c46ef81830096005431c8023002609ec0298d37009205040d7818f003a01841d38153047a145c91887690a1d027e00981310306014c04f82f31bbe09443888b49289a233c134c68d0a3109460c1921f12e5027e04f80230466014c1d24131813e04c20c9c7c50ca9060e1288193002901fe028854700fe060c3138593211a47cc8e8943a84a3027c011823300a6165c1288d8a813f00540c9809e841b026c06e409f813e05a400a420b86da164438f82eb05ea52f427984e7052e0c1a077c0ef28f20bc4a6a409f802a008c119806d00a6165c6c5820b1bbd005601182330029008e011809f21f203fa08fc28501fd01d613480128047008c03a820d0502004c13d80530922) (ReplayFast.packedGroup 6 0xdcc385405380a63cc208dc4cf09961c2a029d4c500a637aa084c109173a2f845f3845917dd04262688be31739040e11087f1088503f6197826b069e3e1203bc08b20b25234414838700ed017e169805e81f321cc438870d1f024bc2077c2d32a75039e33782071239036e10e812c80eb09ac21b832703620394136406f84060d241264053837236b2024c4010769007616d89791f0e007441c402580a20bec01682eb2875008642f943a803b220402f4015a4761462009c013004a15fc00e80150042039c04480db0b3a05cc07f805301160cac024405380ea15fc00e80150042039c04480db0b3a05cc07f808b0b3e03bc388831f00a6011c0098025007609ec2858d271a4639d47908e4109f21a8417a8c97297a0abc1a4826701f24c7a010c021002600944758013004a1a84037805321d23c82037c06f00a6009400986a101fa040c38988eb1eb101be07d8053003a009400a801302361a84037925d01fe040c38881090112022c0d281c704ee0c7c01c811f09f251bc17a83af28ce0db4a8f89051c65040e00a801d008e004c012803b0afe142c9d289750b3e523416988f111e60c7c1578e8f04ce040a08fd4291e41046e00a814122e604263888013004a1a8400e80470afe0422037c8eb1ce9014e00a801d0afe4a3c07f805300de039c06d92db25aa167c2ce82351cee045686c8ebc80df045400a806f039a15fc94780ff004a01240094115802a01bc0e4857f251e03fc08a80bd1bf5045600a806f0392395c00a806f0392014c07ec1410e2639da037c01d0afe00540238025002602244ba8829105a1c447c88e8f26e6018c35382d30755014e029801d0afe039c06d859f0e22051a029c053004300840124049809200e2029c01d0afe0054023802500261a8402981c925b625d4414882d0e2203f2029c013004a1a8400a801d008e15fc029871100de0224084c829105a03f67c88e8f185e4dca037c57f002a4a3c07f81b72156390a029c053003a15fc00a928f01fe18e41be8109017a0942029c0150afe25d4a4681c9124d007608a801c809305d407e401d80ea012400e804b00de00540298ca9023625cc38881a30091014e08d801d00a635fa08dc8ef1f02012400e89831ac5045613e80248093009413e804880eb004c47580248093012459a88f10026009401d801d01f604542ba8074822b00746bf857f00922cd4478859d003a19bc07f8d6326720c3c6c140759a7630c46b180832672046c6c140538afe167400e866f01fe358c99c84fd216e360a026c1b71a99012600e801522e6358a012c049002a013401280530afe01d407380890116036c2ce817301fe4ec404982ca820703e403040ef871a0e0c7cc89a91f11039e023801304f615fc2858829105a2cd47c08f91022a3a3c4788f8909da018c2cf8387192d036e00a808b008e004c13d857f0a1623bc4798f811f22045474784ed1c6901d6024804d008e0094009827b0afe01d4414882d166a3e4474788f125b24dcc03180610b3e17ec35382d3029a389406d837d02b23a1407f40db99f2389438880fb0b2e048499c81510b2a41d414786110d3e17642da901680eb012400a805301164ec403a804d002a022c18f80890092009400980530afe3894073881d1f224dcc35380db07b6238c0498e2501f6165c07f817b01de1b8c73f40e780920694026801300a60da406dc0bd05c901d600a808b0092014c5c64049802a012404d80e901b60126026801500ea01242cc83bf01fd012600a8049166a32a404540758092013400a859701ce2cd403a808a81cf0054009827b0afe207c46e85991f324d5c96c9373026e107c15d80e70072072c17093270a6e2232073c57f002a23c42cf881f1f32004c13d838d029101d601c83310241012600a804d00ea03a40738049009a0054009802501d2546405e859701fe109492e8e7680930054074804d0092039e468859900b5012600a802501d201341be81b5034a004c13d82ad0e2215fc28b85c10092059c70e8e7f0d4e4dcc05e88e101fe209c0e74049809a0df40da801501d2009431c804900b501d600a8025009a004c13d859702420b3c0a4838d04ea3e640d287cf103e4dec32c404d809a0a1a037cd8302ca358a026c015009a026c074801d00de358a026c015003a165c0a9837d01d2123c02680bd0a4d013600a80e906da01341ec871104c5013600a801301d20cac1058038804b0094073804d1e8201d400a809b01d23c82037cb4d002901360738025002a004c2bf928f00de06940db8103023e0cd40268369103a06bc145411f804a036e04d801d00a6165c06d404d804a039c037804d0539040e00a802501ce01bc026857f251e047a037c015011225d4084810327c101362bf80150096142c186824b009a3e0408a8f890afe0054947801304f601bc0cc83830335039e012809b003a00540738d6d01d2005400e8b4d1ac1039e012801d1ade026c00a80e90afe0054186824b039a1a0400e81690305013646788ef0a2e19140b34025804a3d0400a804d004a039c1be80130afe4a3c07f8109039a06dc0e4813d1c3637fc1488df6827b0054073857f251e016a084c015008e004c13d857f011225d4414882d1f223a3c96c937300c6018415d841f026e0b84442893906f217f439c861b02121ab2026c02501ce007469c80bd003a)) (q (ReplayFast.packedGroup 6 0xfec17e911883a703640d981e9002606d47a888eb0026456477e41cd843607520e5c835291d067629d8eb70a4103660e780d90333004c6ba418f8c72350c0e48d3c82ff35740b9c6dd058504c6103806481b3047c09880d882e30e7c7604131891e05cc0988597166504c609880b31bcd04c605e80ff062605fc943882f1f4e20b442581c30b024b7c38880131a1e00e45b68efd02623abc3d7948f1cda1ed412a817082632db477e803906664a1c4188811010e18e49758433026105fe943882f1f4e070c2c092df0e22004c27d817f1d5e4eaca47417f96da3bf4943882f10ee20c440895590dba44349758349086607f47368f8d0406164c3198d1282e705cc0bf80ff002614ec7158de7008250bc3b58efd1cda480c2b48eae82ff004c0648de682e705fc0b9928682ff03fc15480131cda4b6c0b9c8291f02004c63e8e2a81b3059406c836d091e09620b8c34d1d6e10e206cc11f01b205960098f5081b3036424787230a0a51fc29d88030fd21f840b2869900fa05b494082ed0d6630da0b2c7230a0a200c3f087e90a7651fc93886cb02da1abc03d40d982ca165c06c41658192059407f8dc503d105962478165002605bc758416582e2274c0098f510aee343c0b28e6c82e303fc2498f5102df343c79741659966178c2fb845c826308a4098415b8ede4e8a078c19f033a10fc078824c828b23ec5cb4141866237b2098c6332845045e06d8bc900ff030c08b807f0369045e08b807f83e6036c29f813100fe05840a082fb0d4241fc703816f0aa64f5c140414182b6004c06d8131018601fc3888fb10332074c1548141011a20c477e8811016e004c0a28c451c59056e05b807f02b638a40a7871b1e95056e06d853f026200bc03f816102fe2b640ad82fb205a1a84140801909d208845e5901882b702dc717815b02e220a47c08fd703323d5a0adc2a901b504c605b81f3018604c40a4c1b51bd904c606d807f0e22058409881990a7a05fc56c930300262f24192802f02b60bec81686a1029200fc02a94cf0d6a424c3ff866104ca069404688291f023d447cf8e2a82b7004c77e81451c5504c606d8087031e056a06dc13101b6073a098c0db1e3d03be0e68e2081b7036c07780c3036903be0618ded01b702dc06d827b00fe1c4402e8165033203bc0098e2d0b0245d41a583250dba45cc1a888a1128a1bf441883950832204409840ef81de059671781990186053c0b940db80fe024c06d80c3036a036c08bc0c31bd9036e02780db00fe056c38d811682b701fc38d815a822f004c7d8808b10523e040b281ed09fa38ac7a88117182505960098fb101163bf4416884b10523e0432081570b82072c7158f5100723e7c1e381c72951056e061816502b6022a0b2c1651bd9036e06180b701b507360a78f3c81b707340da80da839b073406d81e9802638aa0e6c0db01df01fc009871b01dd072e0098e6c836b004c6f340db8186036a0b2c32f1e01036e79f8ded03e20664320817f260616dc2e081b502ca1a348878bb121b2036c7b9416580fe151c0bf93030f12058401682fb029240b402a86410b6e533c99d86b50ef617e406d83d721262a2c0b241b59c5e3d24780820b1ead066638d807e82e3467c0448eff039239420a2c32f2865047e0098f3a822f080c80c40db82fe40b400b811680ff030c08f81cf023e01fc64c80131bce004c05b8e2b01b603be0a78f5081b7343c29e81e880ff036c08f807f1932004c6f380131e76004c05b8e6d1e9a343c71582cb0a8e19040f480390b823d4419881c70e7e1c4c0778fae80ff18e406d817f0a8e2b6403f874702fe151c320816903950486574906a81b7303406d817103ca13f41328221043a51fc0a281210502217c2a3868281b70aa406d811f0026055c7a640db81b605c40cc80b70b221f9c10b82188333151c11a40db8c72047c01580db01f6151c32081cd0bde06d43418fb910be13c40cc411f8186047a126c2f722f506d62a38805036a217c0a4424b85f624820e9c21b02fe074a11ad02d05f654e208fcf1f016e047c6f68f57029e38ba0adcf5710523e047178fd71e91047e05b85910a92056c64c87e71ea625741a2811e82b741940ad418d8b0e06320ffc567079d056e855815b01ee18e40ff80b70b221f9c10cc35b023e04f408d901882b739cc31c854902b6336c142415b869a15242c8817f016e1f9c0ad84fd03ca40640a281210442361c08f415ba1b205fc119805d00a63cc41a1821702b60cc44ec421784c242ea0adcaf71536056c33a412187be0482105c32f0761029641f80a483e73c7c0e7c0131e3507362048ad9164251fa0e5c6150b6e2d6c0da910f057106e60bc86e6836b201426187fa8367004c7a641b18bca15d40b5830b15b506be7c8853283471b2c5a386d483371c2408d8fde83331f9440141938b82199a08bc171022d060e1958b4a82fb10cc26f417b8d1a42a203fc617093e01fa0b9cf4b1bde2d3471841538bfe3b4a0a0c14102a609dc735416f8c6205f20a5c631029505ae315819282d305bc7ca41678b1226220acc40b02b1059617d802d25ea05ac06e415988120dcc14b4153828206dc13b8e3c82a303fc76e414989e2140c0bf92f4828f094c97c41419bca36640d98daa827b2d9c08f41378b6e443a096c4ff162e2c7422b8b18824317bc095411f95d2) (q (ReplayFast.packedGroup 6 0x3ac0f880131c56016c0128013036a39b4000800902f2151c07f80131a1e160c07d90bf036619bc03f8eaf040e2b2c30f81ad01f22ac412791051ea101fe0f78029252603b43198caf044a45847864001801203fc00981790a8e343c07d800102d2185c2f7807f0e221c4c3418f5110be164485b81ff16cd01fe004801301b606cc2a385830b42205475788ef03ae01fc21640db82ae002202dc05b0012165c07581f103d1016e07580250012165c0f880ff06fa004c07d81b51a1e016c0d9866f01ce06fc757863301ee07741a78b0b06ee164470f80da81ef03ac07f837d0026016c0d981bf0b92039c75786330cde3bf407b800100720e841e3810b1ea23974a0d833f16b62efa085c0ff082e2ac202dc85d0012004c2bc8efd0a8e020407b805b03be4a8c2f3821480b703fc00980391dfa0e8402d40ff839e03fc0048597088e03aa07fc009018a06d202dc0130b0606f475782070006016c36b84611ea103ae000811e81b700242a3800102d21c6c1828e5c80db15e403640d983fe04f2059c1d700ff3e040b84025804a03fa036c1df19fd009600480010b2e033c06d400180fe004c00080d90b2e002408b806d1a1e38ac02894b7004a00242cb800101b201fc07580131c563c6c08b80b306263bf48cf882f1f4e43c40e58eae81d7004c00494ab01d502ce00980b281d738ac06cc09b0b2e002403f811701ba165c000800900fe045c009806d02dd02ce0048bc91e9901fe004853d0b2e326400082ff0e3e549405a400180122f240098f4d00263d440098001001201fc05c80b30b02165c08b819501fd02ce3898f1a80ff0004a558008800306cc00080ff0b2e0024067807e8003004c7a88013016619bc00485811e3638ac3898ab106aa2b2c47888f711de3abc59a884920c23e046098f9f040600fc00092871bce4a4c73681bf0a7a441c2e0810f029a08ec83982d3073102ce0b28009018a16040098de71c5605cc5b68efc815b199c83a912e8013066400480131e7602cc90080ac816703ac0048013015a23ac79d40ad8012004c79d80b3015a004c7a8801301f605ba056c00901b2004c79d80eb1bce02cc7a6801322e620b474788291f0243041928f51015a38ac08580ff0626070c0c9905a8217004c83a8d0f01f6199c0a5912e81d7002406c80131bce3ec4045883111063bf416d80b31ea23cec1be859704d62744146868d087239b41e3803920ca0382059c00901b2004c79d80eb285e002405980d881d7004ca238de68167004c38981251df901de3198272808b164408540098332058c0228177001202cc03b80410b063ea42bc808100da165c1be804f00261c447a8815907a902ce022800902ee01042c18fa9002603ac1c392fb1d1e23cc05940eb8082160c00980a11f0223bc059c43d2651002602281770012264428b85c118f601de0da80410b0602cc03b4009808a05dc0b182331322145c28c87690b82160c00985091ea234246868f4d0b92170c736935f21b205d475792d51bce078c0188129025603ac0c1859f001204ec47841838b22343c2cb8c990e221f9c85b8e5d20d61dd40ff8ae882ef01142cb837d009e07a20b8c017007e46f44da4163802635d40b18597008a0df44fe85810e264b5c99c88f10b2e218c2e0837d009e14540b88c7b02ed05c62e085090b9237ec0ba8ae10412380a0b1c0131aea0114431859706fa013c389858123f2362a09dd241249d03ce16082268167160c0599309275223bc1bf946281670e0c1c68ae320a902b6a19821111fd01a631681db08bd000e21b820705ae20dc934800300021f7c18d405b886e1b741af8ae7106e1c347d09371032101160e78069016601a407980d900b6004c09d8de700263434684827b015a39b48ec8ff102aa06ec0018001008a010c418882d288a464c4088e8f10961da4346806728860f0c2099355110e0b8418f867b110a0c5c12b831a815b004c2c9915f1d5e4d0c0d48831105220b459a88111efe3a3c46988f12a3200e43978183086e0cac1a482030a9a02b42ce803f047a018209dc05b0026036409d8e6d1bce3bf48ec8ff102aa06ec000882d23263a3c42594430512019a09dc05b002601a407980d9091e03dc8af8de71a12343477e8eaf1a1e55640d4930123261a3c09d81631ea104ee0d491930ed24d0c41485090b021b74a36405b80b601a60f48013091e036407980690192189c0b890bf02ca1644846826f01fe04ec73641718026010406481b106720cdc01c8171217e135473641b1819206c42c1881f106e23c48d49077265208f407f41b1a52a004c06488d10a2e170407f8e6d254604ee9018eae826715e40f58cff18f61dcc31380810b22118484683ce81e703cc05981e9036603cc06c813b0192004c099413b8192004c09d80ff1b8a3aba09dc5832526080c9a39077029a20dc9bd8ae0826703fc09d8e6c81e7123c09980d9036a03cc074413380d206d40d980131ea2004c2c0928f017a3b82034c0d901d206d2004c0410a12167ca2993a9130a23c447782dd05aa09fc4688f81001241dc990813300d20d8206cc1cf01b206620bfc17f1b0503660d880d9023e48040d941d582be42340e9c5e50aea478c7258ada8363047c0d880d9091e06cc0098d0f08fd06c608f80d9091e074c0d980bd1f5a14ec2f287290362183430b8601030a) (ReplayFast.packedGroup 6 0x150c9ba406f80de399404e8f3b1bbe024c0ca82cb10524b6c1678f40813b01bc0ca8e65012602740658ed905ce3cea083cf33199d03f661e8c3f016901be099858d01361c740378c1b1cda15cc0f28d9f01d2249c045406f8266027415880d50e3a032c037858d059e150460d8557023603f415f82d50596041c14440fd8a1201047a68f1b0b924b6c8d18829105a212c14180fd1d5d0a0e7bf868d0392342c2a480e50c3e421414182031dfa505c17140fda5b6468c3468d0b0a92087417180fd1df90b8e15a86d480df0b3c6f8806f1bcd0ac61718133813a06e404d81cb026605240748b4d03e504ce0e5858719320bac0f982b1038a04cc17242b184a6484490181ad056204ea175c71f05d603240e242eb83960b9e0aa82d485cb0b740d642e3813a1c742a4805d01360b841be83e90169087611294168243164446687e70e3642dc10e812084fb306c2ab855904f90b8660d857301ad0b5e7c0882705ad0b768a5897b119d0b662a480b480df01bc1f242d7a4623e248d48c4b25f50b562c893571a2e20720d3c6a726e5027604e8d6f013a076c6a28d75034e34dc5e38d7f03920afa0d3c1a703b50afe38e8b650aae0afc64841a78ae6306a00fc0e5034e081c00f42cf8b1a3a72165cf911d9d0afe2c692e485271f9c391859115d253ba04ec293057e0b2a046c08d10523e0404e42cb832a04f638e858d01362d9485b87e702790afe14980d303290a762fd843485270a7415f82cf01a6163416a8c851906150c14982ca85ab2d3472b42cf857e0a7416a82cf01a603445a68ec685ab0a7415f81bb1fe20a4c2a1882f10ee1c745b2855729f6397485b896116b6134410190fc80df163438e8b650aae156403742cf81a23b8215fc29d057e021c08b8ef4857f2b7c14ec2bf05390b2e38e8b650aae15643f394fb1cba42dc1658962857f034c15f42cba96616f4164cb5b219d01be02585871f023e44918806f1f110afe2a190350e3a150c04d85590236258ca598372853b0afc14e81b9035a07cc0e5825d13050b0e07281a726650a760a4811703e6072c0e2829d039e0a5c36b8094853b161c0f982532792093c14b82b10dae0a7409d42bf818a052209ec55902790ab61e283b704e50a5e040857908c109f62c8871b0fce2584156878c81cf045c073418d831a20a20f2c8291f222cd42ac827d2306197a0a3c1e507b61a1c0a385c1029a3042034c29700d10ae675d91b31e9d0abe04b8a97055e2b3a159d1491d610abe0a682470481046e3f885590aae156c2c6846b023618da034c5710b1a01a214bc58d0c5a11d48468296855b2ba4812424195562dcc1208ad08557452473640b38aee116c36b8095189e02ca14ec3230005027681a85590e421f9c4b1809d04bd0a4e2b88292852f15c42c6808502be18b404285e116f50a4e2a2903480ef162c03b429195f606b20abd1b302ad0a3e07189b482b7056c0e7428da3120fac3bd935a83bb077412740a39efa028a145d24f106e49a2144c8cf0a2d0a1e0a78f1483370a5c0cd42798b2a09e20a9c62f02a501ee29d807a80fb2b6403e411d97720472142c11708290a06393825f0fd60ae213fd39f20b909f641b88dd17a506ae0ed81b9240604ea0a0cbd717020e445e840038356000a000c0010281014e000805284eb00042e8426f80023402136c0010c91099e00084a084cb000477242638002308a12cc0011ead095e0008c2484ab0004652425380023472128c0011a29093e0008f30849b00046214235800237ba110c001188d08660008d02842f000464442158002347a108c0011991082e0008d34841300046dd41ff800236b20fec0011a4107be0008cb483db000438c41e9800219d20edc0011af5073e0008f00839700047a441c580023b9a0dcc0011ce506d60008f108367000478e41b1800237aa0d6c0011ea506a60008d10833300046b5419580023cfa0c9c0011e7106460008ed4830700046784177800239c20b9c0011b3505c60008c8a82cb000472441638002321a0acc0011af9055e0008ea2828b000471f413b80023ad2095c0011d1504a60008ca2824b0004759411f80023aaa085c0011e9503fe0008e6881f700046b940f98002378a07bc0011e8d03c60008d0481d700046bc40e78002357a06dc0011df103660008d5a8167000477f406d8002394202dc0011b8500b60008ddc804b00046e6401380023122004ce2f000300242cb80eb01fe0df408b8001010e3bd2000c0090b2e03ac0f880131c56000401281b5005a002407f801301f6016c38887130a8e343c7a890b702d213dc27594b30819016e016833b2792002417d858301d603fc00980fb0372343c0d98e6d0b42205475788f111de18cc0ee88d11f0242a41a7868d0146080c078402d80120bec2cb80eb03e203fc1be801301f600b438887130a8e343c7a88591216e397498d87e70ee20362016c05b005a160c0048013213606cc2d088151d5e02cc477405b805a00e400482fb0b0603ac00981b31cda19bc0e285a1102a172475788f111de11144688f81029a146c816868d29e605c2016c08101fe004c07d8579005a1c443898d0f07aa3d42016d0bf01fe00e426c8009005a165c07581f106fa004c07d8d0f069e39b40de805b1d5e09bc0ef93b700da0c7c1bb81450ff22c3a02dc039113203fa000c0090b2e)))) (q (q (ReplayFast.packedGroup 6 0xe40e28ff110523e04009825906be0362084c01304b20d5406ccf89039500e606c810922b204a401c853b0212036413f81cf11b606b2094c1290136036401c80e9021216240f9835501cd04a601c8194821300e4075c01304b100e601c80eb01aa04a406c808715f60f748a0403981d615042b78baf0b1609dc0e3821b0c6619a43f9803881d7035409480eb0026026c3dd8108825303ac00981290e8a2d3479e4129802603ac2c580d5219a3c5a075c0eb1d42004c3408f5881d70354750812901d63c82094c27f01b1042675080d90b12415441b8b3525b603ac78940ef81de3c3a006d43d02c215c42c585e510364794006846303a503ae06c8325008246447cf40e7a0aa4c7441b8b3511a23fbc04440d98252039c08480cf0332036407585750bca095c1be848f07fd0366094812d0212033c09e8f8b01b104f609480e70212033c5b68198825b04a40098109019e0562094c0d101ce1d146b7403980721c9c3e841278026360a073c12501ce03540ed40e781ce04946b140e7829e039a092c0cf00dd04868d78fd681cf048409280cf01a2039a092c1210a2a00fc0ac80d51ac904861be8515007e04240688d828213045c0ed40fd84b204340e540fb84b204ec1bd81ca81ef430421440e581060a92059c8491f42488408740ad8dea2ae202fc3930dda0e6a00fc2db065e4cb43768392802700fc4448013007e007c15481b8803f004c04081db003e052402f8277027603940e5850b008202b48a381ce815b00fc29d801f029232640e582530076236c14880ad186a4b6c3f6818c803f00fc009808103b6032400f4081819e045a02fd0ab002501260a6805e803f07cca0e942f039d004e059801f010e004c106401f807e222401f80490136004c06f803f003e09bc0b780f8803f03dc01f853d005e007c0a4803f0ed6012c2c380fb0102085c220812881f709542208170810300fc0408d1881ef052401f857704a63264090401f803e02ce444803e803f00fc00f804983de326c7978208803f026c00980df0026164401f853d179203dc0d88251035206cc0408577220e1dac05985db0bd605dc0928d8704b6007a009c013007e01240e2401381f6004c01f8049027646cc0e540fb807e01240e58013007e012407e80fb038618cc2c381db1232409a07ec03f00920a84129836681f7004c01f804901fa04240d6824f038218cc2c8803f0aea17948d5832b011e20a441692e51d1e03ec66780fe821300fc02482a1179209441b340fd807e01240d6863303c223d2009c03f0092004c1048049054207bc79740498ade14d43928bae802700fc2c881090c72004c0a480810aee057c024824f04ea47342bb808103f619ac44d83a9051a0ab40968fb922c5012601f80c5013603f40d54013802601243c48204809300fc1508f2e8027004c042803f0542012422d815f0dc644bc895819c809300fc15085590026012410241218a7a00bc042845b0a46057c9044109807e0a840848121024e06b485f8148824f049c09280eb240605da093c591007e15d431385e523ca42340938081052e4d6c0af86e30ee253ec3ab41278c4e23d42ba85e523ca07dc3e481d282432f2406281b0821300fc15081090362094479741098c6602142c8803f0aea0752080cbc901ad03f61f080de811b080c0f2403f8e3600fa034c11b00d101be068811680d316343f3904b12c5014e76c92871e8101263018292808b070c8db403f8092021c029807f00a6306c08d85590aae15242a08049010e01bc04d90b712c2258c0228109044a0e8c380903d01da0404590802b26b2141c09385ef07ee10ac4b581a50d0601a401f831f0119014e024808700de03f42a4812121b24194029808910520b2c0e5412183ce238c2f483bb1c3a048207ec0fd0092021c1064001800207ca07ec19515be012203fcc1b0ab2155c0688963216e1c044b0405583ce17a44c040498092015404d80d504f9015602a81f30396260c41c88df0e363b3a02ac04901920522024c055027a01240ca40558092015406680fc80ab01245ac81830169012604d81a70092015402e82e100aa01744fe40558136015406382e080ab01bc85f85910a12015403f813b035a072c0ed8253193207142c3804b0a8e0a2c36b90b702d21c6c5b3819a80ff42fc04d82a302f2151c17d84e10dce32dc72e90b70fa60ff4318896080ab01bc31980ed03ae06843cf8031217e076c12981790a8e466403f8b131cb901260d3809b0092017417081488093069c02480550291042688d904f12c10156037809b05c2306c08d8557043a0154084421d880a08c44b0410982f2306c08d871d0a9215040cd860311810156037809b05c2306c08d8559213601541b9896280d305e401b82f71f9e10c497a4049813601bc0348633034e164414182e10e3a306c2a08549043a156408d828502020d1c0cd83bb077a1d1c3a78c3900921f4c084419b82f200ac42f92f5262e1a0a080c02b0c6603b4042859106ca0764a969161077a04040cd42859836046c2ac806f01360b842c88633043a1c74aad909b0032015417d802b0b220dcc1a182712a4e52940cd428380de01a4012857b041603e422d82850dae025402d41e580822d0491841a78e3e0df41f482d880d35124034820a8267161c83b9245176e20e434682d311be069c367409d81ae) (q (ReplayFast.packedGroup 6 0xc74219845903ba068200ec61f040e0292006c013000e007401c8235001a01040ff90d902e603e4025804d004a09747cf404d80720074003800d008207fc86c817301f209341108233019e082c8a588cf05ae2362020c007003a00e400680f90096004c00382350b1214241af86dd249e43ba01cc039019200740f9403986fa01bc00e800d0026076c01c804104b21624872883911be04f441b88d11f420d5428489dd117e146428b82d30d1a171c2e1804d00a643640e8848502c61f6c8bd86d908660c7c18c4053a1ca20dc02980ff09060512029c8bf05a6439441b88d10a321a3441c8e8f008201840a685170b82078c0a3916d049e0c7c07d404d80da084486c86d9249e04aa01cc0390216161c16e403984ba439200ec0cb000e007406a80390a82374400690e51072237c747883711a20104003851700c217040a6860f0bf64cac6f340398026001c6fa401d800e034469b400d801a1d1400680390026096401f8577285e47340e581cf0372142c00e80c903e500762c48041003900fe0038148807302040ed400d800e377c0658194800f00fc02680390136001c0f981b901d23eb40ca4007809a026c01c8007007e15c40298087001a03a406b400d809a00342c580931cf9014e39980551cad00fe0a7803e809b014c026803f0072053c72b404d8122014c0038087013603646b180d7007e001c86c804d024235d206cc03f01ba053c06c40dd800e014c09640d980a6336466e809121b23a5c0778f1a8123014c01f814f1e41014e01c809b00a6024473a8ba901d23d02048c1ad00a7014c01f8589000e00e46a280910406036486c8d57038646c40258d7481b3001c06c4091800e024406ccd4d000e076c06a8d57236635d2048c0070072351404881da80a700fc06c805301ba30640e240dd807e4364097813a80a7035456f80d9175200fc8ab805281b300fc01c80551832393202ac0d5037100fe0098f51007e08cc00380eb010e026c02a80a1a842027202ac0eb007e01548d985870082162c01c809b026203a47338ea90bea18cc7a181c32362080c6a54055800e03ac01c8d47007e35dc8d980551a9e070c06c4055807e001c07580391a8e02244148f810b1646cc9188da71a9d00fe0038d83007e00e473b80eb17523d1201fcadf007200fc72c8b4d1cdd00fe01f8f511dda34ac7ac81151a5e03ba01fc0eb178e015407340078026037412c800701ba056a003c03f019e045c06e81ad0142001c2c480dd007203fc08f817906be1b7495b82671eb502860bb804b000e045c2c480dd00720594741817906be4adc1278265065644fc050400781ba1b7404081570c3e001c0a88cb12561055e06e81ad022f00fc06e80cf1792026c08b80e90321045e01f809b01d22f2408b944901ba055c0c9411781ba045a048c6332a5a024206ec0d3007d02961af80a5085102462c58270807f0244037803f01ba3b1c0b794491e424a1c4148f8124363c6a0b7c06f01223b1c74b91b31e3502460a7803f8122145401f81319e4a2d347a84117807206e206ec0910072395c0a78515007e00e473b40918072045c06e8ba91cae037408b8ba91792034401c813101220aaa06ec28701b9056660681b881bb021c04d80dd00263d140098039175239da08bc09b010e037608b80dc826300e4726412fa2ae4b52077d2d5105a3a3c4148f810072161c9ab91b303123e6206cc5f51b0101de5b48b87047e2e1201cc03900ee04bc06c80e780263b8a06cc013007201dc09780e70262161c28580d9020200e403b812f01b22bec76180ef008200747644131807e3b6a073c587025e03bc03b80390136145401f80e901ce0d3c764412f825e04c4077807700724564760413180ee036401c809b15f603a476c412f81de017401c812d810e026c06b40ef807201dc6ab80ef00ee060c01c812d089a3b1a096c01300722d3476440ef80ee00e4770409d8ade14d45d7407781b202742b780ef00ed04062b780ef8a6a323a006c58b0c4e4234006409d80ee056406c803f013a03bc08080d31ae1040601f91b31d52040431680d90b16041a080c03f23663aa406c8f43250e20a42c5863325c903be097809d807e01dc0ac80d91e7a034c0968d6880ef056404d801300ee03bc03b8131013a05640dd817722923c4a03bc1310b1204040dd80d90072021c04d816f00962d3c03b417787e24a1a0b7c131029e3c6a098c0131ea204c494388291f023e24009810102b2026c3dd928710523e04918820301b200e4043809b00ef14d42b780850b1601dc5d7863320fa035c0b086691f7e14e43d48685225d04c6009809d03763c8c8a48f4e8203004c04e81010572040400981bb02620acc74c410182024a1c09888291f02053c90d8e928203027475c809d23663d3204ec0d90b1600e4043809b020202740ac8092801b14d4006415982b23a8406c415982de161c92e815902ee060c28a803f02fd060e06980d882ef05640b7925d1fe220a47c08515007e036417a81772a2e468a0bbc0d901a612c20accff110523e040b781590a2a00fc340921b1e4505c6973872701ae1b2c177807300f21ad42eb90ce82df056456f8f1a82b30d3c0a78ff110523e047c4815882bf461497341598a2a00fc7a8412f86be04ba09ec7810f0614cc10c412d86be16245c990548253004c82e825881b3) (ReplayFast.packedGroup 6 0x1c610f80710c6e1f8c2c9855727ae1564350942f00ea004430380bd0c0602dc0ed803b0b6e17ec83e807b056a36242be811d0d4e1ac43fb831f081a245c48a81a50396011c0a481f30396023c09c81af105101d633380568033521c2988f990a2e146415d8c8c8023087c05e80bf016e02c42c986650aae2cdc03881948017005c05f80190fda087c83e80730022054c0054019843e41f40398011226218c431780bf0017002c00c4073817e015e05e804f0329004605e80bf009e065410f81530296005c83e94b722020dbc940801123c6155c4af4011a0fa004475b80a700f5005e0258c988017015c0058017043e41f42c9818100e6326407240738fe2040c31b86090535006600c800b1d6e30d482f807a80d71c9c01540518ab201aa022c1a5008a490c0c7404b82c22d942b98c5302c202742b9804b00a21504039801d05a6336c6168d0b07e645e2025c37d01820fa402540738ea6100c35a81610ae61564028807f05c201ae3f3827880a305842c5840301a6150c05d85ab00d6014488c406b80e601ac83440718d4200ec89b406f95822fd411e8b7080d315cc5b24015808e0052032c7510e6101462d3855900d100be2b780528057076c00480af00ca076c0048051005601bc1148633062a01c401780b90b26014457f866928b22ca2038c607076501be0a4806503b600240f881951792008401585ed037209640e5813b00de187c07b406583b6002403280af0291019603281db001207c40ac819480cb076c00481f1032a00ac5e485c100de20b4417884b1f4e01c40d6813b237249fc11e806480e343c4004406fa5b606b2036d42f03290096194832d0049000e0018d3a80c3000c107405b8006084a02ac0031c55014e0018e24809b000c70b404b8006319a020c0031bf500e60018e028067000c6c540318006384a015c02b001200be0f88194805731fc017802b0062441c6e4853d0a46154c2ac800901720f740198149039e002405c808b106207cc4088c4504b100ce05586b6806300ac29e86610c1900ae00485b3005e372429e85230aa6155c84886370cca17fc16840298662016a004c003001100860018e33035a02ec6bf4013800638ca007c5410039001e14e860c800b1c9c4014003800600140148013001e3c847ac800713ba35fa003c021018e001a007c00700520084015800f018e358a007c02b00620084003800f018e049a018c02b0042001c0638d748057004c014800300563c6c4ee8f50805700ac0148021000e162c85f80cb0c4e395c0838ec68057001c0018f9b18d62072014c007019a00860158006801f0d54001848d1f11001e00381490026000c00281ad04b209ac1af86dd005200c441b8fa1188a435c1f3831d03e60c7c127843301924a5411b81f5038a06e40079283004204ea018c0290252076a014c005035a2f240ca80290026096436e80030396012c018824f046e02540f94031800a06b485f81b900061424135801304b20f9c1938075112a059c09d880b0406077c1474021a406076a001c021006200e40e28007029200140d693c9049e004c12c858900660d7c0019295276e06e409d8437040e028c16140038062004c01082590dba0d7c01c81c5000e052400281ad2792093c2c4809b063e0cdc1bb81f309b2000c084813b106e20f40ef91ad1f4241840dc80df09be0e4c0de843305a62c14a4f92830a8e130459084e0807300c40108007029200140d693c9049e004c12c80330af2030c0f580c903b602640f990e5063e20dc36e8fa1206e065c21981cd027500c6784802b800a001c7508df08043001c6e381cf0b16001478180c7217e189c6ae8e5301963b040838efc803b1c9c369400d8c621ea41394005801a3c24002400d800a1d1400680071bbd0036002800d01a2001c6df8515001a004c0028007013600740108de90b0e012c0158da1037e11046d980850037172428a80d10a8618e439381710d1a00e4854814d00e201e446a804122323f048e3801a80570034002858b0026001c62d8c5901a2150c04d872702d2014c0cd87eb255a013412f83fd1005008600e8031001a00ac0bc8515000a03442a1801301361c9c8678ad9203e17bc2c5816916ca155c029868305de01ac23280210fd64ab4334880304560ff2029c2fb013d00c600e8005001a03442a180130c72001c04d8dd11bce367c7eb883711a200c200ec01d001901361158d6680831c9c7d9403f8c06048ca0b4039918204dc867400d800e34dc01c8ddf007e026c00680d6807f001c6f38007000a00fc06a8dbe807f001c6298c57000a483c6cf85410e5604cc10182071b62162c31992e5282e097ca4c88cf0992146417695168073001404d800d014100c60bd8170803b034c002c03f001a004c12c81c506be1b740e58039003a04ec319804103b600c490d8195106e1dac9b481b90b8206fc0aa8004803b004c00e8258808300e40e5801304b21b741af800d038a00fc319921b106e3e8402081cf018a07cca178195009a06e4aad91e902fa093a026c2fb11a23e8442481bf0b9242a4002868d029a092c81683c321ee044418f9220808309ec86b80c504d900e601c854703b500e60e5804b0a16004c12c86dd0b1200340e2803f0a760654018828b027500c690781b900624a4c07681d7011900167d088490226043c05980e3000a))) (q (ReplayFast.packedGroup 6 0x2402891eb1b7d002626682c100c200e4217808100ba00dc0068009027e01ec03887050d95018e02185a7100651fc01c85a50aae004401e804500c60176217803300b9018e1608081099a018401b800d23810116022806f155208fc5624045829a01bc123823b16e9010e2d285710b4e0044784803d0e8a01146028bfb17ae201402183810045010e5dd8043048a01fc59c404385a6301c6df808b105a3a3c469806300ce3ba476c80432296205c98040458b4e0114402407d8c864c02022c5a500fa1d140088bfd17a2020c5fc86bb17ee01145d9838303da4a344a5404580fa16943a28f0900222ff45e8808317f20b1424c8be5008a113c24e8ff713c22cc413d810501022b02041c6f1057a008c1c18bb309322f9490e8965127250343568bf70cee0a7c55d407d8b4a169c0088f0900fa020c011838f1732239c0168b98810701f42d2801117b2107416285710b4e3c2401e880500460e3c5cc8499179a1d8435d8bd525ba259c7f18083160e12747af820104f60f42041c4671fee2bcc13d8081157d01fe24e804480fb00441c48022805f050403e802f17f501f61c38389170901ae02c802b0411017602e818480b30174035404180ba0102001c1250005015e750804e807f0c844ac4033806600fa013c541004d0146487805080ab00cc332403b8c2e1b5421786cb0c1a050c7b84005806642bc2ab80130a821c9c00087e30ff600143e3800b009900a601581c48047014c01e80230052015402c8051003a4a1c4168e8f1f320b4c0e191930d1a4b9c029402980a63c2402d40239d42014a00ec0570e8a014a00dc03b00fe00c401185410e4e004c3f1801d0d960024217842b00fa433c00d806503b20082013c04f0329009608c8026801300a4004402380460022010c0210049004e00980088033006400440818042088a03fc8c3001101ee0108b2880f311b40044075a7220022027c0090042013a039d48900110036006846480e3003414a406b80420382030c0a90011016e0108dd080b30084790405780423c5202ac0211e35014e01081f280a30084763404d8042141a022c021068501060108302804f0034013403d817e002201dc229001100e605580088067164c00440318b1e0022016c3410043000401880210e3e0df4018848f005a02d2018c0c1001100b600480f1021a14ac0fe402181fa0022008c0090176000a006c083001300b4006800900222ea40108052801b0024069800d00660c940264021801200449ac85c102f2150456c872701a6034400680331752012c39f868d02be05a4140819b09824f5200dc2af012e09041218245154d0046016803100220174010401180121d140048727001200b42a28011001a010401c858b0062034c2d5855b211e012c01d801a80230044004403b8b1642bc393854102363974a7d94b323fe0b2201cc0090392031c01940319d420022017c385171100463938010805b00b40268009001a00cc074810100a500b6006837d0002035a012cfb918f22012011c22d282d00663908018800700046ab806b0005004e2c5822f0fd619a2005c3fb08564462001c0011aae00ac0118d830026358c0058d370006162c3a28d6f0a8239f46ba8d7f0b0a01148b99445232620a42e0868d056d008e0008d57000600ac0288b648033014481a401383b60304001400d9e120022005cf0903b500060098001009a0004005800d00664364012400d81960032005c001001600e2008c02f175d002e00080230022003401680cb006606dc01d85c100160224414882d1f223a3c469803104f605d4000802300a60044006854100aa183c02385fb003100c6000800d019600cc018916500a900ee02980cb288a00ca016c00d000200b40658032805b0004012c0110046014c340804080471d14006401381aa0032008c0111d420032008c00100250036000800880170344001400180160004247837d002202c41a0400b8016000424783251011002e00083f70806004405b848f06fa0c0c200800b06ea02fc10a826306ba174a000c0230022087c11980bd001a181c3028001004a00f43c8896f124a07a45ba402981e61032012c0b1046600940f4892312d200ec210921d25a21e2c211841d155a1d6c5518aa5154e22ac55740259556108c5bc40018046003430380b10c0a02f405f80110466009420783ed07de016c435886f12d224a40f4802909fa093c8c5803b067a000490e8ba2805300a46008423158500a620d841d15910096011800d0c0e02c405e80bf002208cc01e879112ca25bc4b888691faa249446581e900ae016456184ad2582138c227802d004a00a202cc13500b6018425384bb096612b40c38c03200e2fb202bc0b10466140c27e8261049e462c000833d17462af457b8105026a057201ec023001a02c430280bd002200ee1ee8341177900b61a38abc801b01cc0a9821f20fa164c041853b0c2e00b40ce8631001a44c2016c1810a76054c10f907d0b26155c31b93d70fc64a041138eb705820b343684023804602c405f80b703b602f400886150a76013c0da802d0326459406d40238016087c22187eb0b2619943178631017a4b8c008907d016e020c0b6928102ea060402c80f5044e2bbc59480b1058e00f429d8eb70da1004605f8057007601d4008800b01061814350807107821d4c0b080230d95) (q (ReplayFast.packedGroup 5 0x5c0048c650aae004c2a08019000a1c9c0118d0f219e183401d814d0bfe1a349b18ad31df9001e0008029000e00f476c4007800200d400b8029002200247a0801d012633e411992870386009c4188829105a20bc8608c6520c23e4474788770aae006401980131e763d1428580470b0a001c00586150bf614cc353800f00360ad47538efb0c3e007c476400b80220534303824904060152003c001008e433c02480068013009401a80290002005c6ef8df100b600b40058dc705b6379c90780151b3e1a3403992e70e4e31942a08009085600dc174400b8002002c784802b1bcd002e000803d00021c9c63285410032155c006800b00260132015c029006a000400b8f091be2377c016920f1b3e315c018801505a64b9c015869f0d3600149e940318002005c7848c570d1a1c9c632854125ce155c9568033056900ae00080171e12315ca7e40298e8a00060008029004a01aa014c0010052021c0008058802300441198039006200aa01fc0350a82012c3a2803b00ca068a01cc4d1001a3192008c001038a00443a28ed90e4e01a40164037880e0fe40204035806a00dc3a285e50aea05ac29d830b0002326c0e9403780ae00dc2b88194806f31940ca40359d42000c1198031804a0162001c003002200a2017c32522f100b60008dbf004645cc4168e8f064a5432012c0251e1200040e240259e12013c029802b032a00d42bb8c9904a600940e782db0a76478c292868d007e01e412c4025809e01b2006c5a50ae2169c2ab80111e1200f40048023005e00e401b802d004a00c45c28b71071a2ecc00684c516622fac0cf818a80630e441c78b7d16d200342628add033e062c5c1402d970e0e445fa4025807a169401b80110062008c02885a7001200bc03080390ae2155c784804305be0e4416d8bb317fe20040128b310c8e3ba2012cb7117822faca4887990966113c24b8be50ece0f344548819117225fc9f694051eee061c5fb8bf3005a07e414c82a70049010e2d285711e1200f43a28b8b1dd236fc03e8ed8806f16942d380090022008c01780390ae2155c784803d180a2fec5c4838b100a2eec5bb800d098a2ce40cf818b17e100c600485a50b4e00c46028bfb047e091c1228b77158e2ce401c802f17ae12ac6038805098e126c5f88ceb17d100c601e8f090022155c2d385710b4a00240188023002100c6017803900ee011416f839105b60e345fa8b71176608e4598800d17fe20045e0949117d6113c24b879909662f943b383cd1152206445c897f27da3ddc0c3905317e50036262849d292100263a2803d00c63b6401e8f090022169c2d280431006018c018855728fe) (ReplayFast.packedGroup 2 0xc0048005000e0004011802f22e60b4c41692e711a609a2002c001002e00d40088007007a002468780231dc23d348b981c3106241842a0872718ca155c00c80050066004c7a8800b0b822ec4346803f25ce0b4c15a80211f6201d41cd839300be02b4757400b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39648 : (runProg 6 (evenMask 217) (s39648,get4 s39648 0) p39648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39648 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3314 u112 112) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z723,Z4300,Z723,Z723⟩,⟨(R u91 Z1383 91),(R (R Z5735 u112 112) u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2200 108),(R Z7059 u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3491,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z890,Z4644,Z890,Z890⟩,⟨Z1530,Z6194,Z1530,Z1530⟩,⟨Z2511,Z7301,Z2511,Z2511⟩⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨(R u116 Z1035 116),Z5101,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u128 Z1650 128),(R Z6570 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2841,(R (R Z7543 u54 54) u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z610 108),Z3880,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1203,(R Z5330 u36 36),Z1203,Z1203⟩,⟨(R u37 Z1961 37),Z6872,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u111 Z760 111),Z4362,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u27 Z1403 27),(R Z5994 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),(R Z7128 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3546,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z924,Z4917,Z924,Z924⟩,⟨Z1550,(R Z6260 u99 99),Z1550,Z1550⟩,⟨(R u116 Z2583 116),(R (R Z7350 u54 54) u118 118),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z500,Z3758,Z500,Z500⟩,⟨(R u21 Z1096 21),(R Z5128 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1759,Z6624,Z1759,Z1759⟩,⟨(R u128 Z2893 128),(R (R Z7675 u54 54) u118 118),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z669,Z4100,Z669,Z669⟩,⟨(R u72 Z1233 72),(R Z5433 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6915,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3401,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z789,Z4452,Z789,Z789⟩,⟨Z1483,(R Z6066 u99 99),Z1483,Z1483⟩,⟨Z2336,Z7182,Z2336,Z2336⟩⟩,⟨⟨(R u72 Z389 72),Z3602,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u91 Z967 91),(R Z5002 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z6341,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2683 116),(R (R Z7408 u54 54) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3791,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5159,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6752,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2931 121),(R (R Z7756 u54 54) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,(R Z4150 u36 36),Z685,Z685⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5479,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z6944,Z2117,Z2117⟩,(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3445,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u72 Z817 72),(R Z4528 u112 112),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨(R u111 Z2427 111),(R (R Z7245 u54 54) u118 118),(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨(R u72 Z405 72),Z3651,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R Z1011 u52 52),(R Z5081 u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1630 u64 64),Z6485,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7458 u54 54) u99 99) u118 118),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z590 u44 44),Z3848,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨(R u101 Z1897 101),Z6823,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z707,Z4188,Z707,Z707⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨Z2150,Z6999,Z2150,Z2150⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3319,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z727,Z4316,Z727,Z727⟩,⟨(R u91 Z1389 91),(R Z5796 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z7076,(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3510,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z898,Z4680,Z898,Z898⟩,⟨Z1536,Z6202,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7310,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z475,Z3719,Z475,Z475⟩,⟨(R u21 Z1046 21),Z5106,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6589 u54 54) u99 99) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2855,(R Z7634 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,⟨Z1210,(R Z5378 u36 36),Z1210,Z1210⟩,⟨(R u37 Z1974 37),Z6895,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u111 Z765 111),(R Z4384 u36 36),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u91 Z1423 91),Z6008,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),(R Z7137 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u72 Z332 72),Z3563,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z929,(R Z4927 u36 36),Z929,Z929⟩,⟨(R u27 Z1554 27),(R (R Z6282 u54 54) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2606,Z7360,Z2606,Z2606⟩⟩,⟨⟨Z507,Z3764,Z507,Z507⟩,⟨(R u21 Z1101 21),Z5134,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1763,(R (R Z6664 u54 54) u118 118),Z1763,Z1763⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7694 u54 54) u118 118),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z673,Z4122,Z673,Z673⟩,⟨(R u72 Z1241 72),Z5443,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u72 Z2056 72),Z6922,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z798 u8 8),Z4472,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1497 u85 85),Z6072,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2348,Z7194,Z2348,Z2348⟩⟩,⟨⟨(R u72 Z393 72),Z3616,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z977 91),(R (R Z5039 u112 112) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z6369,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2692 116),Z7432,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3824,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨(R u37 Z1878 37),Z6765,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7773 u54 54) u99 99) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,⟨Z1326,Z5505,Z1326,Z1326⟩,⟨Z2135,Z6971,Z2135,Z2135⟩,Z3194⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3460,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u1 Z833 1),(R Z4556 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1513,(R Z6134 u99 99),Z1513,Z1513⟩,⟨(R (R u111 Z2432 111) u112 112),(R Z7257 u99 99),(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z429,Z3666,Z429,Z429⟩,⟨Z1018,Z5087,Z1018,Z1018⟩,⟨Z1635,(R (R Z6523 u54 54) u118 118),Z1635,Z1635⟩,⟨Z2806,(R (R Z7476 u54 54) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z595 108),Z3860,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1182,(R Z5198 u36 36),Z1182,Z1182⟩,⟨(R u101 Z1902 101),(R Z6839 u99 99),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z711,Z4212,Z711,Z711⟩,⟨Z1357,(R Z5613 u36 36),Z1357,Z1357⟩,⟨(R u108 Z2156 108),(R Z7007 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u47 47),Z4328,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1395 27),Z5954,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7089,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3517,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z908 u2 2),(R Z4712 u124 124),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1540,(R (R Z6222 u54 54) u118 118),Z1540,Z1540⟩,⟨Z2561,Z7333,Z2561,Z2561⟩⟩,⟨⟨(R Z484 u2 2),Z3733,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1057 21),(R Z5112 u124 124),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6606,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2859,Z7644,Z2859,Z2859⟩⟩,⟨⟨(R Z639 u5 5),Z4059,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1219,(R Z5401 u112 112),Z1219,Z1219⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6902,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,(R Z4412 u124 124),Z771,Z771⟩,⟨(R Z1446 u124 124),(R (R Z6020 u54 54) u118 118),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7150,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R u72 Z381 72),Z3574,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨(R u27 Z1564 27),(R Z6314 u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2624 116),(R Z7368 u99 99),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z511,Z3778,Z511,Z511⟩,⟨Z1109,(R Z5138 u36 36),Z1109,Z1109⟩,⟨(R Z1789 u36 36),(R (R Z6704 u54 54) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2917 57),(R (R Z7709 u54 54) u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z677,Z4130,Z677,Z677⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨(R u57 Z2074 57),(R (R Z6929 u54 54) u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z802 u8 8),(R Z4488 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1501,(R (R Z6089 u54 54) u118 118),Z1501,Z1501⟩,⟨(R Z2355 u38 38),Z7207,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u72 Z397 72),Z3633,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z985,(R Z5066 u112 112),Z985,Z985⟩,⟨Z1606,(R (R Z6390 u54 54) u118 118),Z1606,Z1606⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7441 u54 54) u118 118),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z567,Z3832,Z567,Z567⟩,⟨(R u21 Z1152 21),(R (R Z5175 u112 112) u124 124),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6783,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2942 121),(R (R (R Z7794 u54 54) u99 99) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z699,Z4170,Z699,Z699⟩,⟨Z1331,(R Z5532 u36 36),Z1331,Z1331⟩,⟨(R Z2139 u44 44),(R (R Z6979 u54 54) u118 118),(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3203⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3469,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4576 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1519,(R (R Z6157 u54 54) u118 118),Z1519,Z1519⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7266,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),Z3690,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1026,Z5091,Z1026,Z1026⟩,⟨(R u128 Z1642 128),Z6540,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2813,Z7506,Z2813,Z2813⟩⟩,⟨⟨Z602,Z3864,Z602,Z602⟩,⟨Z1194,(R Z5258 u36 36),Z1194,Z1194⟩,⟨(R u101 Z1933 101),Z6846,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z715,Z4264,Z715,Z715⟩,⟨(R u27 Z1369 27),(R Z5668 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2160,(R (R Z7024 u54 54) u118 118),Z2160,Z2160⟩,(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,Z4348,Z753,Z753⟩,⟨(R u27 Z1399 27),Z5970,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,Z7116,Z2276,Z2276⟩⟩,⟨⟨Z298,Z3524,Z298,Z298⟩,⟨Z916,Z4905,Z916,Z916⟩,⟨Z1544,Z6234,Z1544,Z1544⟩,⟨(R u116 Z2570 116),Z7341,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z492,Z3746,Z492,Z492⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5116,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6618 u54 54) u118 118),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z7654 u99 99),(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,⟨(R Z1226 u8 8),(R Z5421 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2019,(R Z6908 u99 99),Z2019,Z2019⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z781,(R Z4432 u36 36),Z781,Z781⟩,⟨(R u21 Z1461 21),Z6058,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2329,Z7173,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z385 72),Z3589,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z941 27),Z4954,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1571 27),(R (R Z6337 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2676 116),(R (R Z7385 u54 54) u118 118),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3784,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1135,(R Z5153 u36 36),Z1135,Z1135⟩,⟨Z1857,Z6738,Z1857,Z1857⟩,⟨(R u57 Z2926 57),(R Z7733 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z681,Z4140,Z681,Z681⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5466 u36 36) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),(R Z6937 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z809,Z4506,Z809,Z809⟩,⟨Z1505,Z6094,Z1505,Z1505⟩,⟨(R Z2378 u112 112),Z7236,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨(R u72 Z401 72),Z3641,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1000,Z5074,Z1000,Z1000⟩,⟨Z1620,(R (R Z6481 u54 54) u118 118),Z1620,Z1620⟩,⟨(R u37 Z2712 37),(R (R Z7450 u54 54) u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z582,Z3839,Z582,Z582⟩,⟨(R u21 Z1161 21),Z5181,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1892 101),Z6791,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2946,(R (R Z7840 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z703,(R Z4178 u124 124),Z703,Z703⟩,⟨Z1348,(R (R Z5548 u36 36) u124 124),Z1348,Z1348⟩,⟨(R u108 Z2144 108),(R (R Z6989 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3473,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z878 u85 85),(R Z4596 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1525,Z6162,Z1525,Z1525⟩,⟨(R u57 Z2490 57),Z7296,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,⟨(R u116 Z1030 116),Z5096,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1646,(R (R Z6560 u54 54) u118 118),Z1646,Z1646⟩,⟨Z2824,Z7523,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z606 108),Z3874,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1198 u85 85),(R (R Z5295 u112 112) u124 124),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1940 101),Z6857,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z719,Z4280,Z719,Z719⟩,⟨(R u91 Z1379 91),(R Z5712 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,(R Z7044 u99 99),Z2168,Z2168⟩,(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z724,(R Z4304 u124 124),Z724,Z724⟩,⟨(R u91 Z1384 91),(R Z5737 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R Z7065 u54 54) u118 118),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3495,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z892,(R Z4660 u112 112),Z892,Z892⟩,⟨Z1531,(R Z6198 u99 99),Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R (R Z7304 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z469,Z3715,Z469,Z469⟩,⟨Z1036,Z5103,Z1036,Z1036⟩,⟨(R u128 Z1651 128),(R Z6571 u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2845,(R (R Z7554 u54 54) u118 118),Z2845,Z2845⟩⟩,⟨⟨(R u108 Z611 108),Z3881,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1205,(R Z5353 u36 36),Z1205,Z1205⟩,⟨(R u37 Z1962 37),(R (R Z6881 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,Z4364,Z761,Z761⟩,⟨(R u27 Z1404 27),Z5998,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),Z7131,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3547,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z925,Z4921,Z925,Z925⟩,⟨Z1551,Z6262,Z1551,Z1551⟩,⟨Z2587,Z7354,Z2587,Z2587⟩⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,⟨(R u21 Z1097 21),Z5129,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1760,(R (R Z6661 u54 54) u118 118),Z1760,Z1760⟩,⟨(R u128 Z2894 128),Z7676,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z670,Z4108,Z670,Z670⟩,⟨(R u72 Z1235 72),(R Z5436 u112 112),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6917,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3403,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z790,Z4456,Z790,Z790⟩,⟨(R Z1494 u85 85),Z6069,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2341,(R (R Z7185 u54 54) u118 118),Z2341,Z2341⟩⟩,⟨⟨(R u72 Z390 72),Z3603,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z970 91),(R Z5005 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z6343,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2685 116),Z7409,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3792,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5161,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u108 Z1862 108),Z6758,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2932 121),Z7757,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,(R Z4152 u36 36),Z686,Z686⟩,⟨Z1307,(R Z5490 u112 112),Z1307,Z1307⟩,⟨Z2122,Z6951,Z2122,Z2122⟩,(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3446,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u72 Z820 72),Z4540,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1510,Z6112,Z1510,Z1510⟩,⟨(R (R u111 Z2429 111) u112 112),Z7251,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R Z1012 u52 52),Z5082,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1631 u64 64),Z6488,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u101 Z2738 101),(R Z7459 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z591 u44 44),Z3854,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1168,(R Z5190 u124 124),Z1168,Z1168⟩,⟨(R u101 Z1898 101),(R (R Z6826 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z708,Z4196,Z708,Z708⟩,⟨Z1354,Z5596,Z1354,Z1354⟩,⟨Z2152,(R Z7001 u99 99),Z2152,Z2152⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z729,Z4320,Z729,Z729⟩,⟨(R u91 Z1391 91),Z5805,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2264 108),(R (R Z7079 u54 54) u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3512,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z901,(R Z4684 u124 124),Z901,Z901⟩,⟨Z1537,Z6204,Z1537,Z1537⟩,⟨Z2537,Z7312,Z2537,Z2537⟩⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨(R u21 Z1047 21),(R Z5108 u112 112),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6590 u54 54) u99 99) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2856,Z7637,Z2856,Z2856⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨Z1212,(R Z5380 u36 36),Z1212,Z1212⟩,⟨(R u111 (R u101 Z1986 101) 111),(R (R Z6898 u54 54) u118 118),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u111 Z766 111),Z4388,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u91 Z1425 91),(R (R Z6017 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z7142 u54 54) u99 99) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3564,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z930,(R Z4930 u112 112),Z930,Z930⟩,⟨(R u27 Z1558 27),(R (R Z6284 u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2613,(R Z7362 u99 99),Z2613,Z2613⟩⟩,⟨⟨Z508,Z3773,Z508,Z508⟩,⟨(R u21 Z1103 21),(R Z5135 u124 124),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1786 u36 36),(R (R Z6701 u54 54) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2904 116),Z7695,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,⟨(R u72 Z1244 72),(R Z5444 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2058 u112 112),(R Z6923 u99 99),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3415,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z799 u8 8),(R Z4476 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1498 u85 85),Z6077,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),Z7196,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u72 Z394 72),Z3619,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u91 Z979 91),Z5058,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),Z6370,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7434,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z560,Z3828,Z560,Z560⟩,⟨(R u21 Z1149 21),(R Z5169 u124 124),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1879 37),Z6771,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2936 121),(R Z7774 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z690,(R Z4162 u112 112),Z690,Z690⟩,⟨Z1327,Z5510,Z1327,Z1327⟩,⟨Z2136,Z6972,Z2136,Z2136⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3463,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4564 u36 36) u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1515,(R Z6136 u99 99),Z1515,Z1515⟩,⟨(R (R u111 Z2433 111) u112 112),(R Z7259 u99 99),(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u116 Z1019 116),Z5088,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1636 128),(R (R Z6524 u54 54) u118 118),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2807,Z7477,Z2807,Z2807⟩⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,⟨Z1183,Z5208,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z6840,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z712,(R Z4216 u36 36),Z712,Z712⟩,⟨Z1358,(R Z5653 u36 36),Z1358,Z1358⟩,⟨(R u108 Z2157 108),Z7010,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u47 47),(R Z4332 u36 36),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1396 27),Z5962,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z7092 u54 54) u118 118),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨(R u72 Z288 72),Z3519,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z911,(R Z4724 u124 124),Z911,Z911⟩,⟨Z1541,(R (R Z6223 u54 54) u118 118),Z1541,Z1541⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z7334 u99 99),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R Z485 u2 2),Z3742,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1060 21),Z5113,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6607,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2869,Z7646,Z2869,Z2869⟩⟩,⟨⟨(R Z640 u5 5),Z4063,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1222 u8 8),Z5418,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6903,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z777,Z4416,Z777,Z777⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z7160 u54 54) u118 118),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R u72 Z382 72),Z3575,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z934,Z4939,Z934,Z934⟩,⟨(R u27 Z1565 27),Z6318,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2627 116),Z7371,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3780,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1112,(R Z5141 u112 112),Z1112,Z1112⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨(R u57 Z2918 57),(R (R Z7720 u54 54) u118 118),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z678,Z4132,Z678,Z678⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5454 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2076 57),Z6930,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z803 u8 8),Z4492,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1502,(R (R Z6090 u54 54) u118 118),Z1502,Z1502⟩,⟨Z2374,(R (R Z7212 u54 54) u118 118),Z2374,Z2374⟩⟩,⟨⟨(R u72 Z398 72),Z3635,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z989,Z5069,Z989,Z989⟩,⟨Z1608,(R (R Z6391 u54 54) u118 118),Z1608,Z1608⟩,⟨(R (R u116 Z2698 116) u124 124),Z7442,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,⟨Z1154,(R Z5176 u112 112),Z1154,Z1154⟩,⟨(R u101 Z1889 101),(R Z6784 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2943 121),(R (R Z7805 u54 54) u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z700,Z4172,Z700,Z700⟩,⟨Z1344,(R (R Z5544 u36 36) u112 112),Z1344,Z1344⟩,⟨(R Z2140 u44 44),Z6982,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3470,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u65 Z859 65),(R (R Z4580 u36 36) u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1520,(R (R Z6158 u54 54) u118 118),Z1520,Z1520⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R Z7269 u54 54) u118 118),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1027,(R Z5092 u36 36),Z1027,Z1027⟩,⟨Z1643,(R (R Z6557 u54 54) u118 118),Z1643,Z1643⟩,⟨Z2815,(R (R Z7509 u54 54) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z603,Z3866,Z603,Z603⟩,⟨(R Z1195 u85 85),(R Z5261 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1935 101),(R Z6848 u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z716,Z4268,Z716,Z716⟩,⟨(R u27 Z1376 27),(R Z5708 u36 36),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2161,Z7025,Z2161,Z2161⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u111 Z754 111),Z4352,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u27 Z1400 27),Z5974,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2281 37),Z7118,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z300,Z3525,Z300,Z300⟩,⟨Z918,Z4906,Z918,Z918⟩,⟨Z1545,Z6238,Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z7343,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z497,Z3747,Z497,Z497⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5117 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z6619 u54 54) u118 118),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R (R Z7657 u54 54) u99 99) u118 118),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z665,(R Z4084 u36 36),Z665,Z665⟩,⟨(R Z1227 u8 8),Z5427,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6909,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z783,Z4436,Z783,Z783⟩,⟨(R u21 Z1467 21),Z6059,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2330,Z7177,Z2330,Z2330⟩⟩,⟨⟨(R u72 Z386 72),Z3598,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z945 27),(R Z4956 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1572 27),(R (R Z6338 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2677 116),Z7386,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3786,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1138,(R (R Z5154 u36 36) u124 124),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6745 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2928 57),(R (R (R Z7738 u54 54) u99 99) u118 118),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z682,Z4142,Z682,Z682⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5469 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z6938,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3439,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u72 Z811 72),Z4508,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1506,Z6096,Z1506,Z1506⟩,⟨(R Z2379 u112 112),Z7238,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨(R u72 Z402 72),Z3642,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1001,Z5076,Z1001,Z1001⟩,⟨Z1623,(R (R Z6482 u54 54) u118 118),Z1623,Z1623⟩,⟨(R u37 Z2714 37),Z7451,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z587 u44 44),Z3840,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u21 Z1162 21),Z5182,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1893 101),Z6798,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z704,(R Z4180 u124 124),Z704,Z704⟩,⟨Z1350,(R Z5552 u112 112),Z1350,Z1350⟩,⟨(R u108 Z2145 108),Z6990,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3475,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z883,(R Z4612 u124 124),Z883,Z883⟩,⟨Z1526,Z6170,Z1526,Z1526⟩,⟨(R u57 Z2493 57),Z7297,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z462,Z3707,Z462,Z462⟩,⟨(R u116 Z1031 116),Z5098,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1647 128),Z6562,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2829,(R (R Z7528 u54 54) u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u108 Z607 108),Z3875,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1199,Z5313,Z1199,Z1199⟩,⟨(R Z1957 u118 118),(R (R Z6860 u54 54) u118 118),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u121 Z2982 121)⟩,⟨⟨Z720,(R Z4288 u112 112),Z720,Z720⟩,⟨(R u91 Z1380 91),(R Z5713 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,(R (R Z7050 u54 54) u118 118),Z2170,Z2170⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z725,Z4308,Z725,Z725⟩,⟨(R u91 Z1385 91),(R (R Z5770 u36 36) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z7066,(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3508,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z894,(R (R Z4664 u112 112) u124 124),Z894,Z894⟩,⟨Z1534,(R Z6200 u99 99),Z1534,Z1534⟩,⟨(R u121 Z2519 121),Z7305,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z471,Z3716,Z471,Z471⟩,⟨(R u21 Z1043 21),Z5104,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u128 Z1652 128),(R Z6572 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2850,Z7555,Z2850,Z2850⟩⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,⟨Z1206,(R Z5363 u36 36),Z1206,Z1206⟩,⟨(R u37 Z1970 37),Z6886,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u111 Z763 111),Z4368,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u91 Z1421 91),Z6000,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2299 u47 47),(R (R Z7134 u54 54) u118 118),(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨(R Z326 u5 5),Z3548,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z927,Z4924,Z927,Z927⟩,⟨Z1552,Z6264,Z1552,Z1552⟩,⟨(R Z2592 u118 118),Z7356,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z504,Z3762,Z504,Z504⟩,⟨(R u21 Z1098 21),(R Z5131 u112 112),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1761,(R (R Z6662 u54 54) u118 118),Z1761,Z1761⟩,⟨Z2895,(R (R Z7685 u54 54) u118 118),Z2895,Z2895⟩⟩,⟨⟨Z671,(R Z4112 u124 124),Z671,Z671⟩,⟨(R u72 Z1237 72),Z5439,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2050 72),Z6920,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3407,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z793,(R Z4460 u124 124),Z793,Z793⟩,⟨(R Z1495 u85 85),Z6070,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2342,Z7191,Z2342,Z2342⟩⟩,⟨⟨(R u72 Z391 72),Z3613,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z971 91),(R (R Z5014 u36 36) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z6364,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2686 116),Z7428,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3820,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z5162 u124 124),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u116 Z1863 116),(R (R Z6761 u54 54) u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2933 121),(R (R Z7766 u54 54) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,⟨Z1318,(R Z5492 u112 112),Z1318,Z1318⟩,⟨Z2126,Z6953,Z2126,Z2126⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3447,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R Z826 u112 112),(R Z4544 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1511,Z6114,Z1511,Z1511⟩,⟨(R (R u111 Z2430 111) u112 112),(R (R Z7254 u54 54) u118 118),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R u1 Z411 1),Z3663,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1013 u52 52),(R Z5085 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1632 u64 64),(R (R Z6521 u54 54) u118 118),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u101 Z2740 101),Z7462,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z592,Z3858,Z592,Z592⟩,⟨Z1173,(R Z5191 u124 124),Z1173,Z1173⟩,⟨(R u101 Z1899 101),Z6827,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z709,Z4204,Z709,Z709⟩,⟨Z1355,(R Z5598 u36 36),Z1355,Z1355⟩,⟨(R u108 Z2154 108),(R Z7003 u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z732,Z4322,Z732,Z732⟩,⟨(R u91 Z1393 91),(R Z5841 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7080,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3514,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z904 u2 2),Z4688,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1538,Z6210,Z1538,Z1538⟩,⟨Z2541,(R (R Z7317 u54 54) u118 118),Z2541,Z2541⟩⟩,⟨⟨(R Z480 u2 2),Z3722,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1049 21),Z5109,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6591 u54 54) u99 99) u118 118),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2857,(R (R Z7640 u54 54) u118 118),Z2857,Z2857⟩⟩,⟨⟨Z622,Z4050,Z622,Z622⟩,⟨Z1214,(R Z5383 u112 112),Z1214,Z1214⟩,⟨(R u101 Z1987 101),Z6899,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u111 Z768 111),(R Z4396 u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u91 Z1426 91),(R (R Z6018 u54 54) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),(R Z7143 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z352,Z3570,Z352,Z352⟩,⟨Z931,Z4931,Z931,Z931⟩,⟨(R u27 Z1559 27),Z6288,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2616 u52 52),(R Z7364 u99 99),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z509,Z3775,Z509,Z509⟩,⟨Z1106,Z5136,Z1106,Z1106⟩,⟨(R Z1787 u36 36),(R (R Z6702 u54 54) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2915 57),(R Z7699 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z675,Z4126,Z675,Z675⟩,⟨(R u72 Z1247 72),(R Z5447 u112 112),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2067 57),Z6924,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z800,Z4480,Z800,Z800⟩,⟨(R Z1499 u85 85),Z6078,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),(R (R Z7199 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u72 Z395 72),Z3620,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z980 91),Z5059,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),Z6378,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7435 u99 99),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨(R u21 Z1150 21),(R Z5172 u112 112),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1880 37),(R (R Z6776 u54 54) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),(R (R (R Z7784 u54 54) u99 99) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z691,(R Z4164 u112 112),Z691,Z691⟩,⟨Z1329,(R Z5511 u36 36),Z1329,Z1329⟩,⟨Z2137,Z6974,Z2137,Z2137⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3465,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u1 Z840 1),(R Z4568 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1516,Z6138,Z1516,Z1516⟩,⟨(R u111 Z2434 111),(R (R (R Z7262 u54 54) u99 99) u118 118),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R u65 Z437 65),Z3670,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1022 116),Z5089,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1640,(R Z6534 u99 99),Z1640,Z1640⟩,⟨Z2810,(R (R Z7486 u54 54) u118 118),Z2810,Z2810⟩⟩,⟨⟨(R u108 Z598 108),Z3862,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1184,Z5209,Z1184,Z1184⟩,⟨(R u101 Z1904 101),Z6842,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z713,Z4256,Z713,Z713⟩,⟨(R u27 Z1363 27),(R Z5656 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2158 108),(R (R Z7013 u54 54) u118 118),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,Z4336,Z751,Z751⟩,⟨(R u27 Z1397 27),Z5963,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7108,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3521,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z913,(R Z4728 u124 124),Z913,Z913⟩,⟨Z1542,(R (R Z6224 u54 54) u118 118),Z1542,Z1542⟩,⟨(R (R Z2563 u52 52) u54 54),Z7337,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z488,Z3743,Z488,Z488⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5114,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,Z6608,Z1712,Z1712⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R Z7649 u54 54) u118 118),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z642 u5 5),Z4064,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1224 u8 8),Z5419,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2000 101),Z6906,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z778,Z4424,Z778,Z778⟩,⟨(R u21 Z1449 21),Z6034,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2320 101),Z7161,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u72 Z383 72),Z3578,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z935,Z4952,Z935,Z935⟩,⟨(R u27 Z1566 27),Z6320,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u99 99),(R (R Z7374 u54 54) u118 118),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u27 Z518 27),Z3782,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1132,Z5144,Z1132,Z1132⟩,⟨(R u108 Z1855 108),Z6723,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2923 57),Z7721,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z679,Z4134,Z679,Z679⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5460,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2080 57),Z6932,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z805 72),Z4500,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1503,(R (R Z6091 u54 54) u118 118),Z1503,Z1503⟩,⟨(R Z2376 u112 112),Z7232,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨(R u72 Z399 72),Z3637,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z992,(R Z5070 u124 124),Z992,Z992⟩,⟨Z1614,(R (R Z6392 u54 54) u118 118),Z1614,Z1614⟩,⟨(R (R u116 Z2699 116) u124 124),Z7445,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,⟨Z1158,(R Z5177 u112 112),Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z6785,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2944 121),Z7806,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z701,Z4174,Z701,Z701⟩,⟨Z1345,(R Z5545 u36 36),Z1345,Z1345⟩,⟨(R Z2141 u44 44),(R Z6983 u99 99),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3211⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3471,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u65 Z866 65),(R Z4584 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1521,(R (R Z6159 u54 54) u118 118),Z1521,Z1521⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7280 u54 54) u118 118),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z455,Z3692,Z455,Z455⟩,⟨(R u116 Z1028 116),Z5093,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1644,(R (R Z6558 u54 54) u118 118),Z1644,Z1644⟩,⟨Z2816,Z7516,Z2816,Z2816⟩⟩,⟨⟨(R u108 Z604 108),Z3868,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1196 u85 85),(R (R Z5270 u36 36) u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1936 101),(R (R (R Z6853 u54 54) u99 99) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z717,Z4272,Z717,Z717⟩,⟨(R u27 Z1377 27),(R (R Z5710 u36 36) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2162,(R (R Z7034 u54 54) u118 118),Z2162,Z2162⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u111 Z757 111),Z4356,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u27 Z1401 27),Z5990,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2284 37),(R Z7119 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3540,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z920,Z4910,Z920,Z920⟩,⟨Z1546,Z6254,Z1546,Z1546⟩,⟨(R u116 Z2581 116),(R Z7344 u99 99),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z498,Z3749,Z498,Z498⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5125,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1755,(R (R Z6620 u54 54) u118 118),Z1755,Z1755⟩,⟨(R u116 Z2891 116),Z7661,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z666,Z4088,Z666,Z666⟩,⟨(R u72 Z1230 72),Z5431,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6911,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z87,Z3388,Z87,Z87⟩,⟨Z784,(R Z4444 u112 112),Z784,Z784⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨Z2332,(R Z7179 u99 99),Z2332,Z2332⟩⟩,⟨⟨(R u72 Z387 72),Z3599,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u27 Z954 27),(R Z4959 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),(R (R Z6339 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2679 116),(R (R Z7395 u54 54) u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1142 u85 85),(R Z5156 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1859 108),Z6749,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2929 57),(R Z7739 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z683,Z4144,Z683,Z683⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5470 u36 36) u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z6940,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨(R u72 Z814 72),(R Z4516 u36 36),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨Z2380,(R Z7239 u99 99),Z2380,Z2380⟩⟩,⟨⟨(R u72 Z403 72),Z3644,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1003,(R Z5078 u36 36),Z1003,Z1003⟩,⟨(R Z1628 u64 64),(R (R Z6483 u54 54) u118 118),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7453 u99 99),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z588 u44 44),Z3841,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u21 Z1163 21),(R Z5184 u124 124),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1894 101),(R (R Z6803 u54 54) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z705,Z4182,Z705,Z705⟩,⟨Z1351,Z5557,Z1351,Z1351⟩,⟨(R u108 Z2147 108),Z6993,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3488,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z884,Z4616,Z884,Z884⟩,⟨Z1527,Z6174,Z1527,Z1527⟩,⟨(R u57 Z2497 57),(R Z7298 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z463,Z3708,Z463,Z463⟩,⟨(R u116 Z1033 116),(R Z5099 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1648 128),Z6564,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2830,(R (R (R Z7536 u54 54) u99 99) u118 118),Z2830,Z2830⟩⟩,⟨⟨Z608,Z3876,Z608,Z608⟩,⟨Z1201,(R Z5317 u36 36),Z1201,Z1201⟩,⟨Z1958,Z6861,Z1958,Z1958⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z721,Z4292,Z721,Z721⟩,⟨(R u91 Z1381 91),(R (R Z5714 u36 36) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7051,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z726,Z4312,Z726,Z726⟩,⟨(R u91 Z1387 91),(R (R Z5783 u36 36) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),(R Z7073 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨Z247,Z3509,Z247,Z247⟩,⟨Z896,(R Z4668 u112 112),Z896,Z896⟩,⟨Z1535,Z6201,Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z7308,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z472,Z3718,Z472,Z472⟩,⟨(R u21 Z1044 21),(R Z5105 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1653,(R Z6578 u99 99),Z1653,Z1653⟩,⟨Z2853,(R (R Z7564 u54 54) u118 118),Z2853,Z2853⟩⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,⟨Z1208,(R (R Z5375 u36 36) u112 112),Z1208,Z1208⟩,⟨(R u37 Z1971 37),(R Z6892 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z764,Z4380,Z764,Z764⟩,⟨(R u91 Z1422 91),Z6006,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z7135,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨(R u72 Z331 72),Z3550,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z928,Z4926,Z928,Z928⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨Z2594,(R (R Z7359 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z506,Z3763,Z506,Z506⟩,⟨(R u21 Z1100 21),Z5132,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1762,(R (R Z6663 u54 54) u118 118),Z1762,Z1762⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7691,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z672,Z4116,Z672,Z672⟩,⟨(R u72 Z1239 72),Z5441,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2053 72),Z6921,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z796,Z4464,Z796,Z796⟩,⟨Z1496,Z6071,Z1496,Z1496⟩,⟨Z2345,(R Z7193 u99 99),Z2345,Z2345⟩⟩,⟨⟨(R u72 Z392 72),Z3614,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z973 91),(R Z5017 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),(R Z6366 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2689 116),(R (R Z7431 u54 54) u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3823,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1147 u118 118),Z5163,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6762,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2934 121),(R Z7770 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨Z1324,(R Z5503 u124 124),Z1324,Z1324⟩,⟨Z2134,(R (R Z6956 u54 54) u118 118),Z2134,Z2134⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3449,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z830,Z4548,Z830,Z830⟩,⟨Z1512,Z6130,Z1512,Z1512⟩,⟨(R (R u111 Z2431 111) u112 112),Z7255,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R u1 Z417 1),Z3665,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1014 u52 52),Z5086,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1634,(R (R Z6522 u54 54) u118 118),Z1634,Z1634⟩,⟨(R (R Z2748 u85 85) u118 118),(R (R Z7465 u54 54) u118 118),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R u101 Z1901 101),(R (R Z6836 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z710,Z4208,Z710,Z710⟩,⟨Z1356,Z5606,Z1356,Z1356⟩,⟨(R u108 Z2155 108),(R (R (R Z7006 u54 54) u99 99) u118 118),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u47 47),Z4324,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1394,(R (R Z5943 u54 54) u118 118),Z1394,Z1394⟩,⟨(R (R u108 Z2271 108) u112 112),Z7087,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3515,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R Z906 u2 2),Z4696,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1539,(R (R Z6221 u54 54) u118 118),Z1539,Z1539⟩,⟨Z2551,Z7332,Z2551,Z2551⟩⟩,⟨⟨(R Z481 u2 2),Z3724,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u21 Z1051 21),Z5111,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6592 u54 54) u99 99) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2858,(R Z7643 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z637,Z4052,Z637,Z637⟩,⟨Z1216,Z5388,Z1216,Z1216⟩,⟨(R u101 Z1988 101),Z6901,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u111 Z770 111),Z4408,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u91 Z1428 91),(R (R Z6019 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7149 u54 54) u118 118),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨(R u72 Z380 72),Z3572,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z932,Z4935,Z932,Z932⟩,⟨(R u27 Z1560 27),Z6294,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2621 116),(R (R (R Z7367 u54 54) u99 99) u118 118),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z510,Z3776,Z510,Z510⟩,⟨Z1107,Z5137,Z1107,Z1107⟩,⟨(R Z1788 u36 36),(R (R Z6703 u54 54) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2916 57),(R (R (R Z7702 u54 54) u99 99) u118 118),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z676,Z4128,Z676,Z676⟩,⟨Z1249,Z5450,Z1249,Z1249⟩,⟨(R u57 Z2070 57),Z6926,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z801 u8 8),Z4484,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1500,Z6079,Z1500,Z1500⟩,⟨(R Z2354 u38 38),Z7200,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u72 Z396 72),Z3632,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z982 91),Z5062,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),(R (R Z6389 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2696 116),Z7438,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,⟨(R u21 Z1151 21),(R Z5174 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1885 37),Z6777,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2941 121),(R Z7785 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z698,Z4168,Z698,Z698⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨(R Z2138 u44 44),Z6976,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z175,Z3467,Z175,Z175⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4572 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1518,Z6146,Z1518,Z1518⟩,⟨Z2450,(R Z7263 u99 99),Z2450,Z2450⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1025 116),Z5090,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1641 128),Z6538,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2811,Z7502,Z2811,Z2811⟩⟩,⟨⟨(R u108 Z600 108),Z3863,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1193,(R Z5212 u36 36),Z1193,Z1193⟩,⟨(R u101 Z1932 101),(R (R Z6845 u54 54) u118 118),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2972⟩,⟨⟨Z714,Z4260,Z714,Z714⟩,⟨(R u27 Z1365 27),Z5661,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2159 108),Z7014,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4344 u112 112),Z752,Z752⟩,⟨(R u27 Z1398 27),Z5966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z7115 u54 54) u118 118),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨Z293,Z3522,Z293,Z293⟩,⟨Z914,Z4904,Z914,Z914⟩,⟨Z1543,Z6226,Z1543,Z1543⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7340 u54 54) u118 118),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z489,Z3745,Z489,Z489⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5115,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z6617 u54 54) u118 118),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7650,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R Z643 u5 5),Z4072,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1225 u8 8),Z5420,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2011,Z6907,Z2011,Z2011⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z780,Z4428,Z780,Z780⟩,⟨(R u21 Z1455 21),Z6057,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2322 101),(R (R Z7170 u54 54) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u72 Z384 72),Z3579,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z936,Z4953,Z936,Z936⟩,⟨(R u27 Z1570 27),Z6326,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),Z7375,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3783,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1133,Z5146,Z1133,Z1133⟩,⟨(R u116 Z1856 116),(R (R Z6728 u54 54) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2924 57),(R (R Z7730 u54 54) u118 118),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z680,Z4136,Z680,Z680⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5462,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z6935,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3168⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z808 72),(R Z4504 u124 124),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1504,(R (R Z6092 u54 54) u118 118),Z1504,Z1504⟩,⟨(R Z2377 u112 112),(R (R Z7235 u54 54) u118 118),(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨(R u72 Z400 72),Z3639,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z995,Z5073,Z995,Z995⟩,⟨Z1617,Z6454,Z1617,Z1617⟩,⟨Z2700,Z7447,Z2700,Z2700⟩⟩,⟨⟨Z579,Z3837,Z579,Z579⟩,⟨(R u21 Z1160 21),(R Z5180 u124 124),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1891 101),(R (R Z6790 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2945 121),(R (R Z7815 u54 54) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z702,Z4176,Z702,Z702⟩,⟨Z1347,(R Z5547 u36 36),Z1347,Z1347⟩,⟨(R Z2143 u44 44),Z6986,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨Z182,Z3472,Z182,Z182⟩,⟨(R u65 Z872 65),(R Z4588 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1524,(R (R Z6160 u54 54) u118 118),Z1524,Z1524⟩,⟨Z2488,(R (R Z7290 u54 54) u118 118),Z2488,Z2488⟩⟩,⟨⟨Z459,Z3694,Z459,Z459⟩,⟨Z1029,(R Z5095 u112 112),Z1029,Z1029⟩,⟨(R u128 Z1645 128),(R (R Z6559 u54 54) u118 118),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2819,(R (R Z7519 u54 54) u118 118),Z2819,Z2819⟩⟩,⟨⟨Z605,Z3873,Z605,Z605⟩,⟨(R Z1197 u85 85),(R Z5273 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1938 101),(R Z6854 u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z718,(R Z4276 u36 36),Z718,Z718⟩,⟨(R u91 Z1378 91),(R Z5711 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2163,Z7043,Z2163,Z2163⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u111 Z759 111),(R Z4360 u124 124),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u27 Z1402 27),Z5992,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2285 37),(R (R Z7125 u54 54) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3545,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z922,(R Z4914 u112 112),Z922,Z922⟩,⟨Z1547,(R Z6258 u99 99),Z1547,Z1547⟩,⟨(R u116 Z2582 116),Z7347,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨Z1758,Z6622,Z1758,Z1758⟩,⟨(R u116 Z2892 116),(R (R Z7664 u54 54) u118 118),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z668,(R Z4096 u112 112),Z668,Z668⟩,⟨Z1232,Z5432,Z1232,Z1232⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6914 u54 54) u118 118),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z787,Z4448,Z787,Z787⟩,⟨Z1476,Z6064,Z1476,Z1476⟩,⟨Z2333,Z7180,Z2333,Z2333⟩⟩,⟨⟨(R u72 Z388 72),Z3601,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u91 Z964 91),(R Z4969 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),(R (R Z6340 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2680 116),Z7403,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5158 u112 112),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u116 Z1860 116),Z6750,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2930 121),(R (R Z7745 u54 54) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5474 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,(R (R Z6943 u54 54) u118 118),Z2112,Z2112⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3443,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z815,Z4520,Z815,Z815⟩,⟨Z1508,Z6106,Z1508,Z1508⟩,⟨(R Z2381 u112 112),Z7242,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R u72 Z404 72),Z3645,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1006,Z5079,Z1006,Z1006⟩,⟨(R Z1629 u64 64),(R (R Z6484 u54 54) u118 118),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7455 u99 99),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3845,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1164 21),(R Z5187 u124 124),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1895 101),Z6821,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z706,Z4184,Z706,Z706⟩,⟨Z1352,(R Z5570 u112 112),Z1352,Z1352⟩,⟨Z2148,(R (R Z6998 u54 54) u118 118),Z2148,Z2148⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨Z191,Z3489,Z191,Z191⟩,⟨Z887,(R Z4640 u124 124),Z887,Z887⟩,⟨Z1529,Z6178,Z1529,Z1529⟩,⟨(R u57 Z2499 57),Z7299,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z465,Z3712,Z465,Z465⟩,⟨(R u116 Z1034 116),Z5100,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1649,(R Z6569 u99 99),Z1649,Z1649⟩,⟨Z2839,Z7540,Z2839,Z2839⟩⟩,⟨⟨(R u108 Z609 108),Z3879,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1202,(R Z5320 u112 112),Z1202,Z1202⟩,⟨(R u37 Z1959 37),(R (R Z6871 u54 54) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z722,Z4296,Z722,Z722⟩,⟨(R u91 Z1382 91),(R Z5715 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z7058,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39648 ok39648)
