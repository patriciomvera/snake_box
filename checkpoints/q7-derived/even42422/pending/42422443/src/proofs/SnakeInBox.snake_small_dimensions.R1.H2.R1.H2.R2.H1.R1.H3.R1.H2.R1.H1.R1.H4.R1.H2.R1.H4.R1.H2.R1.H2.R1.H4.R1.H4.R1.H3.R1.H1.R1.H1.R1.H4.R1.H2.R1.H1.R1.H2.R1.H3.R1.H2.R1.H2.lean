import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35043 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 139654084452478) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 7896161321232462676012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127590605) (lf 792710503452491788) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828892453707908) (lf 3260781) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 131953476108340) (lf 35737416622125) (lf 35737416622125)) (node (lf 761941) (lf 1035953272043389028) (lf 761941) (lf 761941)) (node (lf 16980582645) (lf 1071944679626637326) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957989897477251082) (lf 1008913529116033048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 1135039057694261272) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 98418102239246) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 8707655924293503942688) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 855771900802187414) (lf 1008913530995081268) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100906021021) (lf 7822194193255813709854) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806307) (lf 135805524607056) (lf 6778806307) (lf 6778806307)) (node (lf 3162371) (lf 8707863122861712195676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 864776900026302492) (lf 12550791341) (lf 12550791341)) (node (lf 876623) (lf 1080966176827719726) (lf 876623) (lf 876623)) (node (lf 132507192058031) (lf 6936696424625011425292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 3424633) (lf 221203) (lf 221203)) (node (lf 132503030833321) (lf 1116998270368809024) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950551) (lf 1117024664016584800) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 122052099571726) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 131954482839580) (lf 1946378253) (lf 1946378253)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1112477079225761818) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 8781641058972081029152) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293657) (lf 109964250579008) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808193998979228) (lf 1080987066475216926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 909415) (lf 720650709317566472) (lf 909415) (lf 909415)) (lf 3244301))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906250925) (lf 1008893187614048286) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 8265006138411358617658) (lf 14832738445) (lf 14832738445)) (node (lf 132507124990128) (lf 8707709956493916209164) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 1026938372449140822) (lf 417827) (lf 417827)) (node (lf 1008923978503880856) (lf 990890333439754248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 8117288053041151606810) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 878296496611885096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 8265006121918684200988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 1071955128343183392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808609) (lf 1071953475720052784) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893777) (lf 136352865214584) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 1080966176425066536) (lf 12819325087) (lf 12819325087)) (node (lf 197920146882600) (lf 8781343808202534502408) (lf 197920146882600) (lf 197920146882600)) (lf 3408153))) (node (node (node (lf 221195) (lf 3244381) (lf 221195) (lf 221195)) (node (lf 130304812884109) (lf 783720902826508332) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 9150593972437638709312) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 9445795892225754628108) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 125357412974692) (lf 3825475609) (lf 3825475609)) (node (lf 1515687) (lf 1135043455203901560) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 76971183071244) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 9445579727140221845530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224588) (lf 1035935128222482476) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311901) (lf 9371954881531346681884) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 103362079621180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224751857) (lf 8707863105269526151228) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12148121733) (lf 131956428505099) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421873) (lf 9297969755648862617644) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792478821) (lf 990866690986868744) (lf 68726792478821) (lf 68726792478821)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 702645114417414168) (lf 2751782921) (lf 2751782921)) (node (lf 2654292) (lf 8265105209906579554348) (lf 2654292) (lf 2654292)) (node (lf 8855504637150434525356) (lf 999876089398542348) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105864873598986) (lf 3211631) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369129474381430828) (lf 109963646206010) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134155184283858) (lf 131956832010342) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549861) (lf 990888681219162126) (lf 16980549861) (lf 16980549861))) (node (node (lf 102814874558611) (lf 1135014318682636312) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 12013142030) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104127525053) (lf 8117414157129253093408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581619609750) (lf 1116999922052169780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557073053) (lf 9150359766565317345310) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772459235) (lf 140754065293392) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 9445795936206219739228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 15704998060) (lf 1026906486611935260) (lf 15704998060) (lf 15704998060)) (node (lf 1695949) (lf 1144046258425413678) (lf 1695949) (lf 1695949)) (node (lf 140203773452495) (lf 8707583855704349605900) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704458259) (lf 3539321) (lf 5704458259) (lf 5704458259)) (node (lf 106114751733905) (lf 123158725263456) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868569) (lf 1080990369707769956) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 999920069864292366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 878294296917508126) (lf 51129237069837) (lf 51129237069837)) (node (lf 67624059232283) (lf 1080958479038251036) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332690001951) (lf 135800021450778) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887615) (lf 9445732852826087604256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516209176) (lf 1026927930309902400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 9150611968144450551838) (lf 8523358271) (lf 8523358271)) (node (lf 135255904018658) (lf 990866690986328072) (lf 135255904018658) (lf 135255904018658)) (lf 3162383))) (node (node (node (lf 110511187370117) (lf 3211601) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992653) (lf 1134993977180651550) (lf 12684992653) (lf 12684992653)) (node (lf 663631) (lf 1080980471284400186) (lf 663631) (lf 663631)) (node (lf 1007733) (lf 999876089399083020) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 107212853870620) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 131956428898400) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1153057303420731400) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 9445453626350655242266) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914386186381) (lf 963877533915988008) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 954873082634993692) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 135801497845808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590849) (lf 9445723854422925869104) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 1117002670025932840) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 8781370829800298774536) (lf 8255283307) (lf 8255283307)) (lf 3162395))) (node (node (node (lf 1206988891270258698) (lf 3277151) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61026184060943) (lf 954857688666898476) (lf 61026184060943) (lf 61026184060943)) (node (lf 22549364817) (lf 1117024661869101120) (lf 22549364817) (lf 22549364817)) (node (lf 1859763) (lf 846761396367736846) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 138551552508028) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 1080949682676662296) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 990890333708189708) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792886373586534460) (lf 1071941381092147226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18144022421519) (lf 878307492130979886) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919687708) (lf 9298185919634883772444) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 141302345490653) (lf 999902483382517820) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686273) (lf 9445795918614033694780) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 125356406571176) (lf 1144037463741677664) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197744801) (lf 1080966176693501996) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639378441399517284) (lf 1152996279988125704) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 131951597060120) (lf 11879653543) (lf 11879653543)) (node (lf 6912925703) (lf 9371954890327439704108) (lf 6912925703) (lf 6912925703)) (node (lf 1957999) (lf 5903651734897633214476) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524526737) (lf 1035930178541109306) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038163) (lf 138554572865660) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 1153018270220419086) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 135804450734094) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513899808129212) (lf 9445579730438756728864) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749213) (lf 109964250529850) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971885) (lf 900818892124225566) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693667) (lf 1153057309057876060) (lf 7315693667) (lf 7315693667)) (lf 3383707))) (node (node (node (lf 145137145552902) (lf 3293509) (lf 145137145552902) (lf 145137145552902)) (node (lf 59927477755949) (lf 1144000076923781148) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695939) (lf 7896071253637961613364) (lf 1695939) (lf 1695939)) (node (lf 9372026984762365821102) (lf 8117360102938608271372) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704687641) (lf 3391869) (lf 5704687641) (lf 5704687641)) (node (lf 7084346957107568115856) (lf 139651399680126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852233) (lf 1144050660901109880) (lf 16711852233) (lf 16711852233)) (node (lf 1153058410315284664) (lf 1062971565098647566) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394717) (lf 109964250300446) (lf 6241394717) (lf 6241394717)) (node (lf 11585104750433446281242) (lf 900815593455075356) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825364451359) (lf 806241101060374560) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 846773492338098224) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357598865) (lf 1135014321366990912) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228243487) (lf 1135039058096914462) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720846502) (lf 1152996279987585032) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 109962438246440) (lf 11879686285) (lf 11879686285)) (node (lf 778319) (lf 1117024661466447930) (lf 778319) (lf 778319)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 107214061830190) (lf 14429642899) (lf 14429642899)) (node (lf 12685090997) (lf 131956697333860) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 135799081385996) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 8191147086930162090010) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 1135014319756378152) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 1117002669220626460) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 1062947930162167856) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002361) (lf 999902477678149692) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624773784) (lf 1117009268907638868) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 1080990365681238056) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846266603) (lf 8117360100739585015816) (lf 16846266603) (lf 16846266603)) (lf 3326235))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 1135001673762045996) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 9372062987713613070400) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 1062934181702746126) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 878294296514854936) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 1080958478769815576) (lf 2023615) (lf 2023615)) (node (lf 68725718605853) (lf 1062947927746248716) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 9445723842328297963546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187757) (lf 1135039057962696732) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490593) (lf 1062952874139287612) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303956119745) (lf 1071977664975962192) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1368103) (lf 1135032463510175844) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 8265006130714777223212) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639378441399468076) (lf 9445723832432693313544) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3178801)))) (node (node (node (node (lf 1155205) (lf 3309885) (lf 1155205) (lf 1155205)) (node (lf 11879653513) (lf 774704907478728732) (lf 11879653513) (lf 11879653513)) (node (lf 179227241136134) (lf 1144046258291195948) (lf 179227241136134) (lf 179227241136134)) (node (lf 13503516619794991923246) (lf 8191048000041778364428) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96767761850508) (lf 3473779) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751783057) (lf 1144016569598197818) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150857) (lf 1117024663211278420) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 1062952873400696846) (lf 1040503) (lf 1040503))) (node (node (lf 2214830107) (lf 954870333855924252) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 8486258964412544385052) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 135805524606990) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023825007) (lf 1071944679627030560) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 53330676293663) (lf 131954483085370) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 131954818400286) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443613413) (lf 630578719991365640) (lf 16443613413) (lf 16443613413)) (lf 3260681))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351139265865949196) (lf 837756401773658142) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1925315) (lf 1135017069340753972) (lf 1925315) (lf 1925315)) (node (lf 132507192107185) (lf 9445525676248111906828) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039680132481042) (lf 3359103) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 8855301943827363070096) (lf 1117009265485086804) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101141145) (lf 806229004821676040) (lf 15101141145) (lf 15101141145)) (node (lf 8523833451) (lf 1153052355081388046) (lf 8523833451) (lf 8523833451))) (node (node (lf 4093878285) (lf 131954482855966) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 900818891990007836) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025097375) (lf 1112510064977739808) (lf 123710025097375) (lf 123710025097375)) (node (lf 2105473) (lf 9445579739234849751088) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454623) (lf 123158725681248) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 7822194198753371848744) (lf 12953575599) (lf 12953575599)) (node (lf 8120999977) (lf 693629114774667272) (lf 8120999977) (lf 8120999977)) (lf 3227925))) (node (node (node (lf 7379454317793767399558) (lf 3490135) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577741) (lf 131952670801960) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 9298113881832055013440) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 8707863078881247084556) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 13423370384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 1135033559599251558) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 1112477078286237708) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 846761397710192666) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 990879889489084556) (lf 878307491996762156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 9298113862040845713436) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 1153019922709741616) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 8191345264005464424508) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1306097771362959395) (lf 1117010368419266646) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 96718788228421268288241696) (lf 6862999537914772619308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958123) (lf 8117414143935113560072) (lf 1958123) (lf 1958123)) (lf 3490079))) (node (node (node (lf 774704907479523460) (lf 3441003) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040583343) (lf 864790094165835828) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1144031966519083094) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 87966299193358) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 9297996766251510611992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 1153057303689166860) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 6936768493214165762080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 6346436652957855711262) (lf 103916399665309) (lf 103916399665309)) (node (lf 17248821409) (lf 122057803939920) (lf 17248821409) (lf 17248821409)) (node (lf 9482770506747171569856) (lf 1153043558988234832) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 9371810775139363586092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507057823917) (lf 9445795890026731372552) (lf 132507057823917) (lf 132507057823917)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 1135043458626453624) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 1080980470344876076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 846753699786244108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622121) (lf 1116991673299042356) (lf 35737416622121) (lf 35737416622121)) (node (lf 958549) (lf 131956697792612) (lf 958549) (lf 958549)) (node (lf 16712114405) (lf 1153009474127265806) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957988797898440714) (lf 1026927927625547800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 135801497583630) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 8781442900588476366880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999887088878043286) (lf 1026927929504596020) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557138605) (lf 7895981169550786134046) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 130853897093200) (lf 7181492323) (lf 7181492323)) (node (lf 3195139) (lf 8781650099156684619868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 12483674284) (lf 109961632940060) (lf 12483674284) (lf 12483674284)) (node (lf 647179) (lf 9150422825756193669166) (lf 647179) (lf 647179)) (node (lf 140203907735759) (lf 720652911562194956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1135012668878323776) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101255833) (lf 1135039062526099552) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 129749620490254) (lf 2023655) (lf 2023655))) (node (node (lf 4093878299) (lf 1116999920441557020) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 7822194192156302082076) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 806241100657721370) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358985967) (lf 9445723845626832846880) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625612834976808796184) (lf 954870336271843392) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 9298167906335885885470) (lf 4362592315) (lf 4362592315)) (node (lf 843815) (lf 792708304429236232) (lf 843815) (lf 843815)) (lf 3260685))) (node (node (node (lf 84122371432581) (lf 3260747) (lf 84122371432581) (lf 84122371432581)) (node (lf 1548461) (lf 1026907586123563038) (lf 1548461) (lf 1548461)) (node (lf 15906480269) (lf 9298023806540972556346) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731837104) (lf 8781496932788888633356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 1117010364996714582) (lf 417811) (lf 417811)) (node (lf 1117015867253227672) (lf 1062947927477813256) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 8191075029336124031002) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 1080969474154692636) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 1153057305031344160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808577) (lf 1153018270220681264) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938193) (lf 138551888470140) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 1026930677478359080) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 9445426594857286320136) (lf 1925227) (lf 1925227)) (lf 3424537))) (node (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 837764098355052588) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 9298167925027583557696) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 9445804899425009385484) (lf 2056403) (lf 2056403))) (node (node (lf 3825410057) (lf 126456924602470) (lf 3825410057) (lf 3825410057)) (node (lf 1515671) (lf 1144050654458658936) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 98415686582284) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 990876586591518746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 131954482970668) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 8486529180390187106332) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450596896) (lf 135802303152188) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224751841) (lf 8781650081564498575420) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15369412781) (lf 131956429316192) (lf 15369412781) (lf 15369412781)) (node (lf 106115691421857) (lf 7084387488397454164012) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930565189677) (lf 999873890375827464) (lf 59930565189677) (lf 59930565189677)) (lf 3359011)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 711652313672171544) (lf 3288670217) (lf 3288670217)) (node (lf 2654308) (lf 9150548925446248644652) (lf 2654308) (lf 2654308)) (node (lf 9298240007368015970476) (lf 1062926485121253388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1369129474381430824) (lf 954865385248292922) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 1117019164847833190) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 999895880608120846) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073885339) (lf 1144021517937393688) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 8412426952121298173980) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 7986610190) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8191201133424225517600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459926) (lf 1135014320561684532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472877) (lf 9371720695450234617886) (lf 139101174472877) (lf 139101174472877)) (node (lf 1053968771944571074) (lf 1112511168515915868) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 3326211) (lf 9445804952201567518828) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 15704998062) (lf 131951865495580) (lf 15704998062) (lf 15704998062)) (node (lf 1679555) (lf 7084387492795500675124) (lf 1679555) (lf 1679555)) (node (lf 9372026984762366017742) (lf 9445453618654073847820) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704491027) (lf 3187075) (lf 5704491027) (lf 5704491027)) (node (lf 132504104607913) (lf 16107765904) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239497) (lf 1117024664285020260) (lf 15101239497) (lf 15101239497)) (node (lf 17249018101) (lf 1062970465587003406) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569883) (lf 878297595452440606) (lf 51131384569883) (lf 51131384569883)) (node (lf 11584834534455804051482) (lf 9150359765465805717532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825498701855) (lf 990890334647713818) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 8781713116566119088160) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357631633) (lf 1035935129564659776) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228341807) (lf 9298185920734395400222) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 999873890375286792) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211535))) (node (node (node (lf 92919001391241) (lf 3244369) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349229) (lf 1144001176435408926) (lf 15906349229) (lf 15906349229)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 1062926485121794060) (lf 958547) (lf 958547))) (node (node (lf 10268893319) (lf 107212988088350) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 1117015862554853472) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 76969236611084) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 6936768489915630878746) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572230797) (lf 1008913530189774888) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 1026930676673052700) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 990890336124108848) (lf 1843297) (lf 1843297)) (node (lf 70926889394241) (lf 9445732861622180626480) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454609) (lf 1026937276360065108) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1144024267790204968) (lf 1581121) (lf 1581121)) (node (lf 13355992209000642732130) (lf 9445453616455050592264) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3195163))) (node (node (node (lf 1206988891270258698) (lf 3318163) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61027123585039) (lf 1008900884195442732) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167571) (lf 1135039060378615872) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 84667764260878) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 139651064135806) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 9371648634557661675544) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 1112510063635562508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768237) (lf 1153006175592775706) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165839) (lf 109964250431534) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 1080990364875931676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212065) (lf 999902479355985980) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224555201) (lf 9445804925813288452156) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125355869667460) (lf 1035953271707844708) (lf 125355869667460) (lf 125355869667460)) (node (lf 106115557171361) (lf 9150422824656682041388) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639370194860933164) (lf 8191345235418162102280) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3375405)))) (node (node (node (node (lf 106662426886276) (lf 3522875) (lf 106662426886276) (lf 106662426886276)) (node (lf 11342766217) (lf 1134990678645768216) (lf 11342766217) (lf 11342766217)) (node (lf 179227241136206) (lf 1080989266438029356) (lf 179227241136206) (lf 179227241136206)) (node (lf 69826438324271) (lf 6936669403027247153164) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97317584773257) (lf 3359091) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783081) (lf 131953878761530) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 139654084493438) (lf 14967038103) (lf 14967038103)) (node (lf 16443416757) (lf 103359462211598) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 139103053652125) (lf 122057803939854) (lf 139103053652125) (lf 139103053652125)) (node (lf 9335178535360133824700) (lf 990879885126402080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528793629) (lf 963877535123947578) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971869) (lf 7084387480700872769566) (lf 139100905971869) (lf 139100905971869)) (node (lf 893029) (lf 1153057309192093790) (lf 893029) (lf 893029)) (lf 3178761))) (node (node (node (lf 145138219294726) (lf 3342661) (lf 145138219294726) (lf 145138219294726)) (node (lf 59926672416781) (lf 756691608480841758) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794255) (lf 8265006135112823734324) (lf 1794255) (lf 1794255)) (node (lf 9372026984762097385646) (lf 8191147079233580695564) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704687645) (lf 3416479) (lf 5704687645) (lf 5704687645)) (node (lf 8855301943827497320616) (lf 1008922874427998292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295834777) (lf 1144052859924365436) (lf 14295834777) (lf 14295834777)) (node (lf 2056315) (lf 1071978764487606286) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 963877533244899358) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 1080959578549895196) (lf 12819341499) (lf 12819341499)) (node (lf 69825364418591) (lf 1112492472791433248) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 8117414165925346115632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 1144046257351671838) (lf 8523341871) (lf 8523341871)) (node (lf 8121016421) (lf 5903651732698609958920) (lf 8121016421) (lf 8121016421)) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 954855489643642920) (lf 15906250925) (lf 15906250925)) (node (lf 909391) (lf 1135039059975962682) (lf 909391) (lf 909391)) (node (lf 2056437) (lf 8707854071681992327180) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 107214464483380) (lf 10671546503) (lf 10671546503)) (node (lf 16443220149) (lf 1117018061578109028) (lf 16443220149) (lf 16443220149)) (node (lf 6376087579) (lf 806229005090111500) (lf 6376087579) (lf 6376087579)) (node (lf 70926889607277) (lf 8707655920994969059354) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121508719763613) (lf 1144021519011135528) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 1135017067730141212) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 1112518862144634928) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002353) (lf 1062952873400860732) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8265006124671624773776) (lf 1135023667417153620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862469153) (lf 1117024660258488360) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941739) (lf 8707655911099364409352) (lf 1941739) (lf 1941739)) (lf 3490077))) (node (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 1144008873016803372) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 131955624050772) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1071941381091704846) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 900818891721572376) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 1071955127001006092) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 8781650062872800903194) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882882575) (lf 1135014320159031342) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 1144046257217454108) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821469) (lf 1112518862949941308) (lf 17248821469) (lf 17248821469)) (node (lf 141303419248833) (lf 1153042459476590672) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 1080969475228434476) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091627) (lf 8707863076682223829000) (lf 139104396091627) (lf 139104396091627)) (lf 3211569)))) (node (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 12416524425) (lf 783712106733486108) (lf 12416524425) (lf 12416524425)) (node (lf 1468229559387799558) (lf 9298276000423524368428) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 13503584176538449985582) (lf 8707556834106585333772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 96767761850504) (lf 3252619) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607919) (lf 109964048859200) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868629) (lf 1135039061720793172) (lf 16711868629) (lf 16711868629)) (node (lf 974951) (lf 1071960072789655566) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1080956280014962716) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 130853897093134) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 1153009474127659040) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342732825) (lf 1116999922454822970) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697948) (lf 1144024267119116318) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134156258156770) (lf 8707493781512778776584) (lf 134156258156770) (lf 134156258156770)) (lf 3326217))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450157) (lf 864777999537930270) (lf 1450157) (lf 1450157)) (node (lf 1925339) (lf 1144024268595511348) (lf 1925339) (lf 1925339)) (node (lf 141303419363505) (lf 846753701128798220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243039680132513810) (lf 3383707) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1466419) (lf 1135023663994601556) (lf 1466419) (lf 1466419)) (node (lf 16711950489) (lf 806241099449761800) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 6493974574551758274586) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241361933) (lf 1116999920575774750) (lf 6241361933) (lf 6241361933)) (node (lf 12819325083) (lf 8264952078723155656732) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862815) (lf 1112511164489383968) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841401) (lf 990888681219424304) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521223381137) (lf 125357748936804) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575583) (lf 1080958479843557416) (lf 12953575583) (lf 12953575583)) (node (lf 197920146899044) (lf 8117261021547782684680) (lf 197920146899044) (lf 197920146899044)) (lf 3277077))) (node (node (node (lf 7379454317793767399556) (lf 3539287) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 1116985076229275688) (lf 12684992653) (lf 12684992653)) (node (lf 7449731087) (lf 9371900858127027437632) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 8781650055176219508748) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 116561319952468) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 136355549151352) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 806241099718197260) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366077) (lf 8117414153830718210074) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 109964250415148) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 1153018270221000752) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358904033) (lf 8707854098070271393852) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12148121769) (lf 1144031966183538774) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268288176160) (lf 7084360466799689891884) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925347) (lf 8191201120230085984264) (lf 1925347) (lf 1925347)) (lf 3178785))) (node (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1071961176731410598) (lf 109963243552820) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820755) (lf 1035951073020133472) (lf 6241820755) (lf 6241820755)) (node (lf 8389566549) (lf 990879885126008846) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 109964250251288) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 131954818351128) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 98416625664014) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 792721500716531744) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606352326811) (lf 109964250480692) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 7822176178857304195102) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 135804584968272) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506746634698944) (lf 1071986461069115472) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11745435815) (lf 1144040762276560998) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 963880282963492908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091597) (lf 9445804897225986129928) (lf 139104396091597) (lf 139104396091597)) (lf 3424565))))) (node (node (node (node (node (lf 1161947396767301638) (lf 3473719) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 1035923583082487942) (lf 1144050657881211000) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167116) (lf 76971182768140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416605737) (lf 1144013271063314484) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 1117018065336205412) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 846773490995822606) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957989897410068490) (lf 131954482806808) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218715) (lf 103366105989134) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 9445525687243228184608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 8264916051025648255006) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913024035) (lf 135805658841168) (lf 6913024035) (lf 6913024035)) (node (lf 3227907) (lf 9445732885811436437596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3522881) (lf 122887) (lf 122887)) (node (lf 15704899756) (lf 954848892573876252) (lf 15704899756) (lf 15704899756)) (node (lf 876635) (lf 1080969475362652206) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 8117288045344570212364) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1144019868133081152) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868617) (lf 1144046261780856928) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 130849266335758) (lf 2023639) (lf 2023639))) (node (node (lf 6241361947) (lf 1135014318951071772) (lf 6241361947) (lf 6241361947)) (node (lf 9150449853405299277976) (lf 8264916049926136627228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690034719) (lf 1112492472388780058) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358985951) (lf 8707863089876363362336) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756950164884652056) (lf 963877535526600768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 7449927779) (lf 846751500762988552) (lf 7449927779) (lf 7449927779)) (lf 3293453))) (node (node (node (lf 110510650499205) (lf 3342667) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417357) (lf 131951999713310) (lf 1417357) (lf 1417357)) (node (lf 129757137707148) (lf 1144024268998164538) (lf 129757137707148) (lf 129757137707148)) (node (lf 140753663541424) (lf 9445579719443640451084) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5838725143) (lf 3309953) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 1135024763506229334) (lf 1482931) (lf 1482931)) (node (lf 1117015867253129368) (lf 1112518859460280328) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980598971) (lf 8707583863400931000346) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638235) (lf 109964250382376) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 9298023790048298139676) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 846775148047990832) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023611969) (lf 8191345257408394657840) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454621) (lf 139651400097918) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 1035937876733116456) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 720650712538939400) (lf 7449976939) (lf 7449976939)) (lf 3490073))) (node (node (node (lf 147336437276682) (lf 3342685) (lf 147336437276682) (lf 147336437276682)) (node (lf 26941189316623) (lf 864785696119324716) (lf 26941189316623) (lf 26941189316623)) (node (lf 22549241934) (lf 9371954901322555981888) (lf 22549241934) (lf 22549241934)) (node (lf 2056371) (lf 720660604922314766) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598984) (lf 16107724944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023609) (lf 1144052853481914492) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 76973800554508) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672121417788) (lf 999883785980477466) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18144022454287) (lf 1116999921515298860) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 1080989265364287516) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976316379168) (lf 1112510066856788028) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224751809) (lf 9445732868219250393148) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15369412741) (lf 1117015865977405536) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744829) (lf 7822257251347178405932) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792478765) (lf 1062924286098538504) (lf 68726792478765) (lf 68726792478765)) (lf 3391779)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 810731505474502680) (lf 3825541129) (lf 3825541129)) (node (lf 21744091220) (lf 9371909854331165917228) (lf 21744091220) (lf 21744091220)) (node (lf 9298226494919463764140) (lf 1071933684510212108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417976457) (lf 3309935) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381414440) (lf 1008908580776837178) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376054867) (lf 1144040762612105318) (lf 6376054867) (lf 6376054867)) (node (lf 16980549813) (lf 1062946276330831886) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402579759250) (lf 878288799225069596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639529) (lf 1080950782456741916) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218701) (lf 16576544782) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131196) (lf 8707709967489032486944) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 1144021519816441908) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 6862999530218191224862) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 1062970470351863900) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 91269532549255) (lf 3227973) (lf 91269532549255) (lf 91269532549255)) (node (lf 1417261) (lf 1116978479159509020) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 8264979113515059462196) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017710) (lf 6936768482219049484300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007385) (lf 3219847) (lf 3557007385) (lf 3557007385)) (node (lf 132503030800529) (lf 136352864796792) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950549) (lf 1117024664419237990) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 1071977664975962126) (lf 16712114361) (lf 16712114361))) (node (node (lf 2214830093) (lf 878300893987373086) (lf 2214830093) (lf 2214830093)) (node (lf 11585104751533025091634) (lf 9297933718055750565916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451415) (lf 1112510064575086618) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 9445795903220870905888) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910173) (lf 131954483134528) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 9371972897029367824414) (lf 4228341791) (lf 4228341791)) (node (lf 135255434215590) (lf 1062924286097997832) (lf 135255434215590) (lf 135255434215590)) (lf 3244303))) (node (node (node (lf 110511187435657) (lf 3260753) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218125) (lf 774711504548495400) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 1080987068354265146) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 1071933684510752780) (lf 1007699) (lf 1007699))) (node (node (lf 14429659287) (lf 107213659177000) (lf 14429659287) (lf 14429659287)) (node (lf 4094107701) (lf 1135030261064368224) (lf 4094107701) (lf 4094107701)) (node (lf 6241869851) (lf 98415686041612) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 792718202181648410) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 131954482937896) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 1035937875927810076) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 999895880608145456) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926620958785) (lf 9445795912016963928112) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7084274890716363292816) (lf 1035944475614822484) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 1080980470076440616) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040960235) (lf 6936768480020026228744) (lf 16040960235) (lf 16040960235)) (lf 3244315))) (node (node (node (lf 86321394720901) (lf 3375457) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112670088899641358) (lf 131952939237420) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430150867) (lf 1144046259633373248) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 990876586591076366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349897) (lf 878287699444989976) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 6346391613663047041048) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 999897532962947084) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 8191345245313766752282) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 17044242358287) (lf 954870335063883822) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899516968988) (lf 9150620974244193681436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821471) (lf 1112511166368432188) (lf 17248821471) (lf 17248821471)) (node (lf 141303956250849) (lf 999920069864292432) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 125356406538372) (lf 131956697751652) (lf 125356406538372) (lf 125356406538372)) (node (lf 106115557105825) (lf 9297996777246626889772) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639378441399517228) (lf 8707854069482969071624) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408175)))) (node (node (node (node (lf 9463472261) (lf 3195197) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 711654512695427100) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328774) (lf 1117024660526923820) (lf 179226167328774) (lf 179226167328774)) (node (lf 69826438291503) (lf 693631313797922828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87970662154376) (lf 3391859) (lf 87970662154376) (lf 87970662154376)) (node (lf 97318524493969) (lf 1116994971833925690) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951382) (lf 1144052857240010876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 990895278289027086) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 900812294920142876) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 135804584968206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872510601273245884) (lf 999887084515360800) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342749209) (lf 1008913531397734458) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 8265006123018195828766) (lf 139100905906333) (lf 139100905906333)) (node (lf 958565) (lf 1071986465699643500) (lf 958565) (lf 958565)) (lf 3211529))) (node (node (node (lf 145138219417609) (lf 3162439) (lf 145138219417609) (lf 145138219417609)) (node (lf 59927477723149) (lf 774706006990356510) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 9298023803242437673012) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 8707655913298387664908) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1243022086335823890) (lf 3441021) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 8855234388183685070992) (lf 1026937272937513044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711852185) (lf 98418102820912) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 1071986461069115406) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521677) (lf 1008913529518686238) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 6862999529118679597084) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 98417028759584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881518900173848766) (lf 8191201142220318539824) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910161) (lf 116561655914580) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 6913040425) (lf 6493947543058389352456) (lf 6913040425) (lf 6913040425)) (lf 3178773))) (node (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915728511117) (lf 963862688898400296) (lf 103915728511117) (lf 103915728511117)) (node (lf 647183) (lf 131954818678848) (lf 647183) (lf 647183)) (node (lf 2007267) (lf 8781641047976964751372) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 107214867136570) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925874) (lf 1135032460087623780) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6107586587) (lf 1112473779751305228) (lf 6107586587) (lf 6107586587)) (node (lf 70926889492573) (lf 8781442897289941483546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 878300894926897196) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 1144024266984898588) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 1071955129416925232) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 1071960072789819452) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8265006124671624741008) (lf 1144030866671910996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96716463925156082222497824) (lf 1135039058768003112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943843) (lf 9445525674049088651272) (lf 16040943843) (lf 16040943843)) (lf 3408159))) (node (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 837765197866680366) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1135023667752697940) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 792721498568917006) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278472) (lf 878300893584719896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023591) (lf 9150395792063801491480) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 1112519959240359948) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 8781713113267584204826) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614550798358) (lf 1144021519413788718) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 120958292295760) (lf 15101304993) (lf 15101304993)) (node (lf 9482770506747171700960) (lf 1062971565098647632) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 6912548903) (lf 131956831969382) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 9150449846254446313516) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127639781) (lf 8781650052977196253192) (lf 139104127639781) (lf 139104127639781)) (lf 3309873)))) (node (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 810733704497758236) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646728) (lf 9372062976718496792620) (lf 1646728) (lf 1646728)) (node (lf 140203907735787) (lf 9445426597056309575692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792721505079361672) (lf 3375481) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030849681) (lf 1008911879311720512) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150809) (lf 9150621006130030886998) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 1153024867290284046) (lf 974935) (lf 974935))) (node (node (lf 33537319477275) (lf 1008913529384468508) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 9150341751067296202780) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 140749501890574) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747998) (lf 8191345248612301635616) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53328528777241) (lf 1135014320964337722) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401632412) (lf 9150539910550412492830) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 9445363544462503018504) (lf 1892455) (lf 1892455)) (lf 3178765))) (node (node (node (lf 92919001325703) (lf 3162443) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025453) (lf 109961767157790) (lf 12685025453) (lf 12685025453)) (node (lf 1053962173398220994) (lf 1080987067951611956) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 141303419347121) (lf 8117414146134136815628) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243039680132513816) (lf 3408255) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 434227) (lf 1144030863249358932) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 98415418146824) (lf 16711753881) (lf 16711753881)) (node (lf 8255266875) (lf 6936696432321592819738) (lf 8255266875) (lf 8255266875))) (node (node (lf 6241624093) (lf 1135014319085289502) (lf 6241624093) (lf 6241624093)) (node (lf 138001528610971) (lf 8264979100320919928860) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579551) (lf 1062947929088426016) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841377) (lf 999895880608383024) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677893785) (lf 126457260564582) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 9371720700947792756776) (lf 17114341567) (lf 17114341567)) (node (lf 197918938923048) (lf 8191047997842755108872) (lf 197918938923048) (lf 197918938923048)) (lf 3326229))) (node (node (node (lf 106507) (lf 3178845) (lf 106507) (lf 106507)) (node (lf 15906349229) (lf 1134999474738790440) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 1080981571198697536) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 9445732841830971326476) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 117660831580246) (lf 1677910025) (lf 1677910025)) (node (lf 1515699) (lf 138554572406908) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 846775145632071692) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 8191201130125690634266) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 1008913530458210348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 9371909845535072895004) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 103359462211635) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358904001) (lf 8781641074365243818044) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15369412777) (lf 1026943873429831776) (lf 15369412777) (lf 15369412777)) (node (lf 96718788228421268019740704) (lf 8264952087519248678956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2056427) (lf 8707709954294892953608) (lf 2056427) (lf 2056427)) (lf 3211553))) (node (node (node (lf 918828891648401540) (lf 3195245) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 954862086713409588) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 131956429357152) (lf 696403) (lf 696403)) (node (lf 8389566517) (lf 999887084514967566) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 954870333587488792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 1144024266716463128) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 98417028366350) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 8117360113933724549152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326807) (lf 954870335466537012) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399599773) (lf 1080956280149180446) (lf 103916399599773) (lf 103916399599773)) (node (lf 1859683) (lf 129754385449040) (lf 1859683) (lf 1859683)) (node (lf 9482770504547611443392) (lf 1153051255569743952) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15503532199) (lf 136355549569144) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 1135017068803883052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091565) (lf 693631310173945868) (lf 139104396091565) (lf 139104396091565)) (lf 3522869))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 9371900847131911159852) (lf 1859779) (lf 1859779)) (node (lf 9298240007368016167084) (lf 990868890009583628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369121227842879528) (lf 864793392700719162) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443482325) (lf 1144039663100477540) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 96762392346638) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 1116999920173121560) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 5369126926) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 846764696245076000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581619609754) (lf 131954483036212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472885) (lf 1080958479172468766) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 140749501890640) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 8781713149551467921500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 128655344124076) (lf 1008892088102420508) (lf 128655344124076) (lf 128655344124076)) (node (lf 1486246157188972554) (lf 1144024268192858158) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 132507191861423) (lf 8191075021639542636556) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 945853788618670227) (lf 3506553) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030833297) (lf 117661167124566) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430052505) (lf 9372081019704308629600) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 140746078945294) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1144021518205829148) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 8412490002516081475612) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 98416626106394) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 8781650066171335786528) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 1008913531800387648) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 1080989265498505246) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 74772159512584) (lf 131407143526567) (lf 131407143526567)) (lf 3326221))) (node (node (node (lf 92919001325701) (lf 3178833) (lf 92919001325701) (lf 92919001325701)) (node (lf 1941677) (lf 1116979578671136798) (lf 1941677) (lf 1941677)) (node (lf 1695823) (lf 8412670162993851039802) (lf 1695823) (lf 1695823)) (node (lf 140753663525040) (lf 990868890010124300) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10268893331) (lf 107212585435160) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 1144031962760986710) (lf 1532083) (lf 1532083)) (node (lf 1117015867118911640) (lf 1153019920025387016) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816747) (lf 8781370839695903424538) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 9371810766343270563868) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 98418102501424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590881) (lf 8707854091473201627184) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677861009) (lf 963886881576763476) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 131954818482216) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 8707583853505326350344) (lf 7315742819) (lf 7315742819)) (lf 3522841))) (node (node (node (lf 147337511018506) (lf 3211615) (lf 147337511018506) (lf 147337511018506)) (node (lf 34637904994319) (lf 109962706681900) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580942) (lf 9150611986836148224064) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 792718200033984526) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 136352529252472) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 900805697581842456) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 135799081926668) (lf 14698569883) (lf 14698569883)) (node (lf 114852565098911132447113276) (lf 1062934181703188506) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52229017165851) (lf 1135014320024813612) (lf 52229017165851) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 9150611967044938924060) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101321437) (lf 999902477677985843) (lf 15101321437) (lf 15101321437)) (node (lf 141304224686305) (lf 8781713131959281877052) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 98967590600836) (lf 1135030264486920288) (lf 98967590600836) (lf 98967590600836)) (node (lf 106115691323553) (lf 8264979109117012951084) (lf 106115691323553) (lf 106115691323553)) (node (lf 68726792429613) (lf 1071931485487497224) (lf 68726792429613) (lf 68726792429613)) (lf 3457315)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145800) (lf 1008889889079164952) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 21744091220) (lf 1080987067414741036) (lf 21744091220) (lf 21744091220)) (node (lf 9298240007367613317292) (lf 1152998479010840588) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316510998665) (lf 3342703) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783085) (lf 1026922979286351930) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 136355549610104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 1071953475719790606) (lf 16443547861) (lf 16443547861))) (node (node (lf 981871590655615122) (lf 878294296783290396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 120958292295694) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8781496943784004911136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18144022470681) (lf 878307492936286266) (lf 18144022470681) (lf 18144022470681)) (node (lf 103915996946589) (lf 7084360459103108497438) (lf 103915996946589) (lf 103915996946589)) (node (lf 827491) (lf 1071977669606621276) (lf 827491) (lf 827491)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 1134992877669023772) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 900825490670485556) (lf 1925325) (lf 1925325)) (node (lf 8855513644349823500462) (lf 792710505600253964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491033) (lf 3375485) (lf 5704491033) (lf 5704491033)) (node (lf 132504104607889) (lf 138551888052348) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239449) (lf 1135043461646352504) (lf 15101239449) (lf 15101239449)) (node (lf 17249018041) (lf 1153042459476590606) (lf 17249018041) (lf 17249018041))) (node (node (lf 4093911069) (lf 878307491057238046) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665754) (lf 9371720694350722990108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938719) (lf 1112511164086730778) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106334) (lf 9445804910420125663264) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954589) (lf 1116999922857476160) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 1117024659587399710) (lf 8523341883) (lf 8523341883)) (node (lf 135255904018598) (lf 1071931485486956552) (lf 135255904018598) (lf 135255904018598)) (lf 3260687))) (node (node (node (lf 110512261177481) (lf 3293521) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685025453) (lf 837761899331797032) (lf 12685025453) (lf 12685025453)) (node (lf 5436465167) (lf 1080990366889197626) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 1152998479011381260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 107213927612460) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 1144037460319125600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376087635) (lf 76973800013836) (lf 6376087635) (lf 6376087635)) (node (lf 9372081034554964132026) (lf 8117360110635189665818) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914654638221) (lf 1116999921246863400) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 131954818383900) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 999897535378866224) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421270592) (lf 990895278289190972) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8264866511433774596240) (lf 131955624009812) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567473) (lf 1080989266169593896) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 792708306576998408) (lf 15906726115) (lf 15906726115)) (lf 3277083))) (node (node (node (lf 112709673787525) (lf 3408225) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328850567662002214) (lf 1116987275252531244) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 9298276011418640646208) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 999883785980035086) (lf 2007157) (lf 2007157))) (node (node (lf 10805780617) (lf 878288798956634136) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 6641539518842936737816) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 1112511163147206668) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768189) (lf 8707854079378573721626) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 34636696870927) (lf 1008913530592428078) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187765) (lf 1117024659453181980) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 1062952873400696883) (lf 15101321377) (lf 15101321377)) (node (lf 141303956250817) (lf 1062970465587003472) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 125356406571140) (lf 1117018065000661092) (lf 125356406571140) (lf 125356406571140)) (node (lf 141300197728433) (lf 9371783753541599313964) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788191944845590572) (lf 8781641045777941495816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457327)))) (node (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 12416589993) (lf 756690508969213980) (lf 12416589993) (lf 12416589993)) (node (lf 179227241070598) (lf 1135039059036438572) (lf 179227241070598) (lf 179227241070598)) (node (lf 13503584176538450182222) (lf 8117261023746805940236) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 96766755176584) (lf 3424627) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030849705) (lf 1135009370343440442) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255893) (lf 1080989269122383956) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 999902477677985806) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 109964250284060) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8412471988117571960860) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 129754385448974) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 1062937480238071840) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 1035935129162006586) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 9371810767442782191646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 630578715562180616) (lf 15906676963) (lf 15906676963)) (lf 3227913))) (node (node (node (lf 84122371432583) (lf 3211591) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351139265865973805) (lf 810734804009386014) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1794243) (lf 9371810779537410097204) (lf 1794243) (lf 1794243)) (node (lf 141303419363565) (lf 8781442889593360089100) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039678521868306) (lf 3539325) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 8855301943827497320592) (lf 131955623592020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950537) (lf 806221308240166920) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 1153051255569743886) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384602653) (lf 1035935127282958366) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 7084360458003596869660) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862871) (lf 135800424103968) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 8707709976285125509168) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954577) (lf 117661167542358) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575611) (lf 6862963506918730334248) (lf 12953575611) (lf 12953575611)) (node (lf 8121016361) (lf 6936669400828223897608) (lf 8121016361) (lf 8121016361)) (lf 3195157))) (node (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812916909) (lf 1008898685172187176) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449862223) (lf 1144024269400817728) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 9445723834631716569100) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 107215269789760) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 131956831551590) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 806232303625043980) (lf 8255135771) (lf 8255135771)) (node (lf 70926889492541) (lf 9445525683944693301274) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 846764701413228684) (lf 878304193461829676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 1080980469271134236) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 1153018270220443696) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969585) (lf 1153024867290447932) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8265006124671490523280) (lf 1008923977362178134) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288241712) (lf 1144046258022760488) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846282987) (lf 846751502105542664) (lf 16846282987) (lf 16846282987)) (lf 3440927))) (node (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 837768496401563700) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 1144030867007455316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 846764694902669326) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 878304192119652376) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 9297969744653746339864) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 1153019920293822476) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 9445795899922336022554) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615255) (lf 878304193998700596) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665325) (lf 9372062967922403770396) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345474209) (lf 135804450734160) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770506747171700928) (lf 1071978764487606352) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 3154436131) (lf 1117019164512288870) (lf 3154436131) (lf 3154436131)) (node (lf 141300197630113) (lf 9298023798844391161900) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091621) (lf 8781713103371979554824) (lf 139104396091621) (lf 139104396091621)) (lf 3375413)))) (node (node (node (node (lf 73735) (lf 3375425) (lf 73735) (lf 73735)) (node (lf 828759099802173576) (lf 837755302262030364) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745551) (lf 9372080991117006307372) (lf 745551) (lf 745551)) (node (lf 140203907735783) (lf 6493974566855176880140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 131954281414720) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255881) (lf 1080989269927690336) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 120952453726222) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521691) (lf 1026927927893983260) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 9371702679952213475356) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 140754065293326) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 8707854082677108604960) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293661) (lf 1144021520219095098) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298010295745849426076) (lf 9298113863140357341214) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 843875) (lf 693629111150690312) (lf 843875) (lf 843875)) (lf 3195149))) (node (node (node (lf 110511187370119) (lf 3195211) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686285) (lf 963857191340261406) (lf 11879686285) (lf 11879686285)) (node (lf 15906611405) (lf 1135039059573309492) (lf 15906611405) (lf 15906611405)) (node (lf 140753663541484) (lf 8191201122429109239820) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 1008923973939626070) (lf 483379) (lf 483379)) (node (lf 1117015867253227720) (lf 135798813491208) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 720660608143589402) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569869) (lf 1144021518340046878) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845856923) (lf 1080966175619760156) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 1112518861070893088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841345) (lf 1062946276331094064) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863938201) (lf 16107765955) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 7822257249148155150376) (lf 12819325103) (lf 12819325103)) (node (lf 197920146898984) (lf 8707556831907562078216) (lf 197920146898984) (lf 197920146898984)) (lf 3375385))) (node (node (node (lf 122891) (lf 3195229) (lf 122891) (lf 122891)) (node (lf 15906218125) (lf 1144006673993547816) (lf 15906218125) (lf 15906218125)) (node (lf 15973728463) (lf 1080987068756918336) (lf 15973728463) (lf 15973728463)) (node (lf 2023603) (lf 8781713105571002810380) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 123158389719136) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 139654084034686) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 1112492471449255948) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 8707709964190497603610) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282651873420) (lf 1026927928967725100) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 1080987066340999196) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010214945) (lf 103366106153020) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358772929) (lf 9445723861019995635772) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15369314437) (lf 1035951072684589152) (lf 15369314437) (lf 15369314437)) (node (lf 96718788228420168508112928) (lf 1080962878158569516) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1941613) (lf 9445579717244617195528) (lf 1941613) (lf 1941613)) (lf 3277089))) (node (node (node (lf 918828892453732493) (lf 3244397) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941189365801) (lf 1008905282241953844) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852499029) (lf 1144037464077221984) (lf 7852499029) (lf 7852499029)) (node (lf 7852433461) (lf 1062937480237678606) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590831888008332066826) (lf 963877532842246168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 1080987066072563736) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 135800423710734) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 8191147090228696973344) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 963877534721294388) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021037) (lf 7084324430306089467934) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 129750358917200) (lf 6913040483) (lf 6913040483)) (node (lf 9482761497348356702400) (lf 1153052355081388112) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 11745419399) (lf 138554572824700) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 1144024268058640428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507057627309) (lf 720652908340822028) (lf 132507057627309) (lf 132507057627309)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p35043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24540898517087a029434590eaa13b115422484211c0a3a8c73c8ea704661b5c839909c910721f445690b0893711542248ea308a611542288449088e1084118849b0bda21ec44088ab11161f2440b8883088234346848ea11d4a39e426c90a5079a058c097904306d639ac193814b0226146c00880a50df243b2441c4210462126c2f6888310d61e9422a84491c0a427473c449b88a611542288449088e1b4487a84411d423a9426c849aa1eb08c422a84491c0a43d473c51038b263f22880c87d115a21223dbc8ad0f6d43d609990f4a1ff0bbc1fc4fc79f8e40ee2c9903aa1fb226c3dc50fb8f9222ac41448579146215a87cc5dd21ef176c33650f5884601a43d290f390d6220c2108fc6a1e31f2445587daa1531c9c854505d89b24172877c5730a351f8640e87e089374294393851b0a2a14fc0a580d503020eec24d50ed887a43ae2eb85d50cd943a61e681a6a1cf0a24131822a8937126c3bc50e5864e08aa871c17b213543862c682cb03dd229626c90a5114a151286fc01900f54376008843ca1b70c9c11450d989ca0442844c5712111435e3968544a1ab19543308712a1a71c9c31850d1921a06d448a50cf8d021c4a866c0192165432e203866ca1931764863c245044920564568814a18b21f42f650c386360fe2860c54f09fd41de2119076a17f02840818345016942f60048112a17710ec11550ab803242aa85cc4e5022942de1228222a16b222c40b47a7903a1e9a84ec4232139410e211841f208542ce12280808fbf222c3ef50b18fe60a22842c423083e4212857c8ad10bd4216842887aa15b176421e50ab848a079a854c56d0a89429626c87272149429e26c90a58ad21512851c5d904491cae2b5844102a213642a285170a361cac850c68b0e19427e2ec822aa13b04cc034509b89ca043a84ccbf700e22a8a84bc15100f54256210907ea1271a94350853ea1230ba433485aa8b7b16f4205508f82a6075a846c0670f3a22ac3e481212085422e19a8110a10f046c84390648f9f222c3e750898e4e1512377c6ef0df619b2843c79d210b22ac3e49042a107090c0f5508184ea089283fd07300cd41f612782b0a0f71b7411a813f20f317b483bcf9b00d10fa61f483f505f141d61648012a0e73e6c2f6507184663f4e1058fd2a0df1dfc3128778a0db21ac3fa506b90a22194231841f09f941a60049067888602027dfc43f1f7d419602e812d00c9418e2ad84688a8f21ac44145438a8e10cc2a14623886a10ec2a0461d8c46187421e4ffd8d420f0c7fe47338d421cca1bfc37f0d8a1c32830c2c5062a0b5282fc0310f531ea44558792a0bb15ac28d4845908a109a82dd03d109141663d3881d10a1407e1de83fa8f2f226c3cb48b9a03e22e282bc7ab20ab22b443e50538d0a0c82828c3bd0eba1002197c2bf01f20cba827c2bf065d413617182df03011ac645d88b886431a7c19086b0a097134c0b880fea0930bbc2005047838a0ffa822c1c107fd410e05080fea08340cc033503f8f5640f6456882aa0773f7420550399f3e1e7281bc065206b1024819c7a7103a20ca818c83911361eb2412c825104e22da3fdc8a30ff5202645d880883fb07f42d6502f85de03d2816c69f0d613fe634f8ff8a05703bc0e85029890a19b2813c69f06423fe2812c319077a0aac1fd4853a03e214a7ecc17505b63f643eb47fd827a385a3c7c78f0ff9408e35086bf0e5d4086162838706221a3416a4fff8d463ffa80fc8bb113940762fe8710a037208c450c8a311414066344870ea02f03943c688a6914b1afc38647e98fd222444525015858a0c4416a50138bf207b20c3c7f9113d060e0c182ef030d40461538646a01f0494708500d8f3e402e45687dca0131a242fb859b0cc21c2a803c68d0e1d40163c78824a007161c2cd47c391461f0a800c69f0d063ffc17086b091271a7c34383170d611e463c888930c9d3ffe2c385ac8ff322cc3fc4ffd8d961cca3ffc7910ffe0b6a7fdc2010c4216ba7fcc6810d613fde33282f88f8b1afc336478d8f1a1f127fac2c70d421b2c3364ff387563fc635b832d857e0cb27f7c8bb10a53fb635f87309fd7174c1124fe9816e20bc3ddc88b0f751c5626f810e8e231c5432987109fcf1a2c3894fa7874a0f74201c2db1f4e207a1ffc40305be0ffa7f2cc69195e1cfc6584fe38d1e166a7f0c75f077a1cca43bc31f043d16f641885bd0f131e2443b4fdf84be110c00c807c9fbb21fc416c89b10593f6e17683fa9fb3228c4014fd784a201f23f7c8910fdd3f560fe85ae9fa7019c7e8c2871f9f1e7c45687f29f9b082c1434fcb8b26102a7e4c0670f0f1e843c3882d08153f1e2c985ea9f8b0c441fe4fc38f463f0644588629f7f174c21e4fbd849a18227ddc4e10cd93ee60128fb784d2021a7dac4e50879019e02e80669f67007c019408780be021a7d8c31b08013ebe247864f10aa3eb645988949f5722ac41a4fa985b61fdc7d3c8bb0ffd3e9601280869f471e747d0c8ab0f51039e07382f89f3f22ac3e44f9d8f9622b43d54f9b910621ac3d24f9989e619ec371487390ea21ca7cbc3a3057e0d1c1964f9588d6123a7c9c6a303fa0be27c8c3c30d960d02656c3a703320f722d8c2010b612f4e65685b517a53e3e24a80cd098d327634d869d1939308e1d183a518453e3617e834507ad2bd617e830715e9) (ReplayFast.packedGroup 6 0x421a451c6a51f1d226e224913291331124232489788ba422244ac45d21ad2246030904a86570afc195448f8d3a123a443c69d1f291aa634b86a88e431a64390471d8d321c7238fc6990e3d0cc615f8330820b018408240fd80c203f2081c061020521e62d98c8e81ff018407f408980be0222167c2bd059d020e02f80828117017c045408580be021243ac3a31f19019602e806480d7017403548278892446240ec45d2149204e41388128f8f209c3e3464f9146193a3f3c8a30fcd1e2e40e878a9037207440d47d1903a1f423dec81d0f791ece40e87b2900b22b44024005915a001242cc87510b11f4e43a87d283b322440ec486b916622523c1c8b30f05210e45988b0901722cc40547e391761f8a420c86b1189206643588188f0b226c3c24839913620e2401c8ab10051e064558780907f22ac443464f912e193a41ec8990c9d172e43c85ca884f210c21348079082109a402c83f084d200e41e842685b7201c16d4801900a0b6a3f3c80305b51f9640082da83b31f9c0ec47e38fc607623c1c7e503b100163c180048f171e2c00247858f0a00123c0c78100093e9622a805f1f4907f635181fc9fdb1a847f64ffb8d463fea812c75d20493f863508fe09fab1a8c7ea472f8d421cba57ac30915e91cde35087368e631a843984477880a11da39ac6a10e69029e16480a685ab0b1416a45ad8d4616b22d8c6a30b6116a635185a88b571a8c2d545af8d4616ba2c5c4070b15125635284948cbf197c84851538ec2409a8a8c2471fd5327634b8c9c911711e428b4869911621a2846c05d2119453e11d8224a29b40f43ca514b847607aa8a4c1e70d22405288dc4dd2235451e2c681ea906b3cc489c8e3b106a3a4a8a2c4290866145a446c86b1119450e11d81e8a2831c6c30d513f87e644c241acf53004a3cc47e59103105208b445588352102105c2d08f54a27b1b14114513b80be1e543d58031010a036c0b181cea26300a48985139812211040a8823f00fd44de00b821903d5448e0499122a26b168420b513380ba447a893c08d224d44c601582f8a25f1194424882b915a20ac7e550978122110484b512d8b8a186a895c45d09b215ac2a0512988163f742f5512788820544892c01500f5448e077821900b11e6e40e879aa23f447c2325121828e1c5288fc8490f3e019202dc2630449016602c800700b542062ec9080a23b1b7427f4fad85b6193c7d68800a237136c336511988a2114c7bb50cf8ef6433c3be47cb915a1f2a88bd117025604dc75f51179e260474771500b803207b242fd00b10bd445688a8e211c26047c71e5115a22a046c09a8edaa22b3c240948ebca2231e543cfc8ad0f3d442e3cf88ad0f2a42c287fc40508793e461638f90a18b269c4d98741135d218e431888b105d42fe312909e9c3342fc728812b1c3142fe093813f1dd942163648732a0f31b742f64fcf8416019c7e7828ca0ef3f3c144472b87761cac0c4487f863643fc07a4341858e0f041a0487d90fa04cc08e81371c2d21f643e813f0256384243ece25024e3b022ebc6610bae16b431a4817829606023fac6250a891f2616383408e570b8c1fc449b915a1b4486244238f9202dc45587b482030f34144406988aa1124749849b08aa11442248ea11d461cac0bd8e6b0246112422a84511d4205ec7358163046210840348e9f0dba0402034c44908aa114475084531d4a01a40bd8e6b02c608c4210844102a241743688101a10a17b2034c17b1cd6058c11884211c0a41dc2f68423083e01a43d2879d10d622ac3fa87c902020c9c1a582890f73098c84f472b88a611542248ea508a23a8424d84470f7204e4702872b027a3a7a3dcc45508923a8c11884531d4a1144750849b088e108420f90791c0a1cac74f86dd0bda21ec43e887f110222ac456889b11161f2441a87f30f72205c43184ff0a96444488590bea22703bc0ea50bf8892115422384511d42114c75291111cd6152c85f836b064e176488450bf8846107c1e581d501b642fa888c14309ca044484483271d4e443e1e7836aa217112422a84531d4a442c75383cf0512443613190c8a217112422a808d1b4e007c2298ea508a23a8422387272112150c21d84e30916442c31a859d0831442e68482790682442612282288e57429439550798462108c210907920f63a7a83cc4470846108485290791d4d441e2ec8226a20b04e409e8e46a1eb074c0e7831b07f541e636b9078a1cf108c20f90e6a1db051c77550e78142040a858c20b1f6542760388a448937112424d909988aa3a4a44ac8950c9d126e22a845108923a84224849b08aa3a8a452d0991689126e24d84550892108420f8231114a0f3484e81631d3e1b7409b85ed10fa2204456888b0fba205c431836d0a0202c40d1509d879a08c422984550892111c210841f025e3a7c75286dd0bda21f444088ad11161fcc40b886306d613fc193854b0aba3a9c39385450876439a452c455089239e23ecc8750fb1126e22a845108923a842b3845308aa1144224827d088e108424d83ff213a3a847528ea31cf23a9c11883cd0dae17b443d88811156222c3e48817114a058c09784510892115475084d908a63a946848d0d0882111c1b58327208642c473548a589b211042a290ed06d6045c28d85170d162292876c441064e176484f843d0c4a26b2858c14b168a)) (q (ReplayFast.packedGroup 6 0x35746b0801d23263cc48c78ed9021e027c3fa8805108a200c3d587bd0f1620a404380b722da099c13280dd01c6164484847f5885e10b421484ed02e638ec7a984cb22c23d447ab87110daa2dc45178075044a15bc3fa5193880605cc8cf8e3a906b4674217918d02e638ec7a98117028601dc76c84cd106a464c8cbc4810f9a3e7c416885d0bcb45b42f085008bc712042f285e311631404431916c906b3d4c201918d233a045c0b98e3b00ee050c76c80a1099a01cc02f842d106a22c440187d110f622448cb8f51112e3d5a8d4d0fb22d9469e00e9194a34b1b547ab519d9d2605cc71d919d1bae005404691a3848a01f28d0c3cb03a1467e11f9080a33b05cc71d90cd003a100c2ec918d02e638ec08b81431db209148ca519b822e43327dac45d1f69466604387b120da0a1a8c7c4cd00be201442287ab231e098c04351978daa17b28cac22504c6021c3d587cb2327436c8af5191a21208941318327010e3e74081518f8fa243948af518d82e638ec7a79189888246160a890cca1bf110486f517ba29a102a8bbc7ab0f9645ce05080fe8807100c7494fcd8032461a41ac1731c76050c76c806122e5100e7aa883502e638ec8bd8f3122ee3f342019179848a45e28c1d13100a53f3613481731c7602346eb91330f6241b47e64403a30645dc7aa917b1e623d4c41a85c502e638ec0c684031db246148c48dd6a31717ac7eecfdd22d9462600a9187848a01e28c2c26900be44cc3d58a1b1432201411084c90221100e7aa8f3104d2017c2e28d5d1ac2133440288030f561fcc43d85ed0daa100a8c1cf531eaa20d48bd8f3122ee05cc71d81431db209a405084cd00be17144028845100622243e8887b0c36457c44885ed0d760ebc36a832d22ce1c828c0c8050f5545de7aa917b1e6220d47a985c502e638ec8bb808d1bae44cc8bfc82b0f5545f611f8078a2f73d4c2e2883502e638ec0488fc722ef05cc71d822d22f2017c8bb5179822e01fc03c842d0012043c0928ed8a2ef05cc71d822d22e645d600c8078a2e73d4c0b98e3b02863b642668481100620a442e916d0bce1402458c8450992133476c8143021e002403c483582e638ec7a9818d1e9e449c22081511bae20d413491330f561ec482a91730b8a17b42f58679116145ce116917180320202899c01d1f6d3f3e04983f7039921be1fb809303a905ce0b98e928b4f18d42a1841b8b3a122c20d417388aa05cc7a78f5322663f3c43785a722c545ae131914e90df3d4c8998fcf02e63d3c4379162a2cf204c4614fcf84663f3c798486f82e63d3c09d91668ac721ac4378562a2cf459c7988f5304661e8c7e087a50a8e05cc7a7916b0bda10942408500a2d73d4c3d0882d02e63d3c8b585e122d945be27288968807022404382870512008c01083a7060a100c1ec516d8902103a8b5c1731e9e44cc7a986d51eae45843d3805d1089459e899817322ce3d4a8b4c7270ef5459e02e8f4f1f9e459c2e18275229d459e3d285470f4e17b436a8f57108a458626484cb112e3d42899c1731e9e3d4c7aa9133027645840325165911a18628b0c5c500ba1e748b091651db145860bd9160a2c704ec03551339ea63d540b98f4f2266455c2e29162a2cb133440151638f3a01742b791619ea2132c401515f899a45760508102a2b7186441dc88d1075456600b9158a26744cc7aa51598432014a889c093222544ce7a981731e9e44cc8abc13b00c9455602d8fa4a27f0f9c89f5133804a171402e87a50f3a22347d5880309963d442d0861708361c5c86bc48b0a8505ce749845502e5429600e8084a11308cc0334fcf845a4202459c01d010d05ce0b98e92916322348368289050e186c1d483050e7e1ad41ec8895904a1b8a0b9c8b100ce05cc2d3c1630f3a126e7d090d682e715d445890871ea622c441a849b1ea242247aa817309be3b640b8808904c6019c3ce909f1f3e169a0b9c8b100ce3f3c4588835112a1e94836817305120f2c81541738f3a3e7c7a988b1106a126c7a890891eaa098c84f85a702e63b622d3c3271166134c0428003020905ce41a82631ea622c424d8f5121123d5484f85d904ce09943ce8fab1f9e225438a833f0676027c05180a502e600942d382fb0c69169e7fe90a50c5e0bee2ce841682e717643d285470f3a01746af8d5d1ac2358c214851b0a2e1b4434580250be217b43368781010a16342e3858b0b4e05cc0ec82f905f620027e7c8b1106a09f444a80631bae025c0e983cb1f9d42268448066a10f44643d5449b8ad613647a98895116220d424d8f5508ba1504033879d1f56421a24dc4d90ad6171424d85450e2e231444491198f3e019a24dc429206e417424d87aaa1af009404250a58eba40aa848c1d9100142263ce8fa10f4a223402e85c504d2231404485311005421e245904b804a105281bc45d1eaa3e561348fa49f1f05c44488f8d80060212462c5c504d2186a45dc82d1f9522ce0b180f702e23e447a8856b09b211742a2421d842a087417c4895a1323a4c4598117116201ac3ce8f9f028e3b6405088911ea215ac76c80a1022e01ac3ce8f311f3e22447a884d91f4200947d28895010920f60ec883c912b058c13182691eaa117444a909f0a8a1b2c3e448b384fa426441a48b19ea608b41198f31106a42047aa845b1d25175e32d85d6915b017481b48ab80c2) (q (ReplayFast.packedGroup 6 0x3d440b592410f561ebc81e87df239a10247a78479029640de28b854b0ae6496c0d34ed9886638ec81b87ab207a47342048f4f08f2052c9294d6188aa009471d8d61085210b422084431e9e3d4c24091cd105220bc7d08fab1f8210542458ed91eaa492c8d2c1731e0e03b47a885410a92152c39391a50a053b660b98f071c7635842208f4f090247344178fc101da3d44012845510523eac20a848b1f42110c7a9842f085a10a42c28dd7002a4a3c2a08163011609a4798823f1db201e2947c1731e0e12048e6882f1f8203b47a8854b0a061b542b68f569db3058c083808b04c6089a6b0ce3b1bae357600a91a28b0b3a4c76c81731e0e35746b0816508aa00940508b27010a1eac3d687cb207a20e494280fd01fe105c20a84d509ae1614204848310d6193c42a880d091e0b64196528ba51602da943c01f250d4a3628d85170d161b04336528b800600c2942c0a124a10f0e36583c30e61375e0b98f071bae3a4c942800925163a4c00e81731e0e38ec22a904305f63b643c9814b1f421c540b190a4a50b375c74981731e0e38ec942844125154a166eb8e9302e63c1c942928b9e9e4a2600e928785f645348e652859bae3a4c0b98f071c76410c76c814b00f649c40405283811e4a0612c807ca4ff05ac2a89248a4fb007c17d927b8f2649e67d59134a4ef03b492087b310c949d62ee843ca4e722343d85271847e026a821c01d05f61e543c987cb1f42410a937c165214949b611f8080a4d7023c7eb4b2780c200940b28005164d49a62b38514a4cf10fc30452658b8a17aa931c0f301d60be2930c79f20c9497e26c8fbea4bb115c401525b87a63d5a92cc7bd10c9495e4a285b9138149562e9824723ed494e2b3851681db154407648ab82ce134c455525182ce134c07f524f8ae61452926c12d23ba0bea71dce3b1d2545ce266816522e603fa925c1630109492692081a5248f1f7c3d7524188b24902821c16520860212922c0a1016d49060b580849c7705cc7838e3b248246b68d69064a487124423b524182e63c1c71d8f53247f04b4918523d804a11540b2811b247702147d18064a47317347da5237a2fa022291ac0df141148ce00e8030a463164c3c3c78700c948be2ec8fb4a3231e5c17dc0df006105ce8c882fb22e205ca916c225045207ec915c3bf04f548a62a784faa44b110c9125227802a023403d51718886097c8b85225849a0202911c4430122096403f5221a06645b290fc7bb0f45487687e87cca43705c48465219a10e3e9290bc2710449485622c817101110bee71d82fb23b23d3a17dce9305f638ea909c575039d48462bb851aa41f114c2d08412a41b03bc8ac520b8ba248262e7866ca3ef10fc8fb42fb8aea009422a81732322357c6b1917d23c23e9417d87ab09be1e7c76c920782420192902c0a102422242901c1e703d6166416a520181de15d40eb83e707e644c48ac51ff882e098c2ce862ea3fb1a3430651fba23619b42e8843ca3f3163420551f78c12183437e8644a3eb13a419f8112a3e7090430451f1896a075a8d7c459235d47be8be8086a063105c8188fa4a3db091c0f551eb89ba137c3e451e98ba6090411251e7845a019a8f0c43f0b32165c8f051e589ce19b28f1c70321ff1bc488d90ff0cd90bee21f851b0a2e1c0c3788479090a102433688290b9e3eac17d858aa3c3446c28d85170de240a28efd1db216147768888064a37f173412991bea3b7444403351d98276475e24088aca35f05c4042519182e646448d78443002a02348eac24d00f9474e24080b68b97193c2e551d19f463e928e7c6fd0c0947362408408a3233a4c6eb801d232205447a781431db205cc08b84550ba609348ca51cb86261a4c16a51919c76464408b806b0f4220b43cb879d1f56102c7498dd72393007c22a91c79f6616d420b51c587861b2c39b513588a644d28e1c429086a18228e0c5cd237f18e4304519182e608b48d7844323220054046807ca32346446eb513388b644ca8dec7cf084d46ee2c686088f17007c3c58833081146468d781431db202840a88f4f099a08b408b81731fbe06ac0e18e93003a174c8a8910923220efc3e48f91088e116436685451ea146e61058033229a10228d7d1af1d2546de10c91b581de014a8d9c4d3108a1f4407f51b186260b528d7ce3b02e6045c03291ad8f3a46ae7d091a7a2a246761318fa481db132c27e40e781da039a8c9c7a700c9463e7d58828a31b44f4387517d84c6454284cc3bf0f9105ce84c8172a2c346a41325091803245f2201c7270a7d05ce0b98e9284cb028409280fe82e73d4c132816302e638ec8b0808d1bae42943d5805f231a424440285c3048a08941318402a30f0be4069c0cf01a6004a8b0c1731c7645847e651799f4202128b0c265231a42440b181731c764584012816322e71f3c3d78084a2c3045c0a191731db1424626684cb1db205ec7a84b278f5602123fac4412199099674981731c76463413287f522f120d634784888feb46740b98e3b085e3d4c03a822504c6100c0468dd6880700748bf808684cb46340b98e3b106a467413284031ea610942f18481085e10b427687f500ea469c5918ed9021e0444052833f09123f9c3478b2d0bc22c9a3fac2451431099641a81731c760994201cdd7002a02348c34265a31a120441a805f233a10bc2168f530806) (ReplayFast.packedGroup 6 0x10ec2f9851ca787007c20b488b822e222a9e0c319043d4efe204886309f5464e41885470bd1219627f919310c940e681c8064a77b1bfc30353bb822e45c29dcc4d9252710fc94953b7818a221a9dac6b50e394ece18186a8a6a34d440c452b382964aca9d8c04b063e03d296dc01d089e00c43cb92daa75f049c7c752a9803a113c9548030a75b228c25f53ab803e00c28f3c79f23cd4ea614c82249f5b04b40978e408aff15fc7d653a7823601929d2c31b07f94e8e14a8222a64b115499253a1945a28a42dc8a16a1bb4374089502f863640bc1fe539f85460ffa9cec16501f94e6e22a904a9413282450e80b114494e662278462a72f05c48525395827201928d1c01923454e4e33a86a8a72314ec9c7c3c90e694d76220815501012fb634b830f01821f9a5f1c437002e00ac0094be181424d740814bdb82a60e725eccbd917ee2f841a28bec97b32f645f1835117b52f661a5835b17b14e360778096a717427c7c88630a713125420e84bea2f745ec01840cb84860892063c0cb018e004a9c3d05b08c54e161248172a707113c0435381889e417e00e905f010d4dfe13b827905f14df60a987010a314dee123859aa6f3211c2324f8f9f3e3e8422c8f8ea6ef1f3c42653758f3e4dce4248464a6e302c455b536f8c6e4b5a9b6cbc525de07529b5c24704514da6352869f09854d9e7e59365a29a3eca9b1c0a11bf94d860688012a6bf005c0f6535d8f9e1e8c035535b887610cc35186a10c694d6600e8082a6af121c88d53558a4e221a9a9c6b110d94d461e283c1213d4d3e11d9080a69b212444c534b804a020a9a4c22f26794d1e2278464a68b416c23252f7a5ee11929a1c78f116d4d062db8b6a989f16dc627533f901222ba99ed04108114cee21d84330d461a843155339803a00ca99bc43b04514cd600e92d8a66704e4456533181424cb2997c28923aa3e92996d21526573e7444853299f4a345a993cbc7190616e4647532588a23ac2991c5c5089a200a8bcd1790f394c8611985eca63f058c2a0531d8276455c7e184fca6374a6498cc849262f40f48e6451f87ee03bc28f5315804a105a28fc09303ad146628c842d0a3d410e08c9042a627046c119806aa6233f042814621802a1882987c00900f541ce839806aa61b13940bd8540a617457c05d83510a014c2636e850084cb133413253078ba608a2982c8630a014c0e2bc83f103ad4c063e88864a5ff102443184fca5fb1e9403352fb885e4be619a8228a5ef416c20445e5890204ec032879d0f421e8c401882d1f821792941c3350225188622192828c1f224c0f346078c0e10bc30745b18c4216c2361c0c1032e0392360c6c10d8610f297ac3b30e3d4bce22081510a2d4bc635d904ea5df0edc3e452ed8cf613e437152eb838a0e141fe52e98d6a1c7a973c753078e18947f652e58d8a1f241df9150a5c71cfc957c3a907b1322e30f8734990b0e9c1ec4c81872641825e4c6750e864abc3544bc5820e0d025e1cc8117922f142d98bc2990332142dc85b71901321664585b519094b861d392df8e920c2435492dda0360f6296dc84b08c94b6622784652536021a96bc5cd0c154b5635f8732a183132c860518180be05c4269918101094b4e048807ea5a31364967c45d08794b3622e90aca597113423252c991324a6c7d252c78a9a1182962c01f258744d47d592c1908e226295fc23b0876137c26e8225045209cc3e452bd87921cda95dc55908c14a4e2b99292a573170c368860aa54f050c95352b7900621ec2f64fd780323f5a311c6230a7e0f2439852b5828e4ace26f8516a56310ec28b52afa0360f5a2b4c56908054ab6242848724154aae09a8064a5534a5c23140f182a2488a074c0f101d20be2953c17b039d100e22e8402a54b45e43c952098c1e182436092088f0b1e143d052a382f6074a950c3f703ad4a7e1fb82b8a53b45e4423529b8f662142593c0a1164d4a662ad8462a52f1e6c4285295803e4932949c6fd0a294a4641c884aa51f41640325101a20222622f5c5eb1f373e6c0335275a0b2019a935c4cd100946ce05091b2a4a7007c44c9191a322212a8eacfa10fe140de22c816b01113d3e4148f079f423a4a71dc4e503111056047909082e710540b98f071c7640dc2208f4ea34b1eac81e8408a33740fc20550379c76466c20a4f4f82623d3a7dbc58d0da218327aac6c50f913d4e22191d49ea3081c15a4f318f3600ca76cd18f0815138e27192749d27009422a80849baf09a40444d63802a49aa6b0c45b1f6d105620a8e929abf11040a5807a8b0b12048e6886301d910566eb8e3b004a11546b0808f1e621614214842d0882110c7a78f5309024734414882f1f423eac7e08085010e10540b18269091646947aa45859bae38ec6b0808f1e621154012858502e63c1c76c8d5f1e9e12048e69277105220bc7a88fa11f563f042728085010e10540b1826304d2122c7aa85d9234a3d4c12682249abf375c71d8d61011e3cc4012858502e63c1c0a584df1abe3d440b592410f561ebc81e87df081211e481b4d5fa51e161426f8e3b029600946b08dd7011e3cc476c84551abe1c540b180850f5640f4204847924a5357e26f8e3b0296357c6b18011014a10f42ea856725194a3e71d8dd71ac2023c79880251eaa496e1348fa50f5a20e489a4ed99c7605cc78384331db2)))) (q (q (ReplayFast.packedGroup 6 0x525a1b3c06b284a0d9aa56c69120c1479627491e4a9571bc4a54c2292132089282dd05b08d1529e2e9860ca94b10b421d860ca947002c0f354a1890a1472a4fc6a501aa0be2a4ec3112855526e21f870902a641728a0c12101f9115e22b9140a933163489b5497a90e2262a4ac40b20b64b1aa49c58d0da2181a8c0c45923012c9e22a8b2697930c245e45173823e45ca412c7491049486e269921a97c304845f052e18ce24b828cbc425232d178e21285e2a0f7017483d54438cf2510a975c31125d5076616081d88fc70b043f1478385821e0a7b4c24b1ed13d962218f64a8a30eeca284677860619da9ecc01727b150e61d49438a7c702449f1531588aa4c528eec3af23b94be612192f8a6fb15dc9be52e586f64b92978c3af25e1490e2709242a2df05ec8b7515f824a457aa05c4412815508e1c29422a6d7174c9b554918bb6162a640c68d1901523e21a860aa91b416c9a3548b8b1a51d2a44d48708c9507e21f941ea90f416c2055485a5962124123903d23f247daa41c4df028e146a0bcc17921154836049920ca9030ee413d547f8e1240caa3ec44f225d51d62059469a0b64b2aa30c5d30c15515e348859aa79b09d486e478585860b043c28064a6ef48848ab5119a2324d32954c79f1bbd222e204888b00c949a621790c6a4b7037c05a51ff89b249a2819c4df029a14722c2c1310b09087610e8058866708f4199827304453da62e98333044d3d96130807c9eaf1e9c8ab449b89363d5a79cc02524b53a762e993cd22a13916819916289373a7424d8ddf90924d1a24dc49b1c8a3a746ef8f391eca08cc7b48fb9a2a23dae13192c89ecb126c88c8e449bbf40f43cf849b1c8a102c033822d0b1a4aa489b8dde9e23168456b449b9eae51a42328849207a126c7e58fdf1ed13b86a2d93772509126e24d8ee12552377c0468f1102e63a747afc165089e0094a0280848937126c0a18f111d3a05cc227814b26363d7a24dc17309361fd47af449b9d3a515c788855b089e126c7b28467108e3e849548ddf082a3ce474e844f23fe3ee47b551ffa552377c00a92251d3a113c2ec8fcd011e191c22e91fe8937113c0b59299089e126c42352a99d3a05cca308e4525523c44227945702a23d7c9a2d34523995186a308f56a277007489d5461a8c2212481e840b28ea5184424903d081211e43cf8065022e4aa4788812123b23b847af84df0aea51ee21f8516a8f3141421e54778fce21c42b052c788964b1a933c5d324cd51b60968786a5534aa4722946d249951d62c98f68a8e7007492047918f2222bc3715471887a432e20290caa8d708cc8814f3184163cc47e552a99eae1ef47af84412552152c2aa8f6509b251ac770814b0a2e51be23c840910661e6ca32546d803a3a72a35d0431d394aa606f92a91d394a1608c9284a51702cc579506b84be18323dec55b0902037c098906b0f361ef49455469889e3a72a33c0df248b04649225465803e0beaa31d4270f2551869a38e9c9ea3098c7a8545fa1624444844545d8a761ccaa2dc55508d151662658500a56711049595457a19a3f34122842f044a02340b98263266a377aa2ac44f2531514e22c8084a0d3052c83487149e633cc4419525d89964972924c16b249151460d993a4a2cf11742d44633875e1aec19691670e3d18b631984350c59513e0488fdea89b04ec09c8dd8a897124c2a054498d6e1b8a88ac121024a394a43ec87d2229511e29493b6a88b1a4c830544386c60b3aa20c30f272550fe06a818a904b0c24338834b0d6e0f6441286e08cef19dc167543d82423b8a9d9c677276550ee1e38734a8731cfca1bc6b50e4150d635486e32867210c44f53ed88b64fb2a18c1f10fcd4b7e33892dea85f15ac0e8542d8e02146a8eec6bb0e41008e00e91dd0065008601080230fcd50ae1dd83fca8530c5c16a542788aa47faa12d0b50f45508e3499014a84318f437f860aa83f1c24305541d91be004a80fc31d0eb2407aa0dc20104f550663418320a82f0e241ff541586e23e42a09c8992096211a8eac08923aa0a22a08d10d1f49503e00b82d10436079a9eec015011a4f72a06c24926b9502e0aa9400a813052c040528389be4a0aa03c7070cd9422e26f814d211550167d09378a72f11649cb540180325002a01c4390c69500612d8080a7e34fc423453ff884211929f6d3ed010d4ff619d8222a7f7009489a53f9885e08a29fbc43900254fd63439060a54b4a9401853f3803a0bea9f8d26110914fbe00381eaa7db1ec4446861aa2b7114c8ad93c2a7d7005c8a545878b0e16a29f4c0db0a96075294bc44f003a119494b8032a7cf226494b8fb2a4f7007c93d8fb2a7cb1eac3cf9156a11f0fb484753e3829e095403c53e18882052c892408382ca069c3ee87db0f963e840448083083e000c07f4177814605dc08753df84924f760a78078a7b708b411250a988ba42a29ecc21303cd4f5e10c809305714f5612e85d325f14f4e2cc85970cd916ee35388930b7e16ec103858d03d14f461f883ed0c894aee22691cd20b64aea8e3c849108e212c81e8fab0f2e471c20553cf889a119a86ec335044d0ce6274833921b9412e22a904aa79b0efc9b551ff804a3e847d591ff010d4f2e221826100fd4f26266811f01fd447609b855109964472825cfab1f4200948258085278f122c98f53c5887e) (ReplayFast.packedGroup 6 0x3f943a4951eab63164c205882d10964d1c0b955af8b8a17a29ffd3ff0bd156b609c8172ab57045c91852a5803a4a92159c575056556a62ba9584ab4f163423c94d903d256941bd8112ab4b15d4ab455a3a3b23dcaad0d1d91ee10e5e16282c7072d567e22793472536022227dc42509f5566636b8adcab2b08ec11450738b8a41caac7c49302fa150a839c6d7027241caac6c58d2295562e09c806aaaeb463c98a553180ce4444919549987da563a278c58d1f9113be34f86a10ef91086278863b09de024c1fb85df002e0864acf8421045a08d4158949902e654c413982712106079c162869101ce19742cd5531812608641fb82b1002e45649f781e7281e0b1434885790b3621bc32e83c5226152661169359a68e212481e8fcfa932102a210c09324ba164c2059129105220cc21085c30b8a3e843d3806b04760894139811704c656548ac8fcf0036058c045525d889e49d2278c4ef07ee5632277d59f2b1613bc31d805d0b26102c41888290a8e13c465e8cbf2b4254c46f391290bd2116c11a86d1100605cc26493591bc249742668de32b2636e29acc3332aea0a7413880e9211d13c62c9840b10661e6c3d388291f4220c42a3801d00ce00c4918823501b6045c0b991d9003a18ec1fb857903a2075c0b1829d010a108422d84590bd23dc47bb86d12b3113beac5959f07ee4d64881822d046a05cc2bc8593081620c42a3882900ba0acc9a78de70b8a116c40185e9099a13bc2788db9028a2d7a9acd103045a08d40b985790b26102c418888d07ee0acc6f08701269e1dec5ed8de70e2e471422d912d09b2098caba42b38b26102c419879b10523e8400e8031246200cc06d8117040e07449ac82b2ab4317149a78de6ab3f4764ac59103046a08b41fb923102e63a7c08b8701073a0cd4ac4559d8b86171474d92f91ce5562ea3e958aab37098c996559989b255d2ac5d59907ee4d3c881822d046a3f2c419882d0f4e212c03292cb2b1556669a78fcb105a212c8ec9597a5963ab2acacd831b0a09c407355318ae215dc6f38de32a6237828f2d1e50229564e0bd9550ab2311e497b558f849e0ae2ac6c23b27ad4af695e81d0ab173a6c3808bdb066a04847395589824239aa9acc16304c64d62ac3c16303a156163cf903d111540a62439028ab07046c0b394f4ab03137c0a6851aaaff113493a557d885e4be2abdc207059607a2abcc121246155de0a394e8a61312042659308aaeb090c0a98225085e146a41ec2c1107955ce09d86d520e555c61c581d0815302a4018556f88a252ea928c20b24f540e608d903924a155b620380128b5f08042d75251823649429a9c72126a615827e8cfd1211155ae8ec8f46aad3054c28c5567a3b23e1aab2c5dd0449558e18882f8aac304b46e3555f889204b488f51e7a92e22642c6884923ce07aaaaec121223d556e2af8468aab30b1c84f55578096131a8b0c4cd22c1555600c93dea43b487405d555390523f2aaa8d2f9066a051421d8110a6cb3f2c1059364a60355349808264aa9f4734431954d899a120409284fcaa9720a48e655498d4a1a842a15539846254e2aa3c55908d1551636e812b09fd550e82a9506aa831d547f6553fa88a0b543468518aa7b0ee41fd553b8d3e1312a91c54d0896548aa9cc6dd0be154de85e8eccaa6b0f2c1b555338b8a3f1aa98c5c524b954be1e78f1aaa5b1b4428c54fb82ce54b2878d0f129f520ae4158794aa5b04740d15515aa2a102aa95c327020554a62e2845310054ade11886dd256d549e1de8734aa4b113498d5523a6321182988d1cd090204c4988882eaa431244201551f8e7631b2a8ec6f90a2951a6a3491ccaa37212c965550f80c2543aa8cc2310dba545e2e285ecaa2b1634a89c019048a07aaa88c5c3218d02a60548780a38f113489742d184860b440f75165a38e22622dec4530b42164c2e2840b225216f4418827f22c9543e2669322aa1b20c42a385f0a36701848d9550b8146004aa84c4b909661452a83c5930be1541656d8ad78b6e2b5aa81c2c50cb219a42cd81ec8437086c10982f8aa03032417c410184620402a7dc16729f553fe224912ea9fb14f43bc54fb823a43a28e9c11f01be02848e95079846241e242fc1a910be140a95bc5c5256d206e40d8884a9e353c42f854f9888253de0a590cca8131104a0454f587a6155c0d354f3866a090c11151bd80c2134c8de9284a9e353c414650bd84920cd40a492fb266e42f404054f1a0aa1fcaa77c80b0fc903b609880eca9db1c6c63640ed890203b2a75c14b29d3137c08854bb80c252eaa73c3bb07f153961e9828ca23b04dc2a8911d10be43a2a71d3570a2e1c1c88d53578a364d5c28c54e18266069aa6fc3d1034d5376090812d02763b02a6dc1e50025536600481eaa9af3f0c03554d5883a26faa69c41d11b153461f683a0a99f10b421d860aa78b10fc30393c50c19533609d81391e11532e24092fea06b40d403554c9899a132c6de50fba39a43ec1324e459c8a473293ad27508c947ce2e991f2a98f14ec29e84c2a98b15342ac8f28a3f710fc8fd54c3887e181421d8514a91f10a4a4754c1803e471aa5fd48728b552f66dc92851bc552ee26988028007037c17d8003016952e626684cb1dc952de16282c7073d52d616482c7022552ce2aa855f1f0952c62e98604a95f170c40154258b1a)) (q (ReplayFast.packedGroup 6 0x41f683e87a0a3b7476c01854b38c7a52caac3c84910961e7c81e879700ca102405793aaaac3029492154c38276226aa59c5730dfa10fca6192ad0c0935fe21f8d7ea91b007c89a453582ce4a142698534a8db47fc92186f4a80f08f499a528188864a029e2c01f26b344d48c78fcaa4f3453417d51c9a416572a8a4c55f08cd2226444903d0815335666a8cd305f1219e00b95628a6b1f2c4338534a283109429a507d905a103a76dc1211db521be077857910dd3fde3cf903d00ca102c204811727893b662b986fd0ef536de05091409aff1c24ac046f58dea501a6b9c55b296534662ae8f6c998b08f41124c8f8cb63fda5e3cc8f191216dc5e347e3827204846db400380061f8c3c2c785000603ec03387a1105a102c3cb879d1f5649748e48de48fc7019c3d0882d2b8e102a3c2c0fb00063a8caf480668b7738ec08945899db24fea135c219002e45249f540238f76008a10bc10702bd02ae1398216815349e4205402384324fbc0f491590596565a001c003015202ac01180fb045a04b49ac8f16846f121423b40ab800608b404980ab0f0e163407795e6815702a40018117027202ac0b980030152045c09c80ab23b203ec7b7908f000502ae8ec8093045a03ec00b82192ac602ac7ad8d73240102ae10c809307da41f4131959f02c603bc0e640a9800603ec68c946d1cfd008eae38786800703ec0018023015602a4032879f109203ec00e9347249a3c5a106c5bb098d02ae001802301f602ac0968f168413162497c40ab81f6000c01180ab2ac1008e07d8237004602a69548de4804708dc032879f10921e843cb879d1f421e1c2c788ad01f6017400e802324661e141068209268e02a406e8d7f269e07647bd880108b609ac4594237845a03ec08b82372bb604e40908ddd1b7e379407d8cc3198a05e426f8177042e523426f840b2b4e102211bc2372b5a03ec055c05d04fa04e4a4680aa846f03ec11b87e3270347647b747e3822e08b41f6839701f604847738d8121ed08de1f68343022e03ec02e827d2b0e02ae20584090b1e007405580af270248cc3ca800503ee08dc3f187ea800708b407d8dad1a32000c73f4d1981f657ac07d91d91d56346468b822d0272048474c95df1ce1085e10b821105f14ff613993fc9f1b05947c693c8abd701943cf934f10923ad49658ea2abd31e7c9a7884925963ad29f4d1cd105e3f043dd848121f60284aa6816327d202daaf3c21927de45629e2c58d08f24f12af2c44908c5578e0528112abc3004c0ff82f8abbf0fb487b55dd866a0452aedd1d91bd9561e00e8829106620b47d0879b1096561aaecc0af081143de26f8153066a2f6c08986f50e0e029487b8228abaf44f4a5454d78482182a860c13f29ae1b6486055d582ce39aa9dec2572779574e21d851c85430a8414b822486d34dac2e983270c16079c36882cb06d1574636c8502ab9f116495255cd84e63da282dd05b0815561e919844f2732021406d854b2b0d572e384843f0c193d4699c8f51116557267d088b2ab8f16349f5551b82d63a4a93cd279105103ee88180fb046a05cc91f80fb05663f2c9a7882d2a363c3aabdc3bd0c6103ee07d9102aac70b140f3439f82c63a4a07dd563045a48c407d8219002e164c205882d109620c42a382b30bbe4fac0f382d30b36162411292f9073e4d1c0908ebeaac703eca36d3eb0b1a51b2954d2a900c94166a2a905925554a0e0a69282873f440c11a822d2462045c2c982b31cee33fc8ec8121269e09c41398e7b1cca3a0419a84df2b5e044c36880a3073a11a41cf5335866a088a234c2c52ac5100e13a909e81f70acc20180fb247e371207dcfcb10661e9c20192312206419411a81731f9620a4159934f1e32171473c8fa100ba007422d88031166021413180fb29e63afa201c4690566164c91f934f28ea372201ac56d0805000e09680df20ca1e1c3d0858d0f2e43f401a957b000511a699a923f05664d3c8a785c3085e10ec2c98fcb246251d4418882d022e151c42585e908d21b4427b854b0a363c8299ac2b304c64cd491f934f238e3a02ae2c6b10e4142962278849108e212c3cf8fa10f2e0194852818f2465570e22d905eab8315d424455bf85620fdc31f55bd858e08aaaddc13f024e3b8a83ec3ed20f9488691091629f373e6ca8355b9912607b2adbc23d210156ae41787bb0179568e213959d9f821402a8fc0e903ad543613194f2a9a3198c38553ff86f608a2159c2b322054fae10c93ea9d37543420544218da25692159ce9b056608d4ad8433384c64d2a159c4211d360ccc9a783ed045a177c31f93d72b56177c31f8593081620b442593471062151c15995a12b5e4ffcad142b38bbe18fc2c9840b105a212c9a388310a8e0fb4a6895af27fe0acc6f454d18b26102c416884b268e0acc6f353ff87da1b44a68951f0739423e2ba80ef0126423a74dc23527fe05cc11a93ff0b264d3ca3a8e9aa7ff10842c9840b105a212c9ff934f1d4e4b2c75c53ffa7fe164c20588291f3e20c42a38235045a10842ef959d2b561b449a783ed29a20e7444983350c7e56245a1874916dd56769a785e9084a170cace9595024256d6050952aab671564aa753ff884208b42c9840b1062151c416884b27fd565e06d80bca7ff0fb42ef934f06664ffc31f86d10daa565c0a98bdb29a2547e19b88930e62) (q (ReplayFast.packedGroup 6 0x133408b8d31058e0b140ad80df01420e6405a86d121fa218427f4507813a32ec69882e705ba0bac1628d4f0af6141c0a580f51a46061406f85908a0f353c69882e705d60b1440b8d23030a059c08c8b028577159c2d282ba808b0b14022850714f516960a688168a0f011419582e705ba100469882c5013230bc3358d59058a0b2400a80131a0200dc579866b05920054009844f00360f446a2819b032a02147d08847058a515459c81551a95011617382dd06561004036854b1a620b142838045009a25e447a81950892118c5a288468a0f0cac6ac82e705ba1004036854b1a620b1453c83d11a8a12ac25c8a0d0892066c98d93f11412352c0aa8cda86570cac283809a8b23059c57745078a0e0cac03685910b4a353c69882e705d60b14680818902d62e42335c2c512f51696162804512fa12042d245918a0e0cac03684790b2216962b98d4a8b2334c42d28117023e164469145a59a9e34c417382eb058a0b246808099031205ac93b8015125a006c009459185ce0bac16382c903120432283c56d00d9011601d804520e90cae03685731a9619643358489058a120453e42bb9a9e34c417382eb058a348c0c28167146d01b669882e705ba0bac162806d166a336c19583f90a0e156c6a5812d20ca1e8487e82bb143a053469180a1016a065c59e42bb9a622cd466d82e705ba0cac1fc806d0a0e10042ad8d4b0e0215546a790650f3a3e7c0968739068632d433482e905760b1c2c88a1f152e053433e8d231b6e45740b184d509ae20743c88d550b56169454845919a6201b459a832b0a0e156c6a582e705ba10041fc87010e720d0c2c8889d115e4ecc2f78ae10ede2b722c8cd31166a0b9c16e832b07f201b428384010ab6352c38085550e720d0c40486b123ba164445a85ef15ca414456e45ef8cfa51222c8c7390ff622849d987010bde0d0c2c845ef95ca1d6457045918d6e19f419682d7059d141e17382dd08021ce41fc83430796336c69882c7058a2a3453f8507159a1adc33e85ef022e0e242c885df0dc222d445788a110121ac433f906502b21e8c07b87df209e0eb40d346e385ae0cb233fc5ef058a29fc1638a8d0e72053469180a120724774567875927662b2a2f7ca27026a046c6a588171a4516461638ac90452176432045078e020e346a58135144d0cae6988b3519b601b416382c50a0e351437185911a96156c09a8a8d14fe289c1d1867f159a0e545078a2110ea207c40485ef065528863328659058e1ce438585f50451283e69885911a96156c0368b3519b604d451385071a8a1b8c33f8acd072a0b140f78017141d19fe1628a7f058e2a341d18cdb1a62352c09a8a270cb20b74510867f10e9288635b881f1012413c2f7c0f702b11646698806d166a336c28386e31a8a0b1c16284ed0b222a3453f85ef0d6e19f4510889510e9288632c82dd0cff1ce43a4902d159517be56687010e12191c56445919a8a32d415d82c7058a157c2aa81990342067c6ac8d4f0e0213641cd8399029a08b4691806b211a02843d2879d0f42109426a84d70a8e3e7c87e8db7016e02d443a84790cfe208c41092930c9e210c6a885911f3217ba371cd45058e0b145438a79153a157c2ad85551ab2352c3808aa30d6e19f437188b5115e228435893b323ba2a845528757153d141e6988b3519b601b416382c50266288459d8a8714f22a7446b834d06a2157c2ad855500d62a8c6ac8d4b1a9e1e9437e85130a0e151c6a89517259a355259dcb3519b634c40368b3b033241943ce8b459e0e340259dc2c7058a2a341a28a7e966b2cd46a282e705ba0fe40368d31058e0b1459d8d4b0ab62a3453f834515392cee03682e705ba2cd41fc8d451a6204bc51082eb058e052c59d8a8d150e06640c08a38967701b417382dd166a0fe46a28d31025e28840a582eb058a2cec53f8a7903322cf60c08a3696770d341a2824514c9288616382c5143e28741a28a20966b01b469882dd05d62cd40aa8441102e44946918cbb01ea046491a4b359a62352c2ad806d0cb219ac24484811565283e0368d3105ba0bac65d80f501be283a036cd3100da2cd259bc26120cd2cd6680844f2636352a57cc0a122e52bde27281492969205e26f94b4869f05543848261296d01b6036940b013101b66988d451676157c2ad85551ab2352c6a7806d033e06640d0834f068a0d2c26c82c501321104a7f8d510dfa2bdca848c38869f351416382c5069e2e3459a809905ce0bac40b434f86b62cf416e82eb058e0b2437e899d15f203d40218037002501b66988b3b0ab6352c2aa8d4f09b2157c6ac8d4505ce0b741fc82c7058a01b46158b3d087e1bf428d8c4306c62f62036cd311a8a0b9c16e83f9058a0b241a78979013204bc59b806d00e2004cab1803901350d3e6988b3b0ab6352c2af8d591a8a0b9c16e83f9058e0b141a7834d06a22cf437e8b4517b3579c5ec4b3da9fe354259dcd4505ce0b741fc82c7058a2cec6198c41069e0d345a095e717e12cee16382c5167630b41ac8357167a579c5f34b3b858a0d141a4834717ba2cecaf3c0710131577e0388160a64710fc90487030c0d000600093228847108c13255db8d2219b2ae3cf730aa23de2ad3c3450345543ea878846ab3f0f443a74fd59faa161c0f55597a31e523211bc0a5046d54fe18a953e8c4710d42b384910c45) (ReplayFast.packedGroup 6 0x4b62869c207207a545285ccddb003a05cc226919108c942de0b98ddb216e08cc79a934f258a3d8a85bc17324ba3a5a846d08d1ea1016e116805aa11b3a5c84695b11ec1429613190c6a11b10fc2218f5923b238fa7a8cddb1ea205cc74b844f003a50148f74f5182e6423479a8ddb216e3d8c22692cb108e212c7d087971fae38fcabf822d1d2e4a5c96490a51ea2081c13195bf1e1542de846934f1e6942366ed8a1d02e5415e82b8f94a0fb0f4c24d50638b8a4c8281cc32726d5402e22d8dd69f1b1124a60423d847a4f32783c6d50dba126a71dc2430451365613593d690774fec41d8d949c2710b4214934b278e4e6a6cac5a10b8a114c30c4d8fa07e4d2a6c6c3730451356631283c70e613556004800d00a935462e291809a9f12045124d459fca35046a24d4b878a09ea6a0c7431a81351639d8c6a9a831d246594d31878a527a630c73d18c1318e39d874118c5348e14983192a79347683e806a9a37110c67846bd826249fa2c1c5830d7a20f268bc17104ca3e747494d13a4c21eaa687c58d2b95341637e921099f71bf48774cf18286489a676c495098533a609e930899bb117431a862f0e4e191a66bc2690511334e2c68606998709849ae4cc189ca05ec0a1810f0012489205ad5a7016932e60448f9d01f932d62b891689887098437f936e98830524a004c3982ca3a4a61ac76f205930ce0ca8c84985f38f40928e128b9f38b470182691c85162e2e7858a985b007c224916498571aec1964313802e07ac189821b2262542a5f8c43f0dfa4dba5cccc7d173214ac6494be7824e08bc03540d188ea03440534bdd803249b25ecc57328592f2600e945297230114159806c971b098c433c2c710cd2d163e580fe967b0ba416e821f15ed2cee0a79170966b11748694b038e1255a257bc2c50032097c0f3452f8a5a14bc52547fb829e4f2a3f9c147102d16962e6843f25a101b657980450fe6330c68b87fb19e2449c6c6806d1aa216949948a0da62e1eaa036c7f319861fec0368cf08ff7000c68b844f0cd649d23f9c02f0ff633c43c28d510fe6345c3ce844f0b4a57223fdc7fb073635423fdc2c51a2e113c00e85a5010e1eac3d6903d0f2e102c99c858d040e402a3f9ccf100ce19ae1168a368b4b098c134866a8b23098caac44678c8229b2022ca0d008a0b1c2d2826308ce3334134909f19e5119e579804508ce33f468b8233113221243cf806b2626045c2c88cfa88cf16941318af3008a0b1c134866b0466427cade8d410b8610bc21d8067089e01743d2879f0a8e21242f6929908ce1b446c7854b0a36045c88f466b858e427c6ca45a595e62834022827d146e08b42d28cf11a7a19ac68b45a58b4a4b2467e45a5808a09f451b822d0b4a19ac3f9827d146e04041218d048fe749843f9466b889e19ac03380890f4a1e7c836884905120664233466b8f561ec47d0879f20da211c0358289033e119a2d2c04504fa28dc1168a0d05ce0bac66b8ccd089e19ac8ea8089079a3e8466e88472532119c67485a50ff519ae66681650cd516962d2818095e70b1c9b5441f8ab64c6c240841f25fd2bbe1258ae5858e4c1a543c449223d2a16224931a95070f3446b4a7f879a256253ec3cd122929e603e8a77885e442251bc2e905ce0b1c510c2230452176413d4a1d84164f9a506c045141309f417382e9058e28242ec827b216d28261639108909b3e84960470b884a14021cdc6690cb20b1412880190b3607ba022c04507361c2c4268d1701f6333417382eb1f96164c41694bf28ea212c6898d1b2ab6418c68e8d0f103a0cac0c0484d80062132433c23b04452136433884d00db0944036484d941a113c42680251f420b1c1648085010e058c13190bb022921364268867141228745068fa1089e0b1c65c801d010e098c0ad8255044528762c88d2b0f7a32e2506c8471412113c8318a0c941f113c98d4a0da25e3632504c867109a0cac4969253197124b62208d6290cf113c8978cf0909b113c433884d19d219fe33f844f1259213617382eb01ee06040b2844f014228249e487cf109a4a62504c1651e0e04640b280f70f264fcc660808f142a056c12a806c925b211c94c486790ce11047eb82c704a200649d1956290cf0b9c17580f7030205942018cf31d263e843fd8847279d100e16384028ff73e84423855f0aaa33dc676881d259633ca385c399008919fe7d08f9f1f1919ae0b182c705923334669816b022a1394676459185ce0bac16382c9021a38eca5a45079e0e1e721cdc045073651f467e439b9a7a0e66163839784824c1a15dc23b00db086443340459a620aec0228cdb20ca1e747d08d4f1a62546c68040459a620aec6a7804500da152c17382eb058e0b24680818902d6009474987ab215e1f2c1cb92852492348c058811529d6132427e8d4a872f0b1c164811702320434691432b8296205a15dc4490576352c6988d012532214416382c90f661f447c68e931a46058c85c42bb8ace01b2022c32b1ab20b9c16e840100da34c416382c5008a29dc53c8a7b07460f4425c84ab096e35145068a7d15060aec0ca8bc90af628dca638a84808b011465d82e705ba0cac200806d0a9634c43328659058e0b1404e85070ace164457b839907360e5c130870a873301c41cc45919a9635643328659058a351438783d10db230d21cccd4b1a46))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1406d854b2aee44840e892f30a361b141ba8009090e489438640b580423754748801d089e017c3f28d5b1aae028482180fd081202d4414882d01ba038c7d0878110964e5c0429383273205bc0fb947681fb00846ea8e9120863c14050844f01c238e43f28f4908f23a647a58171272e4a943d580af0f962242070ce9101c23b5c09092a91e8503860318f370042375474887e51e92051c07084790aea4ad404b8f43089e44ec3cf8067272a08b497d849a81c31f947a480631e6e051c0108dd51d2215d47a180970812113c81e913a816b10248a6803080433a443f28f491e9a3cdc070815509363d8476b80a11e0a04647a18d5b1aae05940108b2718721eac3d687af0f6e1f2c81e88390fbe03fc07e840908164e6c26b84d5016a120c2c080c31f5d03867b08ed70fca3d247a68f3708823c147a18d5b1aae3a440108f4b09b2159c28b8479234a30e2010c165089e028408c8555250a3e3c8de8535265a1f3c3ed86b90766184c3d781a525ea49040708021117d3d867a187e51e923d3479b8e91089e052c26f84411ec2152cac885169ec33d0c3f28f491e9a3cdc7488f052732212481e840908f24acc2b38f4b167300947864ae795ce02bc9454ae795ce02c459c4f4d9e9a3a427acc0ef24253d363f28f49224e38e47a18f591dae15d4a3e8f4d087e35fc95a849b08f24cca7acc7e51e92449c71c8f4302424aa474847e58fca3d2c2408f43089615349c384088fcb3d647a18f670a963d843f28dd49ec33d8c7b0808d01de045c09281cf02f63b5a7b3d1cd105a212c9cc8e909ec73c148e6882d10963d0ca2a8e909ec33d64046856f01de3d823f2c5210fc93d867b092a71dad3d868e6882f1f821eec4148f9f0902133405090fb22ba140405d816306a2073c0a7849a8fcb1ef48e688330f3620bc7e087bb10523e7c7d084811ab6355c7489339003a48cc2279383010a037418583b103e61f943f3880b0fae05d426681250142457428080bb06a230222f2c05d099611642f24f59a3b238e279bce391e0a04b444d8f429e6b121c8ff405980b2015401592629a6311c4237811298631a3c24486671fc5304699f904e8dd307ec69846e58dca19243744c0d877606e40c44c09875a3fc21efc75120450f6e1ef82d707b52e3e61b8c310a662e3a5c1cb8318122e142998c10970730345c1852717153036294852b181935066a28fe51a8231b2786d45b2536490276fcfdf22e2054404d4d458e2e3512631c74318c5341621f8d048bdf0d442f74c33860e30ca2adc55b298920961d18824918b116c4624e998ad63d8261ac31d186939067ef839a98570ebc6154c438886310a11bc4db046d38fe31e93bc847b176411e4d35808a34d26bec06d1af9377609291948b4f11742d34dd788764a323c1c78302e535c63ce80649adf00748dc4d69814204949964785a01a01923c1cdd71bba35a43c187851c811e0e79a8edf00c2375c6ee8d711ade38fc7ac8849108e212c81e8fa10f2e102c74c92332672007474b9383061607cc0b7816d01421f9400285810f0538fe79b8f0d1bae377471f8d689ec313649794f5b82ca3a5a79bcf351dbe375c6ee90431d313cd66eb8ddd1e6a3c3479b854b0ab63d6ca3792b29e6f3cdc7acd3991d313cde6eb8ddd1e6a3c34425879728c93cd66eb8ddd1ad23b7604881432121375e6eb83131eb23c342b780ef1dba3b7c0bd8f35011a050c0e74f359d32113c72080031e6e119488c8847045a3e847b04edd9d32113c02f8edd2aba390276ecf591e1a3cd4416884b1db93d6674c844f1ec63d6476f940518713d8e74c844f00be39047d6911e9eb3375c1898e99089e4c6c7ad85672b224aca6ebce991dba2124423879f1f423d6479b8dd71c82019c1168f619f4a3e5413190a31ecd375e74c8f591e6e3b744238fa1109240f42278f351e1a05ac6eb8089221a3d9a7accedd109240f43e580031c82023c79a8f0d081212047ad93e1250a3b7a79ad127239a3d6a785c16322413b769a38e989d2f113c00e929d08c538fe00c909701223d6c8488559022e126c0a183f727d23b7a6edc529062535b6012872708ba18c431582630b3a40c26b4cf3702e63a649a3801d1092211c425879f1f421e5c9c191330066098c13f8f6700ce17648638e409acf116402f880286273a5c6ed8e3f1e16359c0b98ddb1c7e4d1c424903d002e102c2c68edd1ec6113c8978f610b9a49741168d6d1ad23fdc378870321964544a5481ef04f20c4a785d1d91eb13b760b9844d08ca211c7d593fb1d2d376e74b824502e6376c2268d67002a41a47b086210886419c79a807d011a3c2c85b8f5902963b740b28dd71f42211c96550b79bb6359c3108f3502e6113494c8847211b3e847ca50699bb6471c0b94ddb9d2e05cc7b18d6ba21a4b226b3ce9702e641a471f844f1ace3b749ba92069acf376c8469069012a06340b9844f1ace35ac07b8465003a211c4258fa10f2e22cc042803300623f661d8830b03e603747ec5069a172376c00e8173089e42dc7b0908d04b2024478580df05f6410c95287971dba058c425929920d23d6285cd08d0136025c6ed90b71ec200742e9824d02e6113c8b881170286054476e91951eb142de0b990b71c7e376c74b801d21723d8c88692d8a1733a5c0b990b71c7e42346ed801d21723c2c0488f3504d2) (ReplayFast.packedGroup 6 0x1ec6778a27145e13cc51887470e7a2dda518ca311f092d460ed822295af2b5c5a84b4b8cae0b147a582f107d2056c53bc21114ee0c5407a82d50d221a1c32a801916da01ec0268b4a8caf3d2c1dd81e10422511432b842f0876044408a81bd1902418400483ff0d22493c0b08b83aa262db60ed93b100f92d2e2d68bc29463289c50a852b146122e645c91dc90f32db45a546579e9a084411540079e960eec7a68211022e3d8c003422790f2320a003c65703c207241ff876b022e3d34108944504062e0c1138439085e3a4404080071e85089e1088f4d044e3a460f181e10cae07241ff87730ee2076c25c93269707045c43e8e850455195e0f08b831e960eec7a682b50422195c9d88099062a0b5434895128caf0c5407a8017022e54fc32b90d919de01ec3fe4657862a03d400b811705aa1a1c32b94451d2201ec215842d0222080c7a1803f27593a4608b8f631d212e0e08b8f4b07763d3410881c717063d8e85d81109ec3394472b8e47158e154c2538aa89707045ca9f87fd14f3006453c45cf822e2e0c2e74f51827a05ca677c429085a1512563ccef158e292c2938a3e9c3338641894ac78a5214ac5634f4b862a3d2a7a6c31507723d2e234865105a93d0e18a8013002e03d2799c1b30776061277cc3b903fe11a2101c31504053b6e0d98a589d9709c49fb822a9d2f2dc439d8b7299bf0c5466f4e91822e54fc3fe4c2f885610dc28b47fd8ffa30bc09d8eda985f1ff46174e85885e574a6b2c533276d355e5aa873b16a133be5678abf0a6629025e9c69f0d421dd20f0c31503c22d3634382d483c308440f082990546088a58acb6f26822c6a52cc3bb1a2907861088a5903c20a941114ad7962a16dc5a647e98bee166a15ac6a1077a11a20f0ca5917a60ad40f081e315a1083e186820f0fd21aa252cccef17a60a6c69c8ad714b134e61dc86a3040211a268ac5bb030133be0f090610d222b4a66fc1bd01e92f4e0ee82a905562b440f0c21103c20a4c14f822290f321e46444a51862a03d22c0cbd313f907860f0831505aa19542c68cef054a160452885ad05da4e942d484b920421dd4393825304a2000c66f85931c52392c59c8e0a99df07847424cdf8b263962528c58d264e0abc52847fd8272048c3fe41e1838e16340f082a5226e1074528caad0b7229425b6cb150b722d42101c2d50cae029a0f0c1c70b1a16041f386a308d2080415a81e104064c9c8da841c963b2db42da8b1c8b7716ec0864cab887208aa5e9c5b9129916062c08bd319552f8e27c84f713912e0e27c84f71565084618a83b704220fe411d8e8496c32d8466c8ceb026e337a5b0cb611aca04cc69c4b61826a04fc6994b5d9a7633bc6c58d1520b235ea583cb0716ba2d6c2998b6096bb14ac2948b5c960f2c245838527161d2c9636292ee9647173c51384f31449173e5178abb09ea2b32233c5c520f50846a22831505aa194c3288657076e084411d822103b64bbc23486870caa03bc1db81c9038e06cc0de90f508ce16a48b7938888cf0814006810f09ca4e22108c1c7037a0edc18a82d50ca63f34328846925de1a4481081c92a7e06cca228211164653640fd822522a2176423381c7037a2c9450787830466380c72185cf10752c8e0d981bd062a0b5434883b70ca211a432992ef0422071c7e6865720420724a9f944501b6043c216843b09922f8c272860d044a355c1318277092a2c8c5928a0f0f0608cc71e8e031c86473402f952910512c965928b83046238c46a7c6dd027a12045ac4b839ca604f46a74b25845e08d4ab54b2397063d44748813d164a2cb42798b229d233e0c6f595c31d510846108827129b2089421d810e9d0b0c5416a80f50d2244da6abc311058a1a848e2937f2145352e0fd8d4a8fdb202c3f64a0f941e355a716c89925224e6a507c1731d0a3b2c7168a0f1df215bc74b4e8582e60c4c7428463089644bc20487831d2212047994ecb9d963a1279bc7cf232e109a765c173141e3be48938f33089e4d12507c18d141e3ccc0b98f371c5a3a140128f0d1d960c4a79bce8502e63c1609692a8941f05cc5078e849daf04c493b4ecb9df211242b384651092211c81e8fa1081230e423c92b31d953a460128f0d1df215d48938e911c593a5e74894ff0f053a4622491d91e6610fc44d81211d96137cac293729c73017c7d08803010a132498f4dd582d6573a06ec02501ba44d26e6cfa32481356e84392409aaf05cc44c8dcd1f1a05ca654c5d3048e4dac304860b0b32165caeb86c5219619b4273843c97a305ac8054463889e20a44168fa11f56212c749939b0a52118a53cc24514f11b1e363872e979f120498e4b2783f609ea3f2c12527d11c3621792b08d9b3ff41e481830312421406781128d73143c1c687108cff174c11346138d9a52a22f9c53b030916062c08bcf0b662f422c0c5b90b6e32a22aac01d1e61135e227867e89ab058c2a582fb9d264a6caf241f78de217cc3819470834b05f40bf821a81ff0dec30640fd82363e3c3ce93a681c3202461540dda5224d1a05ad2051f3a4e5a018c1632bb900867a180e11c7200846ea8e910fca3d2405a8ed70062102423c92b30a9615d42b38e971e0a05ac7a5403181c238e43f28f49016a3b5c0a584df00423754748801d089e11044148833105a3e843cd884b010a0bec018939902c6)) (q (ReplayFast.packedGroup 6 0x85405c8007070a0e0c023804322ea1a4c5918abb06de0e1c18a801701ea122425781b307e234c43da86e304663d245198ece8f6b0e141c38a2d15c23d2c56546e39b262a2c7c442158086085205cc007070a0e0c0219175164638c45918ceb008e1a4c23c800707060e141b7831501b60b2c16282231c764dfc2ed85dd1c0e39543368d311c2e028405c8f951f421ed210ac0470966001c1c18a6683271d1c5354049885a10a41dd83bd0a91011e5a4859314d2001c1c2838300860c547b080f51f1a2c8c37180471c4a0124623836f070e064c55484a314862a3c5b38b6916ca1dcc72b873b16aa0ad4828821510f12a3e0c98aa902322b0470b811121b213a47f08e510a662ac2521cba916162eac08c8e17174e044486c877309d23f8472b873b1759064e5218193145129a600383850706010c18a8f6101ea3e3459186e3008e33ac02482c507763042023c043000e0e141c1838714d2012418a8f61008603d4003838507063e345a486e3070e2f0c547827d155e179c36a8c4b008e325c27c8b6498970f94715813114512a3e18a800700921b8c0218b491ec203d45e18a8f0bce1b5462583e507c20082625c00700860c547b080f50092312c0238481192d2a3e1c283831f1a0e1c5478e1f090204c45ac4f9d8262403a7b0c043000e0e141c381c90b9e001c1f883e30366072402186e316460e0c1c2836f062a0b147d68ceb044638ec9bf84350876177439885451ec12d2602186e316462aec0038b4903920e0c1c2836f070e3e747d6d3f900fd3e762e78e529693010c371804916462aec0038383070a0c5407a8b491f1b005403c4f858ee6191a5a4ce291ca612040988b489ecf34e41114f63a86651227a6c65725da1ad45f746e38dc6010e0038315038e4ec407a804321051b8e00383850dc6012409d8a2294d329c450c84f914d1312e1c18a8e8dc71b8c0e480491646001c1c18385062a299c6258a291e9a08cc07a812d27d63bf2625c007070601243718a670392001c1c28387155e288c2f38f4c8dc70124003838314ce001c1c283870b9e1b8a569d0831c76088c2ec8ab587722c9a547c21915651b8e625804916462aec003838506de0e1c1a18aa914462abc7a581b31e9a179c5698ab5151e1d1c33886b70cae22d445788a110121b8c9c94f4d96462aec0968f1e9e970e0c1c2836f06863d2c2f38f4d266e04427a6c0631b253d2e5698a8f14861d1c3388f438d6e0cbc99f86569897001c18a8c4b01ea3a461f888929b2744547774c4b8092001c00b8c470096420a623c69f000e0e0c1628ab311260f9410d4c1184362aca024c04901de1072024c049000e0c5407a80512105012618a804901e92f0e1c283870b9d2efe5df81ff04452efe9fb8228973b29c45318a6f0ce251225c1c43700252dee00a935c9647001c5918b77870e0e142578e8516c70e0c5a8c36f04512d3623486a317852c8e0038385070e0dbc571851b163310bc71d4ae3887638ea56ac21303d52b1e00b803d00252af600a90669577001c1b7936a9567005c9f7805495331a7c3528ac71a5e364c549ca330cdd173e2e78b22947304940908e56946728cc51c80f91517289c3a38a2e94732a5c3a38a8c946729043a38a488cdf28b454a80f9148d0b5e51387471459084645a88af1142202410892f115c6297c5a58abc84232a545278b4b1515080e21584390c19078609d9157243e02f2023c1c90ee61002003c211000e011c0fd8b50808f408418a8b4d062a078400382ed07f2071c108820305ae2a5c18a81e1000e0bb41fc81c704222a54023831503c2001c17683f9038e08443378a4e94631ad429583b526a519be18a81e1000e0bb41fc81c703920844546821103c20c5400382ed07f60fe40c681c7036613e451c87391696229c43985610a560c540f0800705da0fec1fc81c704222a643ae8a9285af080c18a81e1000e0bb41fc804707f61ce40d981c70cde13e433d83550d6e195c45a88af1142202419782d703c20c5400382ed07f206cc0e38a46865f0eb419742d796964e4c16b904f01f228ca337c31503c2001c17683f9038e29740f08315000e0bb41fc81c705aa1a4456a85b915c1080e18a81e1000e0bb41fc81c7288a2aec18a81e1000e0bb41fc81c9288a071c5598047062a078400382ed07f61ce41fc81b30422511427b8203173a312c1d680f906aa1adc8278813116e0b5433786568407011c27b831503c2001c17683fb0e720fe40d98211288a19c4101830d0b7228c432b8a77916a22843544a31a88a0c545bb8c4690ef14ac1da94368caf0d54a24420396f62efc1d680f906aa1adc6089448808f0c545a694ad062a078400382ed07f206f40e393a0800f0c545a680070cae080c5188a7703c22c6443b8047007a014458ec91700252c6632b8a3114ee001c0f094ad10f24e840268b82962f2c5c58e8b66962f2d8c58b85b316312d8e2db85b916c5337e21894029707071c04e4b778d220b525baca250cea28b25b6c6750cf62dd253bc1bd02ad28c6518844114ee06f48308cdf0d22005c5c14a77946229dc0e4953e96970c349c94a31946232048b887110ed21d9486a800703c22d2c5b680070b5a2c525b6c3150096087a5a5cc81145528c60038f4b07760ad40f08b4b07fe06f40e39445144a0ffc0de81c703920c5416a80190d0e) (q (ReplayFast.packedGroup 6 0xfbc04c4037814a19b4274872503120442006c315000e00f40f281dd07c201e41f28049008e0e141b78387058a003401f8037226216ec351805915ad0f860038383070a0054040842f16c501e650c8078814f41042074079800e0e0c1b78a35062a001c1c2838322ea029c01e81e50f6a01242c6836f070e0b1402c85bb1aaa12cc28c85cf00f2395c7238e25021b157c82d4079881620b4425812d1e264d1c73d405983c21464259805500b200ac03c87d4814f0c54003803d03ca1ed40248383070a0dbc1c382c5014e12742598a1900aa355476d802b021a0ad42a18a4307c22a6402c4a43880228d61dc822294330c5450c800694531014215851b0911286e48e94da94330dbc1c18a28814f0c54003838306de28a4053487983ca1a4416294db27ee2e0c31940a7862a001c3da8047070a029c00387b5005e01240238383070a0e1c50d8a17145e2dd45168a27143209fc0f98747041d18ce36790ca809300f40ee804880f304840968d20809321e4003836f15c60c5400383850706072403c84a3007a079407a80490c6607841b784b902263554514c7d7044521e65bb800690271cec52f47d599aa046466c40499f1a023c9ae8081080201242bd46bb9d0a507a319c047000e0e1418a81c900f218cc053c6c9014d18ce00383850c6612e459846338d7601e40238007070a0dbc1c383150c6612e4511463383920d0c25c87d508020ef44098a2904fe2c4c58f88790c6618443224a29804221e66ab8b5290272dbc58d8e9704fe00823eac4b9055e2d3a35dc079095e011c0038383070a0dbc1c38343062a1aec50c87d5055e2ca23eac1c916222c845968b2b08020ef4597873b01c222743ea47d787720a6420046c987720a6c20046bb800e0e0c1c386bb09722ff235dc047000e0e0c43c86bb182a1b242518c0a8d93011c0038383062a01e41b78beb0d6e1f5c0e4834310260eec3648400902730745c4832f101a215c6b247d783924144364c2af14dd1aee43c81c9000e0e0c1b783150d762fa45db86c917de41441578a628d93001c257838706861cec35a8a288d7721e433d84f9000e0e0c1b78343062a1adc35d8bbb10262ef439d87d725da22bc40486b10d91204e0e49051055e293235dc6b7057e1a5c33d84f9000e0e0c1a1830d0d760eb4197880d102622dc32b873b146a0ad425181f10fce031425c8bfa946b001c1c184b917fd1aee03c84af000e0e0c1c38343062a1aec5218a688d7701e40e4800707060c541de86bb08022e1c1578a3494d3072460c8b8b077610041578a7294871adc39d8a2994524bb243cc4af008e001c1c1836f070e0d0c5dc8c0517ca0c3435b8a69180e1cec5218879024a4bc243cc879101929a6257800706de0e0c5f282bf008e301434b8343056a128c35d81f118022e041d6832f018a53ba521c4af000e0dbc1c18be5008e301433883870cae28a645a887991421f523ebcbb71e862de235dc53b181901e635d80790ee6001c25783870fae13e425c8c728faf1dcc25c8c908fab0c3425c86a90cea19c463a46bb8ebe1dcc00383e50e72011c1c2836f070e0d0c18a82c5167e2dbc5b88b730ce2038444e86bb166618cc30a8b6b1f261f5c58d46bb800e0e143b9804716de00f469c934103ba2c6a03cc00707060dbc7b380790f6a1dcc0238007070a2c52053cd39162901e600387390686029c3ea86bb0cf601e435b9449116a22bc45088090d620cbc3af87730e72011c003834310f22ebc3648cb090f31ce43eb43ab87560cb203cc7d50d7619ec05380790ee6001c1f287390392011c1b7831510f21a8c69c846903e203d40178a29041e3142514c27f184121e66278c508d771dcc003836f070e314c3b9873910f2202435886bb000e0e1c3af877319651aee003838706861aec19792f123ba03dc2908f33176121e63ea80a70ee6001c39c8047070e22745a58cae8faf0c3435447d58ee6001c257838719361dcc257800706de31240538773095e011c64c80070e720d0c186867114ee5122053c7b50ee612bc0538bcc8f6b077401e40a7800e0dbc1c38343014d1b2697891dd01ee148479940a78ebe1dcc39c856d1782029c07b80f91e662df2053cbd725e21aec40988b725da2f5203cc75f0ee6001c39c81c9095e0e0c1c2836f070e0d0c2b980791652300c0f080f717d2305c60c80a7267e4bc2053c67b1e9901e618a81c90ada001c1c1803d03ca03d4348838506de45c403c8081006e10ac2168c0d29b6044405386670b35011e01e800707060e141b781e5008e2c64040464d877a1d6420040b9a2da1204ad54047800e00f418a84bd008e03d405c809907de224a0f0d4dd1f3a385c08c8e24817307940ee869f07060dbc02a8ef90445011e748800680871b247dd403d808e12d4023800707060c5401e83ed07c203d410a821909662d3201ec04708f22aec0038383070a0dbc1c38343062a036c0219175017200f407a84af096612740c681b307e207822f3c0c50a5219320f0c2cb03c2179c5668a9714922b14371c52901f20eb4062864d82ea1f5c3ea88571016123c326832e8bcf13dc55441e1945228645178a2d144e179c3a381e11cc100f605c8007070a0e0c02380430d262c8c1c384af09662acc01e8471091100f601e8017158e507446484f711d1085600b8ad48173001c1c1836f15a6) (ReplayFast.packedGroup 6 0x34fc3c18d3d0bf61f545048017042a503c0f782d32196285c23092f9066a53cc2ed83c50cda02948f24a178242226c78b4a0982b208cc1168dc724a242c479587930bb23e848aa8e7e8fab08cc0ac8f170b1a08b473f87d50bb251d479547d5844a098c8cd8fa48bf7177419b8e3a82b308bc1168159284a174c112826302e64be473c8fa514121eaa0acc22d045e1f5450b85d300c609f4112936b27aa5374193846102b228640f481ef0016005c50f86ff144617ec32280650c4e42b43ce84c91f3e4572511c06304fa02745154a1f83f64f041d04a19845a08bc3ea8a1727aa1184a6e82cb26d60c9c50c8f1322be028450dc48124392866032879d0f3e3e7c42490e708c9285e8ec8f0892271a3416a4845a36207ba3eac43f0ba62b9430695cb0c121bc43818d3321960894aeb84df1f7e189c37e827d0c89118642284611d76244c76282331c221f5475f49139cca244c75f4a098f3e40f4032840b0b1a572ca6e491388c23aec42289131c2208bc75e822d0ba64d1c424879f207a01942058d0f03c1244e9b59151077e211411685d3088645c473283e51d7e113c44ac60d08ca1634a434845908a3afa433c26310a709347f548458faa446470847d59cca113c23288471f42118475d8fa51f2a098c8648ec68f6b518c99c4791803a4ce43d48d6088c3118470891d91d82399475f84611c22000c12992a902723af43848ff71bbd11863c88db304323afc732844f0c42023c20a82511d8a3f5c2208ec102b63f2c414882d1f423eac4258461258e152c2ac8ec31d920fbc15882631c251e4675f92c5269e3b1a054c58d01511cce15e83a71f520b3a373c4f3032e1cf4518450d8a1a51e2371c30f0ce250d20c8c30903223212337c6751aca214c35446578e9a195a335c31d205919760cf84f7112a4b8a32bc309033e4b749c943c5878a461a2f5c3c52a010b3e33e835b059d179e1c990068a17142c2bd45cf818603922ddc38529390e3e1c785918386577a29ac533076a3594a1b8859118113a6343942888d3041c0c140d781ae4d82201c29f282d0f961c08f5487c31b1c811860a873705549e543878b1a029a18ac315070e01021ccc5c508b6211218ac5df062a0e6c0204315862a010407d8ce2862b010402282b305760c546668cb7003a2e3496c4315808a0c5402042bb857601021c3c3991af90cc67d18bc885af1c9c867421f838231aa108c4b109561dfa02cc71b0a69010602082e905ba0b1410f90ab1a8e01b42ef82dd05d2010410f82d7045a0842020cd4700da005c2ef80490cd219642c9859b2a0627b4641804120e9012602c866b00910b5e3348659058a166c0f440598732012411686690cb20b1c162859b066207a2024c3870092338c02c82c7058a08ec43383992b2a0a5c6be85c305ae07a2198c29704450126198805907c201246be43e19fbe0ab457b40498092177c31f43318662016431e95331af90e1e198953300d90cc60248d8300b20cc45c88cf28663012402c8d83008a0c560488e4085af16342f542b58e7626ca13fc06722223eca107c5a11379064e1e7828880b3012457986408093083c5048193009244646844049841e01240c9827d04fe164451b82c5004a11547d291990f561ec410380590f3e41548368d7d0512005c12181ed00d605cc2c683610be109fe88c819399c60ad46664049858e0124671819319990126107827f009216447e9427f841e09fc2c88fd3197909fe13f820e856b1644964427fa1121e9487992748423340492e8cda841f100c1638d471a02064e3dc92c880b30b1410380172026079a024c06d1979011e3d280a70a8e11e4a9685f0807f14f41e480d50e66198c24a403d876203043ff4037803a45ea006c315001a00dc0e380f4806f003418a80f5000f001caaa800703662c8c0248047007a00dc24e84a703ba0fc41c2836f070e0d0c02c803f15260e1c1c1836f070a0fb41f881dd0686016401f81930b9e083caa88e16841f173c1a1820f2aa23b3a107c233155e083c3a38aa8841f2a5455c86b7066219ec99f86e6832729c40c98a6e807f173c1074037807a077400383f1036606345918049008e0e141b78387068600fc2e78059006e083e51c95511de100de1078acd15c22b1454b8a49146600da107c20f1596295c5468a41157e1a5c186873b14660afc1d686b7018a2b3c82782b528622032107c747152a2b0c3378037148d016627482d7145d00fe00381b3031a01241c2836f068612cc5448aa7155228f43718a22806f0eb42f3400d81de0124023803d000e0e141b7838700f20f84006803703ba1ce43488343002210ac21b8bd91452044c0f08a1b1232248c4928913121e2db45a584f31ec500de003803d0d220e0c1b780370cba4c1c2cd4037862a001c1a1838706de0e141c1803d008e012403c83e507c200340f2801303ba1ce40178691058a11a40f8803f0966013425385cf09d2016407b82110d2e083c52e8a5314aa293c338846b057e1adca2480370f21084607b873909d2173c5708a9515722b0c15f86b70cf61a74235879125da00de2be80370421083e2e787390d2216dc1078add15b2161c31b9002841f0c34338820f0d52227c4218b9d0cae09fc5488d3914e913a62e78a25142e28bc5ba8a2d143e5124a198b4a807f001c03c803d07c200340f281dd00aa)))) (q (q (ReplayFast.packedGroup 6 0x34b4695946b292e4464777858d045a005c52a821522a24dac84182d1078a07bc027836f039929a62e28802849f093c534958894d734a4693822d14ed093e5358a69005e04b409084610272018c08b801d02e615d41278ecd012e2a2c773908904661e747d08d611dd22a24ad286d1212a0214043816304c6074c1ba838b220d2a2e2ba87092ad22a2623c8d6e849f15d46948d27049e29dc1598ee694ef10fc38491e1294a146a53ad35729c6121437a4a718486428a537c5d30496507a535c13b287a29a6ac3889894c7177c036949b0e1210fc2ba95690a3611e499e822d294a4bdc2258d2f23c1295e769947d1ccd294e31c92d6911740f43cf843f0ad613644454a4785c60b7c0c448458e8e13cc2f746bb8d762fdc39d8bf48d771d0c39f8c1a87df307c5fc874918390d8e38486ba856b0914422951283ef0d8c2c682b51cea07dc6ff81591f9107de5238249148e07dc21c842b0016363404042b5948e0ad40fb842b0016000c1f78dff1d060954040935d029239ec73c95b308c1291e15a8e7f03ee10e4215800b14a6000c5238dff275201f2529ce770856002c73a8a571bfe091403e8363056a294a52bc2b51cfe08c4278836394ae090c1b14a5794ae002c0fb8a6914c60fe252bc2b503ee10ac005800314ae37fc0f582a91fad29a6188831903d9298e0fb84390fab0edc1dc822a86c707dc21c800b16c607ba15ac2b51bfe39e422487d50b1a0d8c1018a4d845a49d21b1c3630b1a07dc0058cff19fa293c4cb85fd07fe0aac0f543638b1a07dc21c842b19fe33f430486050716265c12983fe856b0934005842b010233fc67e82b526ba257c0a48e7b0b1a293423042b5801610ac03e81f7087233fc67e82b5132e0ffc1578e79284a182215ac2b5040616341b1495f949e098410141f792be07da52fc15900cd294e73f84070b363f8c34894a3040e294c9b38da094a7013c025897b11f602c44da495f8b1a1f56a4b8e7886c710ac67f8cfd132e4dbc74094751cf107de0fb87d51bfe0d8c12f895e86c707dc3ea8dff14a639fc122836294a71f546ff842b001608b403e808103de07ac4af8e7f14a639d489b82ad29a9294e1168439046239dc1bc822892bf002c0f587d51bfe10ac03e843919fe33f48358a550c12265c73b82ad1d060f3c73a47d580161f54116815903d639d410391371b424f9c73c47d58faa257c21c842b0016294c12991fd03dd294e67e8cff14aa294c73b495f8faa33f467f8a551cee257c1298a539cea294c1e78e8292bf10e42158407001610144af81eb241218340fe915312c216cc4b24a55949e09741014a5399fe33f44cb824704051f5673f800328d639d21b1c59312bd07de1b181f71cfe101c2c989a91fc6268c3ea8dff2816120473d47d583ee0d8c0018e7502b2090c4ac43638faa07dc73f8e7706c6291c4c2c09911ad1f5673b824506c707dc73f84390856002c4ac8231046a39d46ff807d218e0a744d641f7887210dc215800b086233fc67e898512b21f5473a81591bfe419c5298363132e32a411485f703ee1b142f3c5e703dd294e4c289590faa39d40ac8dff0016101467f8cfd149e330c1018e7b090220d44d147d5930a420420387d4930b101c52989850fab1f547404a538bfa26b24c2c24b1309265e37586f72195261615a863713590d8e15a842b0016097c9b78fd506c63a023eac5a906c716844d542b5856a39dc7418a530dae091c73f42b59cee3a0c4c28e75079e0ffc52986d91cf61b5c73f820312b21f541b2836306a637fc48a8979131e052c2748f91056a26ba4c2ce831cee294c36b8e7f087210ac20382410c1618e474085a90b4225841af836306a626ac4c28997076e3f12529ce7714a6295452bca47048239fa52ac4390856002c4b38a551cfe08d46ff807d218e0a744ff4a55887210ac203860b0c723a042d485a113f1294e7418e771cea0ffc1e789b0949f1bcc38290ca949b10e486d8a1e948f03ec11f8dfe948720bc7e088310a8e04f436e8501084a17a251ec4cb0daa48a251bc0a1099a12048e68829105e3e7c3dd8fc1261528d636090a08fb3033424a4175875a413c0ba87d9102128ce1d292de94630df4a534a2f890213f442e8861100620b42e191bb22d913fe8578805257213fa516c10f0ff922161199265110a1e9c8444a25abae182a511c5d3088610f2510c7590e61286e35b832e94330e241fe4a0981622ba2425c1591c52286478b90c91ed639fa3f5d39702e2134c8bb461b968a1eaa11cc829105a412c425854b2bc903461a181591c5208b411c87eb1012502c78f90bd08c2034430d82df281e371c1058a09064e457c50d87cc9413034413e8a2081a3006485e846105e60bb4504822904462efc21a85c3085e10ec2ec8263013e02047958e7f0302045c99680d11e4a152438b802527d92826a058f1f003242f42308a23141207ba50dc7971f65186e50d861b14470c9c2c6940b1e3e42f42308a1fa352457a30dd40b1e3e006485e8461068634f469f827d0452088c21a85c3087210bc21d85d904c60f140408f2b022e028473f827b08b64cb41e38f250a920344009801b1ac21eac3d887cb111a457c615861a9437502c78f8019217a11840f78a090452176450ccf2b1e2e39fc50bc2692591282609280a105960c9c50d915e82b308b4119822f02b2) (ReplayFast.packedGroup 6 0x152c0dd80190da20794723846d1c91079602181e503be17dc2c68787022e11bc5e384ad09762b9c639446f88de4542282c6311ffe18aa237c2011ffd11b62658481277d111e021854b0b1a416a04ac6a30cbd010ea1281bb0086005c2fa85f70b1a0254236846f0c5618b422382631d3e3784205903f116511be04a81bb002e16342ce8d751bc211dc2058f6d10523eac22893c288db02540dd80170b1a37847b89597081502560dd8043002e006400585f50c021a242fb8505091211bc236843d0a1a163404a845d26ee392204ac58d08be150c0b191611556476470a817b0129143628280190bee163426584790da231f42a7850d0dfe05cc09e88b08a1b393c8b6813b260914162fb848118e511de351800b0b2e17d43009167087a1b0427093d2837717dc1ef847703be14145e386a30de2005c2cb860315ca40a48f084c7097e03342d682e101ea06ec55545099e160212282c3df0de21bf400b8019001600242cb85f50c02180c34485f70d3e3fe416e911b27a640a421e924308be2aac840809688ef143c00585f50a1a1c24004860308ee14e438a95d688ef1c242fa86032bae00242ba86030bea1414287822502260efc08785090e52062406a84768e53143c28286f10bea180c40b8113021e4f4c11283bf05ee062232fc69f178d18a624d822f0041010e02183df802e1072021c60315ca180402186bf0d42077c2cb85f50d1217dc1ef93d280871afc2cb85f50c02180c34480430e5a1c9c57288b6808717d430081df0b2e1a242fb8043178e1d447fc82df1fd9010e350800b0cbe459c021843c87bf1afc31483df20461cdc3948bc68c53006400589730dfe1bf43a88bc70c5210f42738a1982be1ff45a749738d7e22dc17682df0b5a3fe45e348b7a5aa002c350873100864b3a324c6490e411ca617687290b55216e11982691fa121666e690648ff317f43b087108e1b0c7c38642d98a4e1ac47f7943705b24d523fbc319055641423c7c73b0d6a4bb2356c243281d1a0ea6683c1027a38922f7c6c50e25179e341859a81a3034478044a992e61d244b844038ce24b7c35482d9202d0f061e0812d026238f21e0d4cd1c4100a6014950a8763101448a89b127a6179a191c0c1074e1ffa16dc6710e8e1aa2166c7650cd507ee0fd8c35192507ee3438c3b03f62bf434280b118ed07ee355868718761a1463b8681192a12ec2548c7f18f20f045cd944710b640140fd8c5705fa0e9c1ad832303320f620fdc68518ee1a1c61d83c117361a0464a86ab097631fc2548c7915c602cc5aa944710aa202c3fc88590a52150c34e82bd0d06321c0fd81bd184e0ec4166944305b62ffc0f9840317950b361668ad706250f0635586ad0d06321c3438c3b0d0a31dc3408c95078217bc62b83bb036610043c782ff15a51e3ea2180b317fe28645aa45ef8d0a31dc1e08681192a1a1c61d82cf85fa0b3a1e0c0c90d02325425d8c7f09e61ab43418c870d0e30ec32c869f0fee1e3c40488b701662d541e08af3184e2a343868c8d0b6a2f2a1e0c6ab0d0e30ec3408c9507760f0462b8c45064617ba579c6ab0d06321c3438c3b0d0232545798c5706b60c8c2c986e495e751441a18ad786e62b5a571c0c1018a2bf42548c7883f7224c61d869f07720c7433586590caa1a143418c7715c62f2c14981fb080203a40588afc95c7321c2da8c930b623232191c32309763fe463f874b19292b862888fe695b3041c1e083e495af3fcc6224ad587f609041bf4ac7837a430a42bc319053e0fe20c8c0c50a521d340c883091046228442b8ac695a72f2c1548ab0959f1a0c61a4acd89b2146a565c1c1036a2c1a563c48f0c961aa2562c03d0f7e1b0a561c1cd1c2d05060e6814082eb03e40ba4ac1923a02bc4e44a9381f22a4a55fc8ed122202c448c4abb816602bc47a45ff8bfe092455cc2af01312ace4838aa7815a248a01ec69b00792a66157875d152a17fa01ec1f900792a5e0e38fb0952b09743234a93818205d22ffc2af077a1d74822939f036a17fc85f864495231ff458b461d855e1d7432345ff8d963ff47c8873121361394008861d0bfe191a547c31107060fea546c6a304020be2545d04d29cd18c631582010c612a26ab685ac94ef1574ae84a6381923cca35dc6fd087e18f412994b30c16533c2cc920b090a4a4a1f7c6bb07dd1316260905309891f8e352953a8e1b07ec2f5442184ba4722127c5fb27a50736127812108421f8c0e6812d08c2045c3868a631b711c363868dbe94d715dca16470da8d60acc6da4421839a04b409084610272295c0b9870d1d9a29ac7738a770466164c3d287a10a8e20b42f88421081d29ae52b8121022e04b423081cd027205cc38495a508f215d4535933c94ef3b348448ee694af0b44386c27d062a04b40908461039a04e408b8093211e349490042d18e1a51ac096812108c20b4409c81cd01de1e0c7388a57089e11e4057948926fa1634323801721062bec0278a1094af39c4445c44f25ed108623c84208e1b0b440908a5685a30734096812108c204e408b8a6305a1135623c838685a315d4168831308964bdc93a8479045a1c34a55851885a3222c6ef8e68839b04ec0908ee3022e04b423080630ffa093c6dd81cd0892448c767946b08ca3bbc4238fa1234e39b20e6c0ef05a23b3c04983ed1cda075c26a81cc85a3)) (q (ReplayFast.packedGroup 6 0x92c0fb47b58b6e239a3c8c8f3126a06844974665899a54a2231c0251ab5107e0fe862e841f07f44a141f7841e08b420f81f70476008220fc03701fe4464715420f806e393c07f8f1b03ee0084129800283ef126c01b80ff04fa0f341ff8984806f03fc01b8f1b041e107c01081f700e2092424d83ff079a19920fbc0371d4e009422a80ff1e3610ac005808103ee4d740a48f7315f23baa0fbc41f004200dc0fb8f7d01fe3c6c24d83ff079a08c44ac441f806e083c7538439001608fc1128263052a3e943d5903d2b1a102a107c42b001601f411f842b001601ec03e803701fe3c6c010941711ae0f349c241f7806e03fc78d800b041e4a047b2841f03ee0082107c037080e1e4404784630c7210742d4820f1efd118e01b879104b2118c6c38d89087210ac20384310c12182c34490ff23191e461268021006e361c6c480ff1e3610ac005843108c6126c1ff83cd10a632a413187911d4e3fec7d289ab0f622684836804f0516183c2db89ae8f2303fc04d44638856002c04080371b0e362407f8f1b198605244af8f731dd616348b081651d4d107e215800b00fa01ec940941687630e0411442d1887210c43da87911f1507de541849a806f0b44010803704b218840fb83b11b62007c93c82d1004200dc310825900164a0421c842b080e102c2c691c10c120ab42d4841d128a089e2da89bc83ef03fc2158dcb03ee0074113840b0b1a47049618f2e844f03fc21b843108c608e4794403785a200842158bdd022e222c01b841f12cd00de4b182d1004210ac7eb808f04a22f74445814b006e53fc75b4037806e3d7c6e14037880e002c01b858d03de07ac27482ad03fa1074113403781be00da4b3d4ff1f11258e168802108562f7408b8fd7011e222ca058c41083e3abc6f890431de10d4e1a983470696259a1a9c95906a626c24aac95512b20d344bc4955868e0d144aa48f3832e06544d34895887208a2445c0ff1d060ec601282d1004210e411f822504c64b62168c0ff04fa0b441d8888b0c8635ac0fb488b81fe0ec42248465108e3e84741802510ce4e0a332c12f12290ec6168827d0762191a227c42b001601f41c4807a8763002c912888b01fe09f433283ff09360f3446b8071112a235c03886d1022e03fc02284390016056c2278229067e0ec2445c0ff04fa19941ff849b079a235c21c888b00e2052caeb8895889210e421588949117002c912466581fe01140058cc3089e50944af444f950a3642168c0ff08720b440fb8025214a4b62168c9bf04fa03fc21c82d111ca026c027804d129a2414227807112c60a146c689ac889f10ac0058011010224840c7819b127226b41b8853914b10b4613e80ff09360ffc1e689ac81ff199416880ff011a3a9c6168db081ff03fc70782d18cca113c046841d11160b4432389be9117199412f917112b6050c0a781c1093626841a3835f06ae26444e192e512f5113e168802101fe10e42188e4f1e7222649648e63108e098ca1391510c8d0b4607f8665085602447278e0f1432102c2c680250b264b0c73091bf1cc503fe445866505a2024c07f841d00060094961844f1bf618e44df444f804a113c8b2488b8cca0b4404980ff083a000c21c84311bd2094c445933924f625143c98f7f055a509a445c00b040e528c0f588930b1a270420585b72ae90b4607f8665087200440108455004a0b444458117038606ac032923b0f3a3e847d28f9504c63dfc84f822506fa08b447991211c8a3dca479c43708623bac7c881710a8a3de2445c2d114ae03fc0128455004210e421b84310022222c032923b0f3a058c7d0810f1f4a3e5477582631efe05c484f82251ef215bc2a2941503a1222e1688d871b12199421b842b080e004409c8173039a04ec0878f73036e29d2168ca570cca03fc954888b00c6025c08b8021086e00441688139016602bc089849b11ea23ec1b78377009e23e4479828511e1295e031938d0cc928de21c842b086204e452b8339093503fe753866501fe024c9a78db1258a3ae207fd119004208cc75b8021046601b431485fb087208b4114840501fe347c9e940ff887210ac00580ff03dd199633280210016003c8db94d2943310dc21884630472397245bcd89087210ac0058405086208b48a7959519520cfc14b93d303d5199645b94d308562864727912719e2489c7b98eeb022e053c3324a1984fa23943238fdf1f72383a45bd4d311ca09f432380490016003c8da88b712e6091c46749739b1209f42028629049e295245bc8d900a2231c02e844925ee02bc88f481784161e4239bcd9d1cc64f1473047298b26290a38ac123146d1a0e6648a551bf1199651b849a8cbf1a242cd4601845e45e403345f5922a263c1aa89b08a730b8c824450d9f42455223bce15024a391a237c011021e0df408a4451849608a2223c17b21b10f7e3d5903d081d0216228802502d6021492390e88593506430740a5859202949e941e585c20b549ec41df890235ba0ddc4cb0a9e4efa04acceb26223362021c3df0376077c00c85f700860794223809505ba0ba47fc846d9ffe2f1a04ac46d0de617dc0ef804303ca025400493d308ee2f1c256924288db17dc00c81df0376010c0f28447012a002c00485970c021a2438786650d821b1429c91e51431111e37f857102c22d3c1e0c683025e0f020f2c4470086) (q (ReplayFast.packedGroup 6 0x14dc4ec80c5065a20341e387e682d309bc58881bf057e24ec1d383cb03ee101c25488e71796259414083ab101a203c40587ef10420f540b481f103f216ac16841698fce05a4136426f962206fc49d83a716420f2c0fb86110c3e189416884a903f2239c5e5896505020eac3f6826e97970a9caf341af857e0f2c018874916222c8458f803f12760e9c0fb8307018206bc3f38b6b878e187c31282d103f212a21e3c1f1006207dc20385ab05a207e40fa84a90a1a0f1c14b827a963f00c40fb84070d361a7416889d90c3e16ac29b82ed0e6906be0188749007e24ec1a583a7101a3fc201fc03116422c441e581f70e920f240d78b1f16d614ec01f8c8b0c4a266c4ec82d1193a12a461182bf069607e45e5803116222c8429d83c9019206225e5c907060e030c3f3880d1fe52efe1e4945c895f2efc44980310e920f2c58884af178627440578b0b0972093a5e1c4050d261222257c11700622c445908bb7086e10ac20384050a3a1a4c7fa899b0aea159c25789070336118407c818312752efe08b80310e962f0c5df8abb0976260405989c897871d241e58b11131202b40598b0b095e274255dcabb12fa02b447e4bc1939e02cc4c34bbf895a2df25decb45136626c439e89a697372e6c4d6494192822b5a5ddc9ff0e96278a5cecb9d21892ee625788f8976f10dc008811316d6043a590cb210e921d0c5034bb18d421afc02490ca975f02bc4834bad880e515a2f3c4070bcd257e005895f03dd2eae4f18ba98e9a27f25d3c5b912952e765ce89e90e8627925cec74d0e8a28125cdca010e8a278a5c8c3c70c4a2c9a5c6c43907630e541d84b89880e166a5c1c9fd14021cec4ff4b818e8227f25bec4370d0a28a25bcc43908620ee4abd4b778856002c03d82a301012d9e1528b66889f10ac005844f00fa0a941ff4b75887208925b6c92512461d1c48e4b6b8a763ff25b4c2a508722d9e14d822495fb101c57e4b658f6a238a5b1c2af0c8d16062c089ec96ab101c005859b05a6079a3ebc0310872089411487d70c4a0dd418e8b4c96a746d4a694451887211425a6cb4d16a627a439d89e696a71d043a38a06969b280c502873d13c92a4e49a891d132a2a4c4804b4b8d1612225a4c4070b612d165a28a070e8a279a5a2c74b0e7e27a2588cb1114061d344f34b33887210ac12e860a96630e449ff4b2b8956273a591cff504512c86502873f14052c7e0188b110e921cfc9c88a04963700c44d889af0e761d1c4d99391134d2c661fd8b1586ea0e2c1144b138386239a588c7490e962792585c9070e9223e252ac6cf27a62952583c9bd03fa251257ec61f0b512bee20386a30b5a293c579c2e11fb5083e203820f13552b9e4e984bd15cb02c44844ae393aa02cc4c6494d8b6a253256bc6a10d7e432a569c9af151b16cc4d44a879a46409466f4a838b66239a4b0c9611375260e4c189cb0162240a53fc0b1120d29662db89c094af13cc48e4a37809e107250cc9c113861cec4e244a9895225a24c2c98512c914362868950930b280c1af89ae8f6b1ed44664973883a12e40294967883a258e25e805292c316cc4e042c980160b224afd41903cd25664fe89f50b6e25324a0c2dd0cb240b2168c2d113f122de4b289610b6e250239bd26300a51bd64e086838b6e26f2286c9430e92253a168c9f70e9226aa127c9a113821d244e14203940227f43a189ac83ef27fc4fe8749135903fe4f189ff0e8e27f201bc439048208a2018c031006e03fc6ce8c2d1c9d03fe39b802105a203fc0fb864681ff03fc314850d22323c6a0fbc03100921bd40fb8405049e080c3418a4f143a3622127c58d081620cc3cd90b11992093a168c0310e6e00840fb843908560b44304860b0b1a102c41987a70f36019c85886291992331c52742d180621cdc01086f51bf2082c1688eb68e6f1cdc45b89be8e6f22dc01886f5080e1cdc31c85a9137a16847bf8c2d1bf51cde7be8c2d1bf11bd637a80fb0e6d22de018841c8e6f1bd40fb9081006e00c42ef87368deb00c401b80210dea4d946ce46f5a8d60082018c037116e00c470786f5004a3c3472e80ff089210dc218895f1cae159c8259378916f22dc37a450d8c52143237ac6f5093600dc07f8e2b027200dc07f8e2b00ba2a1c01846f581fe00dc0188045086e10ac203840512b238ac6a189631e461bd444d8117146e40a428e4963806e03fc4ac91d91c55256607f8037116e25644af8e5692b300c445b844926e600dc67c80ff008a10ac20380110f9640f4204847928da256472e92851c3922de018805d2abd00c60fb803701fe393c018802112ce0264467450d804207dc07f8963093500c601b8e4f03ee10e4753803100ce14343ce4031806e393c07f8f1b1d4e48f4775802508aa10dc00888b7025a00c491d48b79b0e00dc727849b116e08d47be49679b0e08cc4b98f7c92c70ffc53f48538016003c008941c83ef214c01b81f71cae03fc4afce2b150a393a0fbc03710a6383c01b88531c9e03fc0fb8cf919ee38ac21584070022009450c8f0d0812397423c946c92b310ac20384050dea40ca479c4811231222eaa69245032e0992429c853045a019c3d0882d03ee092c7e58eb690a7214c11680670f4220b43ce8fa103ee48f4749816308de092c7e58ef688df10dc237485381fe08b403387a1105a214c7e58f2c90a7) (ReplayFast.packedGroup 6 0xc741fd81bd053e06bc54a429f828206bc21c82290366257a0dec1af02820c741fd81bd08722d444af8140837b06bc0a0831d07f60e245478b7d178224820d7c1af018a2da450083e702820c74005800f002206f45108735053e3b2c647429f886e10c4147c17d289506f621c9081051e08ac0d7c0c516d228041f684370016003c0088f911ffa0f0c0bd9081021e0a8c14f81bd00a653520bac437085614540af4141806207e40a0831b035e1d1c062817510a50c6e15781cb01fd05060fc8031035e1d1c062803f080e07dc4d989a702822c6c5df861f0c72194c168859b1519050601f81af00621d1c4d38141018a00fc19189b283f300c40d78747018a00fc0fc89b3134e0c6c191c56f1ff90c6e01881af0e8e00fc0fc89a7063606dc46b431b807e07e401881af0e8e269c0a0c18d0282070c46b4141802210dc08a803f125e263c35b80310e8e269c48a85f5065e03e440688110fa6050427c89a317720eb415f80c5007e26cc01881f716d62fb20fcc031035e1d1c0c680c5086e002c007801105fe045c0ba8b4d01fe50741de8a99036a2a5c4ae8935021e24041b28281132a0afc35b83ad14362a4c406852117da549c645862513be07e44b7417580621d1c17f8117031a10dc00881b90396072408788e5119623ac4638175050223520bac0c1077a239415f86b706aa0eb41978175101a14845f695271916189447181f911a10bfe17f81c50396232217fc00b001e004448e81c128390a061408f9083670edc188836f07f506be062803f087226bc50283bd035e0c440d98a8f16a20fea0d9c03f135e00c425482ff01fd06be01f89af035e0c6c2548923131200fc4d7803101fe072425741af807e26bc4c482ff036606bc483431b8382239a0d9c03101fe279401f89af018a28141de84370856002c008831b038e06cc0de83fb1276043c491851b00f613dc140899b01f22b0a140c4390d960dc46ac8224835f239c0e08aa6818b00fc0188717035e2d345c182810e7626bc19180c505ff072c47340c580621cec25480c5076e26241ff840106e60c6c55940c580621cec4c486b50d3210e421b801113360ebc25483ff112a0e244918113018a253c18c86c9045503161a882bd05fe14dc4b881f30a3a10041dd893b065e03e440684610fce063c05980c5120e274424e89d88a6f1b2428ec31b095f02b44834323835e00fc01882810e7626bc38b8b83169a10e418883230d9211ac11544a9855e239a235c311076e0dbc1fe4323862200c439d8439086e00440c681b90392071449d810f120e248c060832313360edc1b78b6707f50c8e35a8355065e03e40ba88110a661f4c4ec814109f2125c4e84281806206bc38b8b4d007e26c419189d308d612e44848281038a0f1e0578924850300c40d7871717062d3401f89b1050212a41c283c7208d12a62548031035e1c5c01f89b105020c445a6846b064610dc2158431002214742bd849f0a920eeca15836f1a2912a601881af0e2e2e0c01f89b1078e14e2235c031035e1c5c50c43d593a602bc4844323835e00fc4d880310e2e2e0c19183c7855e23a2191c717006206bc5c18049007e26c4140869307562d34188832308010eae21c843705e20edc3194323839623a2140c28113a606bc0188717169a12ac50c428193160c8c14089f9035e280c2db8950864700fc4d88031035e1c5c5c18049169a10e421b840506320aac191864708020ffc17883b714a90c8e0e48ae4850306bc01f89b100621c5c5c18b4d080e16b447482ed05c20abc0e5840084db0b14136426f816224120d7c1af04de12f425889091126274c058898a84df270c0d7c0310e7a06bc25e84b70962240444989c9016226020d7c0310e7a06bc4dc84ad136906be018873d035e26e2136c69f087210dc34390cb0d9e0dbc27441af8976224c47d80b112f500fe01883cb007e1c5c39f8bbd164212dc4e1403f835e00c41e5824f007e06bc5018031079607dc5038afd05a216dc2868a3711d106be01f88931316270c2588ae6807f00c43a584af007e06bc1368b45177635643298321064509b60d784af007e12b4137826d096e2d244e284a11ab2194c35986cb09760c844a289b5137623ec4db8991137a0c140fa867b01861a7423582bf074615fa137c4bb0592273c48280b1044f224c4c341af895e00fc0d7826f0502089c25b89c4844f10e42189391096e089c80082c90c5d089e4df89451376187c1134281896e27145df8653064109be018874b04de00c45dd8323168906be257803f00621d2c0d78b4517760a04191c32313ba0b260df82c88647252c57e85b513bd0a06018874b04df224c19089810d0a27244dc84bd016224020d7c4af007e101c25b81af112607f425d896b126226f44bd88fb0d3607e417e80c10e6506be257826f035e08b401f82c9096e12ec44984ad130627144a28afd044d09be01f826d896e26fa0d7c4af007e12dc48b84af007e12dc0d7895b179623620dfc5f90bcd06be257803f096e070c46c403d860e101c191803d03e6238c0fe88cc82d3101c583403f80621d241e5892303ee2c44590803f13361b2c6ac816912ca2c4c5e588e682d310e49ed403f807e00c41e5874908720c9c35b834b035e2c2c0b4830505fa14344c481db045105a6018826f16220afc1e58b21163e24ec1d381692876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc472805105561da432240f3919a014421c840701e607f43b48b15150d03ce46684f916f203cc18c805108721d5458c40f38872101c21882ab0526107a075c6b90a5624a202aca7f1311014602888cd11ca0144a69800b001e014c02a84b9097a06bc075877915fa2d92075c0510016003ca69805300aa129c07580f301de12f425c88e9035e1ce447282a10eba003414b86f5060610dc218853f061a1aa444e889f1012210c07b873112fe0b644c640f7886e10c429f89d713d214d449a83bb14c60fe407b834325e21e3c4ca810712391cc605988450e62264c48d83b706e62b1a398cfef288e0b6449f899f124e041c53146f580a2002c00794d300a6015425988da8d9b27bc2db89ea8d93252c2da89dc8d731484293862312911ade29085270c462372343c3890d0d0c0e18188e68d0f10e4215860b16a919de29588ca89f310e4005800f086200443188a890c550c0e02884f8830f261c4fe89cf060619dc0c393928d0b101c20282c52bb5193634f86a10eed0a7e482829f130d192e4fe89f50b6627b2319c7151d990146472805111d1123e06187bf0f8e3fbc454848f0c9617fa311c40501aa12522ffc30f0d5116ee1878307135d0a5e33e8671131101460a087390016003c00882970e2e16ec46c8051031a15e43bc84b1094a507446d88dd0a4e17fa30ac1410e72269c4d185ff89e60b64436856080a3236402885bb052e1c5c0a084370856002c0078431002217fc3bc941d0b0612c4252851511b6237429f84f30a4e3c722ffc2970b76235c1d488d900a2231c0a08739054210e4215876d0956239c46d9441113a02c435888d325d2076c0ee86110c1a19022fac3bf26d516ee46c81410ee61dbc18c82970d6a1ce420381fd00920a84005800f00221074028802f11c6239ca0e88c7061e0b6c44e88a70d621e34235853b119623441dd86e911ba149c2e791dd031a067446a83f906e6232229dc61525e90a5e0a0853b02820a5c475875b0b06014446c45838016003c008858280a3014420e429791d605043ab829711ce235c4688a3306be0d6c46781db11a5160e46b941d0342231a2bfc57f134a276441289928aff173c47c88f7104a241a29dc75d11d514de35b83a306960cb228ec03f080a035424a856d29f900fe01f8141136103160a080c5140d143632987308543143447284390541143628688e709f3534c005800f09f11436474814111ca1a9c203863b0b522d9227cc96300a913de29489da895f0e8c1a583d6854b136c15243ab877a0eaa16cc73d05b112b60a98a6a895306ac234407984ae5082003c00700f111be221906a88d71cf443b444f835a16ea1fec31d0c99001e0e3800687cf0a546a543ad8ed61ae2166c68105990da61de954086ab0aec65d41418da2050214bc29717210cbe1238368864711546b6431b89b65282168c69b0b050a96331862285031fcc87b426f885e375a135c44d229107ee11d826a83ef08d4839418f828200fc4d880c5140e09f418a818f13fd06be0a088e8831f0ef4350800f055e0a6c155861f040a063c20e89c2831f002c0078736828306bc01881bd031e03fc0a082af03f505060fb8031037a063c07f8b4d035e050421c83ff04de1f5c1e1822884df00c40de818f03f7002c007801111ce1d1ca0e41f7835e00c40de818f169a03fc0a084370856004415294170bfe0ffc5b6851b089e0dc40e2c11303c1063e0fb84b9031e06bc0a080c5038a242c14083ff03f611ac1b9898d015a249a0fdc0c5028206bc13781c51216063c140889507fe058ca0b837108de249c07c899e838b09bc0b181f7031e06bc0a081c507fe07eca0b85ff06e211bc46388d501f223220fdc141035e063c0fb81c503f62dd20e2c7f70016003c0e2426f83ee063c0d781410016003c13782d10fee07145db83ff03f60dcc65542d1831e06bc062893f05020eec7c280c5035e05041ff800b05a22cdc04c88ea84df063c0d78141018a09bc49f83bb050214e40c042d1818a06bc0a084010632254c17081bd140a10e421594170c1a3ffc2db89fa85030abc475426f83ee063c0d781410016003c3fb81c5050207ec65541c5855e07120c7c1f7035e05040628a01077a09bc4c3846b25d626644908bb70972241407c89390a761b3207cc18f01f21182137c1f704de12e4482426f84de07da14fc0b1139d09be0588b2a849f10e4113c2a3044907de4df81bd035e050401881f70fee28620fbc1bd03ee251457e86f483f741441708625290107de0de8a19006106f60de89bf097a12c40de8227037a09bc4e741bd835e050406281bd03ee07ec25e84b1121602c44ea41f7863a41443fb82af11b20abc005800f12cd0716029841c837b06bc18e81bd018a224c4c641bd835e05043648439077a414466283fc835f00fc0e2829f11f206bc0de8978838b00fc4d78031035e25e43a389a7038a093a0e4c17108c1071625c84ab038a23e20d7c893007e00c406289b303ee26bc57e82d115a607742db850c82830504449803f028206bc0e4829f897a26820e4c97911f206f60de81c58162268a0dec4b1134106be0a081af038a12b40e48893037a23d448880af12f906f655d8919016223b20d7c141018a10dc2028431035e0bbc17383bd07760edc1d583e313d2267c49f85450d0e12544c689db06a2376a0d7c1af0282) (ReplayFast.packedGroup 6 0x22f442186b51f3226d415f92e303420aaa15fc307055712d447d4299a87211ac29085271262188c4db424f83424fd447d400d80a200f40068057049e0ef43aa8a97137e012456b868b0d02131a127c00d00a226e44e289bf0ed200c43a082cd1381089e01e842b00160e341c583f102d3020404c405780ae00f2066c299044d015e14c8056801b270c0a0800d0eba26fa02bc24f007900364e1814100a200344a280cd00ae26f2066c0cd138605040b489c5137226dc29389c30d6a050439c89c10eea0c345a482db12d622741d995c4819b270c4e286b502821ce44dc80cd137a05a44e08775061a2d2416d896b113a0ecc358872108d61484311893082d31dbc0d740cd9386050402bca590ede26fa006c9c3138a1ad40a0873900a226e41038319137e01243b78169138219c402b800d113a1ac429d846b12d61ba4498400da76617fc4bd88fb019a003202bc9c102821ce44db852700ae22fc45093b312c207744bd40578d6a050439c803d0a76015c9da896b126218441f3405180a226fa150c31504fa100202bc3b50a6650da029c2ab163901461d6894500ae270418680510e721dcc3b3875b1342270c4e283a90ce21aa4454900524ae26ec150805280a30eb402b89c10282270c028809d938225142dc89ba80af251401e8049080e002c202800f0d3e1db425d84a1028223ec02b89b713860c2c061869d0d022b5c33689c50d661b144c882bf075e02744d08347053a0a9c4b5895b03e653bc7cb43478282270c34f8049080e1014340866d0d8a264432385fd149e256c1428347141d027601e842b00160abc0e583ff013a0e341c58080875b0eb44e0876d22a605044e143ad840e05a435383ad0282270c0288960875b081c0b4803d0e721dcc3b3875b1342270c4e283090ce21ad41d486a9113a22a4358900528721c7c29d861112d60f9c4988533136e128c24b88fb136a30cc058835f12f6076c4ad42a180a2270c0a0877313420a0c4b58b490d05014e1eb835f06b6256c0f1897a80a300f4024842b0ece1a242fb803115ae27143a189a1055e072c1d6809928020ffa01ec8d9007a12dc25c805100a60a8434488e085431ed447282a10062014420385110e861fa44f7451191ca01240288ad70a2227ca029c4070016003c20e805303fa2a0c471420f935e2b4c4d485b9041d1446472805105fb101c3f442a1807a01443b388e481e70b14346866c807b03cc46b800b001e0044a0e803d00a21d1c3a682a0807b00f402886fb0a22236c203840500621be4376858311a60bf434b834511aa0b1c56c8ff50cda232c47586a50d3e237433788e68d2f014401e86ed0df21c0434b46fb807a014421b842b1192145c34586fb00621c04376858311a60d6434bc7770e6516ce1ab89568b07014401e86ed0df21c042038405058a19b41728912894f27444e685b3139503de8e684810e5100f6028800b0856160c03e807b072a03cc21b8405001e10c400888d7283a23942fe87f90e6e239c39c87530d2e1cc446980f7057a4ecc3628ad90442227457088cb0a8a23447f788db288e00f446e88c7094e228a398c58311ca0144215800b00f601f439b875311d603cc46b83950ff2239c39c85fd0022003ca0e868d19020aac38988c711b61acc3c794408deb17bc114458391ca1cc401886f50b06014420387610ea61ed43e981fd0fce1f5a3ecc3030ceb4ecc354867512f91f5e0798051086e101421880f715b207542a283030fb2239c47588cb11b61f5c46e40f78016003c008941d11ce23ac46a80f711a622e49d947e783ba239c47085b311c51f5e184866e8fa71bd4005800f16a51e3e1d4889d0d6203dc390473181e61e3c46b873111bd1f1e5d589ac8f1f014434086fa8e6f0e5480e46fb8e8e237a37ac58300a22e340b046778462212a2c1c0f300a21bd40eb87370b061a2c37d868d07822afa2c1c73701e61bd42c181d71a6a014421b843115ae237c46488eb0cee03dc8498d3a8cef101c20286ef0cee19b239bc8df006203cc37a81d70b0601443da874d0f8e0a843a280f30e6e34d4028878f15ae1f4c57189268fa710e42158407080a10c416284e915ae19b419c81e1124d1f1e01880510d161d1a3dac0f311ad1e3e079805117522ec45ce47378d3e1a845ce46f58dea1cdc3bbc04911c91cde008800b001e507439b8747006203cc46b88c90686014420384050dde2b5c34f88eb11ce0ea432b86b711b51d1e07988d700a21d144728bb111d51cde07988d700a21bec34080310e631d3447346f581e6014421b80110dea52d48fa88d711921cc446983590e661a2c05988da8e670044005800f283a014421b8407080a10c456b866d11d6424c07b83128e630044005800f283a014421b8407080a10c4a22868d11b62b5c33684f511d6424c07b8d8a8deb1ff446446bf934a149c4d940eb81d6254a35cc7fd12311ade20284888d470b9417883f88cef10dc00886c50dda044c43e461f9702278a20fc68115ad0c0e34582ab880a14442444297880e10144ac85810d4606bc34487c4835f101c27c85a881e703cc02881af06d20a5c47242a18d02239a14bc0510d7e1a841038407080a012430f866d11c61a043da41af91d606bc14b88df01e6081c005800f12e6236214bc03100a21d0416688e6835f01443b488e481ef1adc33b40f3919a)) (q (ReplayFast.packedGroup 6 0x80e01e8093083907d601e8437002252d4089810f0d8a06d41ee819083b72484006803d012e013c02881af080e10144ac869f0d02166c4f687fd0b2635f4377409583ea003425b80950406076c3b381e30b01080e0fa800d096e02541c88913006207d400684b7012a014401e8311074d0256006805103ea0a5c22782990022002c810842b01021a3421b82030062025416a82e501c21b1437682c582261ff4490409583ea004414b800d00164084028844f0532080c018842b01020b142a586d1086e101c202837b0e021bbc08983a90b1a15e40f0878701290ea601e800b07510a6625c84ab20421d9c25b80310532107c24e8743175d1276057890a892f28dc01e444f83ea0a5c00684b90956408447c8915015e268a14bc44f0ec61d9c0fa868d0a1e0e4c21c86f5058a10e4215860903ba0a5a227c1f50a1e00f40e18393001a014421b800b086200c42bd8711096e127c2a4844f040617dc1d4ca3703d50af628783950b2107d6006841d001a00f402784970a1e070c25c8051096e12ac24f83b303ea1dac1c69047011e05820fac1f512f226341d4898883eb0af424e889d03ea02c4485890711f20ea63a180310ece0a5a0fac9d511fa268c4a389c7083e1a641d485bb018600c43ff876703ea06bc4e6449d895e02c44858907093a23e2257c9d1083e4eca24ec7432765125e00684b9092e12ac55f4497801a12ac55d446b8092248220fc9d513a21d0c4d143e78d12101c005859b0dfe180c90143a7874e080a1eec69f0d02432a1edc38b273d0f5e4aa898f0b6625da1dac2af2089035620284c303a20354a63849480a300f421c80510ea64b9c11283a78bfa4042028c00d007a28dc1d383b300a216021d9c00b001e00441748049075f2a244ac43a78d021d444a043a5874e0e9449543ad91f225e44b489ab134e24bc15e830115890eae484835b11e90a4601e84390d8a0264148822a87471a7c21c842b0016003c008860b2406079c3ab837910f10b3e33e82cf26861b820abc33f02ad0dce00581ec8237177c018843700160c54150806d1a6a52d469383d3122a047408d8173166e338a01bc69f0d02101c202866d0d8a293c01b83fe86bb10e4215843103c20ce41e042ada22e05ca153c03d054e0ab431e830c86b3052459b40f986e203e21a4c43922790d1e17882e7132d0d1617383aa861b2eb4a5142db928e268c141896c857f10dc008822102250a8616e82e705410aae34482fc8533249c49187431229093e1349218833f187c50041998a8a12520c8c7c70efa00c20c0c18113d213dc49f4181830224d42938932830314ac29989d681f30dcc04040f393e226a44f78903123e0c241b0819b08050386203840501e503263af8141007a072c1de82a3282e0dc454b8539124a2edc4ce890901f217cc49e4053886e014a04ec6a10d0a1b2c0f1895680a71a3c51440518d122b5a006c051137200344d089bf01c2093c4e0874d061200c402981910ea6270c04e80c91046228416d40c98016003c00884af07b632b44c8834306c224c43658bc5163902764e189a113820c243a6800b001e00440c6819f03322c7449883c901920b6c4549005095e2644083818080a726844dc824f13821d3401883090016003c008877900a6067c0cc81a1163a24c447d8c8115b225ec3ec8991203621d2029c9c5075226e44e0874d00620c24024803d080e10141ee882311424e4c4da868b00a60a6435289970dde283c156859b01390a6640f86b1104622844e089b70a4e19243544053861a014a127c9a1036227143a283a9055600c41a1876113860a641af835b1186256c4bd900503b6093c4a2830507b906c602482be81c326fc024800d00a203840d882bf8eae107c01f41b180a200344df80e1134226e44e0874d061200c43a989c303220afc16d889d115220248028347036224c4642834306b651144bd41b180a226e400689a1137e03844e0874d00621d4c4e1819106120b6c44e8809019200f40d88344868f00f40c68199126203241a2d3b1128a0a14141895b12d6088429b8990857f27044e189a1061226e43a689b509e64e4c4538873057e0664498851d097d0afe4dc84050ac214849d64191898e26844dc89c10e9a00c43a989c3080e10140c8835b069625ec4c886931fe906464dc89c113421d340188753138619c447d85ff115240140d08309007a101c20292e114660f64498896b074641bc4c883e71fea1a3c04e40e1809226844dc8407138a1d141d48031057e27043bc8309068a038447d84c703421a2c1ec88230fc622844cb85ff0ce6166c4dd40e1937227143a28031007a10dc203800b080a003c218801101c226d4181849d163a14fc4db819f0a4e064418989310dde06c469d40e186120ea43a2800b001e00449c98657113a22a458e9005255e06644988ad901c226421a2c9b9138a0afc4e083090e8a012421b84050862014c18689b5272622747f78347190225ec1a2899115b2151449888a31aca26da1a3c343086e10ac005800f00222c7428b835906ba0d244bd895b13221a342fe85ee861b0d0c005800f00220c0ca228b1d06b225ea029c407001610140078011098e1a2c3f1866d0d8a26441a48052857f1d14018876113860aac1af835b0696256c4bd899103b62514141822112d50aae3a280310ec2270c14c88c3200a) (q (ReplayFast.packedGroup 6 0x38430540c5812a0ff401b80c501c31d7457e81410193254450185b713f1031604a83fd077a00dc21c84370856181430580c50a2a10dc203801112b216b417083f90d0e0dc40e28920818b1d7c06483fe812b00dc01e80c5012a1dc43b9800d146e06bc4ac4095801a00f404a804d0839025601b84370856145407080950839038601b8437085614540709369018a1dd424b8049087203ac07c90cb0d9e0dbc005837103cd03e601b84370856145407080eb068a00f40628775055e125c02484390862405435183f921960b8c17086cf02d203e408d82bf0bae19042fc8190823700f40628775055e10dc20284311516046a0c8c00b001e00445448abb162d03e6215800b010203e20b4c437080a10c40ad8107023503ae01e8037018a10dc215851501c21dd4157800b01d60c440c88385070605a20c8c03d018a1dd41578437080a10c41fc82ef0776046e2a28cec81d700dc21b842b0a2a125c07590ab01f30f040b08abe81d700dc21b842b0a2a03840628775007a0abc04c80370d2a125c075845104b62d52070c037018a107404a86ab006e031420e876f007a013c13680e100160c741a283f916662e240f640eb8856002c07c40e1806e00f421c842b00160a8c30585e703dd025606283cb007a10dc008808d07e207040da810f0ffa1ae417f90d111da249c373892480af101c32581fd0b010146486819b032e23b201bc00b00a2025402b803700622e745cd9153059256e201bc057006e0254028803d01d60644277811b033e06642ef86fd0dd6265c070806d02e635d41eb807123b2338a0ccc09500a2015c0758191033e003401e841d009e1a0401b8437001610c45c481eb00e2129429f81db000602640d581810331076e01e804f001607ac038843903b6565404c41db886e10c429f84f9007a06ac10181811cb6382479c8e32833f0b1c36283dc82372e3401b40eb801a107404a803700a200f421c8437086203ac2a281ab15b22f2c11440eb801a02541558761092e01440058405001e004408d819f092a0bcc54481db01d6089e36685b90b6a27da0edc9dd174e27920cfc00d007a013401b80950606130a08dc00d02360aac0068497006e002c0f58199822e00f41168071033239248818f748333226c72c947d1c11015e01b803d071a066402b87690769066601b803d0382003402782a90135015e01b838d007a070404a8051001a002c02b83ff0eca026404d807103b60fe418881e6806f0254028803d087200dc0cf8191019a06620edc03d009e064420382ed16f216ac4ac4199812a014401b819f032210e43ea8037124202540288037033e06440cc822703b60fe4171803d0d46003404d804f05220a8436290cb0d121602150c437080a10c400881131a2a151424a818106260a66097812308c10a4604a8051006e067c0c8819903b60b9c18a829904fa089a0cfc199006e076c04a800d007a10dc0088765033e0b1c17582e7062a52d469a80451a4e09f404d804d1a1234540cd892102ca0674477419f885643340cf83dd03b60a420cfc34907b9066601b81db012a0144006803d086e10ac0058031033e2e6c34f868107b60a8486584b10102145c1ae8920806f00dc028803d086201240cc86810ec20f74816863f0c8e0b8414e85d68333076c04a8051007a10ac005819900622e741ed82af02d1066602481db012a0144006803d086e101c2028011055a1bbc20e804d059a038436286ed022610dc20284311786244c26182e3209a0662166c00d007a013424b8769064a002c1f381ec83372474480819b134d0ab6006865105fa0b341568701086e0254218909305e20bdc35281db00a210ac005801107220dec0408113030a06045ae42cd801a194417e82e505aa0ab624b8372806f003401b811b892e17f400585f703d500de0ed809500a20b341568031023600dc5cd42ad8d3e076c21b86fd0dfe1d944cb8315296a34d402282ad14fa05ca166c1db012a01440c8819f00621bf437f83470532265c3518b7716c2248214cc2dd062a09f41fc41db801a00f40ed8297811a10720edc095001a076c61784b1007a076c04a81f501260034028843708560a6414b8031095a00340288095052e00c401e804f185e1a2c00582cd05ca0f9c48981ec852f0a5c5ce42cd887210ac203843123c6432c37680310c8e067a14cc03d009e0eca14bc739033e012432384390856101c21891e30e120b9417883fa83eb107400641db812a0144006803d03b600c40fa81c7097a2e720fac00d083a0254006805103b607d414b81d1086e00440878031007a013c04982cd0766067c17e864715f61adc9b48a4f15210a5e018803d086e10c400881b517362e74024902d07ba129417182df0d8a14fc089818a83eb025402881db006200f421b84310d022e740da8545007a025402880310d02067c5ce82af0d161014261849505c60bbc1fd87050c8d076e006800b092e076c344868d03d9076e0ed8095001a00f420e804d0092101c20281f50dde1adc9b441f5886e0044006809503b607d42f7811305fa125c3b087fd1246243c2dc891e83eb1d84024803d0dee265c20e86a5009a1adc26141db812a0144006803d086e10c40fa820303b6177c37586ff0dee0a5c0c881b50a8a0a644cb86a50302386449042998ffa11aa14bc3dd00da1adc6ba87fd11e5) (ReplayFast.packedGroup 6 0x10dc0d88431001a129429f86af0d3e012421c85a11e4e02569bf863480af12a401e4055806e10e421b8031001606c4024869f007e003435590cb0d9e1db421884a50a7e01340c684690f21014e24b800c809b00dc018803f00161db40d880510e72003425e84a509622424480890b120623fc47e867b09e60b6435a88af0b261b7a005c051007a003424b841d009a01540188051041e003424b800b006200dc01f877915fa014402981a10d92277a029c057001a01440298499094d014e01885bb001a1074017803d009a014c01b803f0ef202740598095114e275c3c685ce813b014405f4095806e00c401f87390166100c453834306960d843c685cf0d86264c48d89330d962f12029c051006e014a02bc00d007a10740268031006e00fc3bc8479012a130c01780510e72015c2dd8791013a229ca2080bf844e253a04ec8730f1a00dc018803f0e72101407280bf0182120424a89350a42158202bc00d007a1074026805100a9002e006803d083a013424b80510016015648389030b7223c2029c95101c2280a005c00d0956125c028800b139627442dc8946801700c401e800d092e00dc01f857300a2002c0298055016226241c781ea80ab02bc4914053801a00f420e804d015e00dc018803f005e125c028873900a603fc0794053807a003424b8037006200fc2bc805100162f2c0f54051806e00c401f803d080a014c006805700aa01241538051083a15b402693690ef21c9c39293d30c81015602b800d006e00c401f8053007a1dfc25c8a3700aa078c14f4055887210ac305830c80a3015c0068037006200fc01e849700a20154038830d0c6e161c04e800d007a125c028805500e20c342cc805700a6002c01e807103ce00dc018803f086e10ac9278439080e10140648037006200fc2c6800f0022152c3ad80c506f2052443c905b1aee553c69440c5a0b605ca02ac00d007a163402881170f0e10740268497006e00c401f805700a610dc215924f0872002c02a85990bf203140f380d50af21d6c3678379067e057204ec8b7006200dc4c2809d0b6e250c1af895081ab00dc018803f0872101c20280c996461de202ac051001a00f420e804d005e00dc018803f054e015c0298739080a19045d68099031a070c0d58779098641bc57e8495075a0e9405f8af5019219d402a89d0819300dc018803f0e72229c454878d200a03941d583d8818b01242c6840527a64da4673854b20b50146006803d083a013401b8031007e0a9c02b805300a215e4062809880a3004401b8031007e10dc215924f0b1a1de407580d5012a043c06281e10f0e0142062c42b001642ca028c4370022043c0f080511c49015e0068037006200fc02984370856493c2c6803d0872002c218869f0d562e2425284b7146e015c02481b1037e18dc865853f03ce209c06280eb22e213a419c80c92912391a064c787291250f2062c0370062015c01f86ab001a2e2401e8a37037e1abc1d1409d806200dc4fc835f1355015e01e800d096e00dc018803f0d562e2402984370856493c21c8407080a00443bd8b330c163fd412f805702ea05840d5811480af004421b82c480a7101c7f185df0d1e00dc018803f0e7200f40058405001a12cc51b841d095612c424c802f0ef21dfc1d986a115fa3fd42fc90cb03ce1acc24484ed00a6015c04e898f11ee266c1af86e280af00dc018803f0e720d4c37288b511421f0c02b80b313ca26bc0d08906816700dc018803f0e7219c42ff86a9061223e202bc57f0b76241c41288f880a700dc0644031806e101c00580310166015c0068497018a3f8c2fc81e72846014a062c00d092e00c400580c5284607b2062c0c5001a125ca8940ff8b72243a062c0b3018a050402b876f0eba00c4006803d0966107424c8437006e10ac28d8ab9086e10c429f802f0e7200f4008818d036a0fc40468181021e386448d892311da0c3c24785ce80af003407f8057006202cc006803d0236070401b80c5028203fc3ba83bd02d20a8c1c4885707f20b847ff895882d310e421584070c163f8a08dc031016600dc029800d00ae03fe2588030818b00c401b80c514060336258800c818b00dc018800d092e254406280cd01c316e44f840cd880a20d2062c031086e02cc01b842b0a36508c00680c5092e254420384870b7227c42cd85f92945031601b89fe816700c4255800c812b130ca6386228063025401e80c50c3a00f421c80cd006202cc04a83bd0016003c008901f07f20b8418c83ae8063031404a803700621d7c0a080e113fd03ae07f89d3124a13d44f34031812a031405980310eb21d7439c834301d6015a07fcbe314ae2462075cbad030d00c61de80370062038407f83fd0cd6063c28640e196c600f2059c0c5006e02cc1f883ed0282191c4ff40b3807a070421b8011036a043c01b842b0396145404a80b3001a03e43fe8b6d00621d7449040b3807a07043ac84e9037a02ca062c095006e00f407080c501d62a6408d8b33203d046e2158439006e025421b803d01c203140758a990c0a070400881b5021e071c0e58515001a03fc01883f103c603e43fe8abe81f30a5c01e40b393a62494059898a81d700f40e081c70856072c07084390c1618343ae8acf006207e41ea8b6c81c300f421c842b055e0a8c30540c5812a00dc21c842b07fa003424b80c5049a)))) (q (q (ReplayFast.packedGroup 6 0x37c6ea41f18b1a07c20fac13714ed07c622185d31f7907b67ae8a171d2907961e6907c83c3018493541db88ba06020e3c337045100a60b182630b4d002e0058028838b002c51a40d38016034a0e0c00b078906fe00595e081af002c06b41bd8016288a063c00b018d06c60059238835f002c8fd41a18016497a0cfc00b21590676005922e8337002c83a419980161b020c3c00b25a1060600584e2821f002c7da40d180163efa062c00b0879004e0058012801b53fc00640bf83f60ac2006c00d017e000c00680c502ea003405f80c504ae034431c810f23b239ea0a0c55b1e45034605f80c50892525c97b858d028238fc06e8e83257639ea05fc00d018a02fc0689118817f031400680bf02eb1c240ba822d223105d67fb934c82c3334c3c340bf817e226c09d8efc82bb098c06540c5801a05740628219002e479a0aec0bf141e04e444d414189023c82006c00d1c5200347dc8dfe8237002c2d2410f8b9a112444c9489108e16348e1942681d709547c6821914f20de4855400d81d611040068d5d021d045699591ae81d7043c0758161004a4b6413192691ac503ae0ae810f022a03ac0a04115822a06040a04115821e00540068f52821f30b46d080dd1ad63722006c00d011e03166168da101ba4d3c6e4400d8016031473a800d0882026c00a80dd1e0617649688eff2192091486682632812045c9988460818b003404d8015281a0312072c5d3291647da062c00d013603146b5800b013600340628441002a226442487cb0bb2442412290cd25a20c9ca0481171cfa1184269915c818b0054072810f02360914a04846109a6091401292d904c609a411282232aca031479384351f220d048538f2e821f09342e9915126d647dc1df859901e7079413d40e5889203cc74080e50cee54cc73f40e5889209342e994890b1a47da006c18701ca026c0758d6b1cf6003422482490bb2119442487cb21b6457a075c175001a043c0758449099a017c08a40eb9d0239fc075800c8237213402f84491f2a046a0bac015166e05242308261088605d42e68c430332066c22484651092211c3e58fa11f4a098c8af8327220d066ead98e82833339ec22484652912211c2c68fa10c1a3e941c082630cfd064624090af207a2014280916d0b863eda072c0e5030f39d401292c31ad63c0a072c0e5030205760b4815c8303061c087818108921194424884720aa3e847d28f9504c63caca889078830300940c041879cf639dc7408e7f22025462072c0e502ea002c22192391f72061a0c7c48109f9061e73d95231cf906069618f0e82eb043c0b4d3191131058622493451cf503fe2e680fe81cb03940ae84611ad61c5473b415d9ad639ea07fc6370645039623080ff01c9050678180dd1ce903960728f031dfa3c04075d50f11310396224806101d603cc266811b256e039473f411b9d020456012889925b221241319511100903fe07f809a821f39ec50b8f2081ff00540ad922481f3184c11440f39cee039478740eb9cf63c84072d4051f2903862e98a2481b3117426c80d58ace412a066c1230fd5032626c8568818b1ce4795864328163c3c1ff8231079e09145f940c388924f9ca448207228d03062da9488817f056488c40b3a1f6118204ec5c32149025616082c30f01015e0b88459025248ea02ad28f04d5014e26f947a80a3002c1e185a51ff901365799480807f1d9418e8681076e2b52007c449001e226201ec46d264d00de19a822a80630d6c167401187e21dfa006d0bd08c1002e01e800b03ea013c006400fa522105a005c0510016003400784b70b01003e01b8031007e002c3268051080e1dfc3bd86ab001e16b42d482e90e46432a007c9ed129a27d2005c00b019a014c018800b03621a7c0248051006e00fc39c86ab21961acc0078011009a27544e5894713a6268c48c8679060a0252026c031009a003c0088057006e00fc00580490d3e003435590cb0d6606c42528739078e19ec02a89a513b6246c183809586c2197202bc19d0342245202ac011001e0124005869f006e00c401f800d0d56432c359841d005e1294026876d03621ce402a89b30d7e185202ac3070b9e1efc3e082d91086249c1b08f98802300dc018803f00161db40078ac10099003e01b8439086e00c400581b100921a7c01f800d0d56432c367876d0862129429f873900ae003c04a89e913ce275c29a8934801f00dc018803f080e002c0d8876d009a10dc0068431094a14fc21c80490d3e1aac86586cf00ae003c00885a90c7616b40f885b103020154029873913aa251c4d189c705b625b434c8305018635347d34095806e00c401f8407001606c43b6804d086e10ac28a800d0862129429f843900921a7c35590cb0d9e015c00780110b5218ec30885b10302015435980530e72025438e89b3140e254c4ba84f305063d1204ac8c110e612042b04011926e27e44fd89cd0dce277a007c037001a002c2528031007e1db40d8843708561454218853f0872012434f86ab21961b3c02b81810022003c02680db01b20154357805300a2167404e80f9012a18341be8221040a0be419e815e812b00f401b800d083a0154008800f0016129402680db006200fc3b68437036210c429f843900921a7c35590cb0d9e015c06c8181013a024c2ce86af012a190204ec59d006e00c401f800b0eda) (ReplayFast.packedGroup 6 0x10fc002803d001e094c8df8bf10b1a0434707400f807a0014187811b0892119442487cb102a382400792851bf9003e2e6843f031a011426f80c519a238041888d9727aa45449b5833b002e002c7018627043604bc1e6832e800b00149a782fe800b53fc002803d050638d2002d4ff007a0a0c0028c2d1b350016006830f0aea00f41418005004a0bfc22484652592003c427884704c616748368fa10bb23a4c66e822502c6396411691af1c36051c81583cb01820a32141cfb9000b53fc6168004820710fc31b8282800b00f417f8e0b061e0c3408d8e091132211c7d588490f9600341878575007a382c21f82ff0c2211246678ccb000a104c2cf948925ee165423c8b03256a380c6fe84d32ade018623e812322ba0ca42e540059132212481e88470aea10fc01e848d0632003c2d1840908f24ad46fe84d32ade37f4030903d0f964d8c204800508f2120c1688b030206048c70143198916213c3c480ef0aea1124208948925ee163423c8b0309861a9c2df820709d24d7a187c449225e00f418781691f72394a188ca1d1c010c3e01e81691c0d0c3601e8d9686071334aa242ff807a0c0c17f8309a9fe397a181c2ff001a0c0c01e8449225e38d479c8e0a860f025c20e8aaa860700f496192c5060d0bfe01e82ff1f72383217fc00d05fe4b1401e830325860c1e00d8025241a365a181c575060610d4a424303887e112497b847916064ad412385d301f2034210ac24722a24dac10a922a85ff00349628303060e0bfc01e8f3928d2381a183c0ef01264564182c01b25850c0e01e80dd1b2d0bfe01e80dd1c010bf698b8836800322644238fab109e223422485a10b8a4b0c90786170a5a0002177c57925410bb62bc851e85d7090484042e98c363a4a16ec0a105b90b9e0a98a7485b7564c0e642c78142045215fd3d503990ab626d85148557415485786dd20f204f43854239851a03bc0a391a0840b1e740dec45d004a3e847d580871d26098c0b1862f083644aa085c1472b2643d2072c4cd21ca2f82014c0251f423eac04380291d25030e1199274807b00f4a7c80e4807b0ab406194ff040a00f412886211dba023c0068fd71d5610a421680251e1a08e47c0403d840a53fc03680c3055a0064224803d058e003475583591d12344474a8465079a212440a82da807b08140618019055645c401e802ba2a24dac084833b002600ac13d403d840a030c155803b80320d648b88fdf04be43249b582770212042c00981bd007600e4313803d21560c5c90142aba9fe0ab415f4205a9fe030c15682ab1dba00341738443040a30b46d44205804a30b49618f0d1bde06c410242e7985a37b2155c2ad05550b1e0a191711d550ab615682c685b745c408b8443003245449b5800b077e0424085821b002606f4197802b0c4e09ea156c2ad011a030c167c1431f990ab615682c7012242440a180c2855b0ab416d94ff0186050c8b882ce85b7030c0a1802508920a841318a0d010d0a8e00a82a2859f3a3450e8dac840b30b46f540e5a9fe30b410282db01ca367c3108e7081cb0b6c06180e5040a0b3c0068441004a3f5c0478dbf1e1a4b0c6de811b1b810b6e06180e5040a0b3c0068ed31cce009459c8ed102364b0c76a42cfa24e05446da92231b7d0816a7f82048443175453a4205818611041028d6301860b3c11082db185a36b216dc119014230e482181150f5a3e846f98839108e4fec9cd955b1bee122c0648df884430814167806d01863d7c16d8c2d0c4209647af841d1b5e16847708dab00323f5411085671b62157c63d42db84b218840618441023647042c68c2d297e36aa102c2cf01ca08147af8e8c840b0b3c03680e50186110412f84491ebe340c7708e8b0236083c747947525ee163423c91f727720812167c0c30882461400640e5889244bc173844901ca11944238fa1059d0396061827d04be0b6c7dc80e51ce50b6e12f80c32816006416d800d0882046c2e68fb91cde52fc2c6860d0e060ad2173c2e705b6003477080c328160064220844905d23ac4a4492f70b1a11e48ff8245056a1a340f742e98186502c16d827d08823f7c12f809b26d603842e9915101f20efca5480d10c4e194c07942e785b63d7c00642dd8246045216dd18901850b662e9941f01c10b5e0ed82d6859f39c479c8fa5221a3bd2166c14f166d0b262e9824d1bb908e611c8fce81870b240618449225e0b34755844322e252240ad858d26d60e0451842cd889244bc7dc82be8593030c163ca850019030ea7f801902d20b1c128944f1dde0b240618dec8593513c05080911fae10b42149091022e006412882191d5604547c08239081616349f791b4858f30b40b482c7057e3aaa163c169088645c412f8fdf022e053c0468da91ba236ec50b80a11bde04542e68deb03b652a208ac02502290b1612680e08587050c87142c1a69e3ab215fc025258635ac7c342afa5864d3c6f742ad801a2a14155cc2d1ba236a450b8d6b1bdd03fe07f81db0e1d0a9e2498542854702349ef42a1a4d2433214fc5d925f100d62728034852f16342e982918496572a141c5cd239d09b60479124849304bca7a4229888217640c3422784922dea0f2c1e500420f4450742218ae61bf422082590c7a533c3058bd3255a1452107c7031e690816152920a84071a6c34e841283fb117499d909283f3)) (q (ReplayFast.packedGroup 6 0x12c0a7922282eb4a242c28de280f3095c31c85cd00021204141842908ba523c03c8e490da206ec727404b84ae18e42e680010222110c00c917106b2294c08b86d1009504466cc92891c4503e631c80250b9a000431091cd09020a0c414882f086611747d08fab1f8239247d28e9327364c5426580ed235e14a413181630b3a388c70a92ff0c5a21bc08b8ffd0221030e01d800101f2373c2ef91d901860abc00c9171059a050c319817281f3000401d8053004a11542ef91d9055e110c00a80f902e61c547668cf103623bec2c28f3c81f30b341ac8efb15f23b32041c0011d0d014e2ef91d900a500ee041803b02ea173400080f922a2098c7d292190f5608bc3cf817300ca4be4a1e40f9810600ec0ba915104c64f947d2404b80020a0c0c9845d297100ee025825f1fbe45c400c844304fa00ec04d82cd0286038201dc25f08864b5c8b885cd2192442413c803b07c9012e12f8fdf22e20064221827d0b9a012c04d82cd0286432431380f90189012e041827d00950a16165836c83330ffc0f68a9a8107177c0298001009f476474f404b850a020c02590c90c6e110c2e682630c4e0a2c0cc846e809718dc00a84430b9a09841668f6506b22cdc306839307021bcc883857b0c4e0314275847303d2013c02584c481070a1431b8015088617340ed808310ce0a2e0008fa50f621eb48368839262a097c00a8443157a01f4306808d208a1c3c0f68681051616dc2da8c668107110c2e6845d018a13840ed81b10c6e01240008261059a2cdc30681170e0a0e04041866d220e3feca484285857e18dc00a8443000217e48048abd00fa045c04682fb0af60c341318fa50f561ec43d6903d20da1e2441c9315058205cc82281ed060a0a2c10385b7050a224c85542c184c6110c00a807d011a15ec55e858d05820bfc10385b7061e183c142430f870a42aa142c3ef050a31bc6308c70861b17e42e682248613013caab43059ee63c6c7bc855101090bfe14585c107961d243a68c63194d0bee22180150bf201f40468abd022e18dc02485cd000211740d881db018a138404193d2858345b47b940839a5235dc69b8d8926b615741e9826301050afe31b8625057e3ff41269106857f0afc221872d0362189412684430b9a2af430683e5220d0afe2e685f90c4a0892157c17500a50a7e1ca95708507509caa541758002391c8e691ab1051014e0008ea302ea05a400082831b4e007c029428380023a7c00a8443050639e41668d1b02e61c547354283a39a20bc7e087bb10523e7c240858511163a840d88e6a83db05cc0f2952f1df5064e2409305239905d60008ea3000205a4310944f1d3e369c9438e7882d3000470240539d3e014c74340c3a50e3bea029c4812371011611a8233141d003e2e89028800330b40004005845e064a000c001001e014c0018005089244bc0228dd280a73ee4007c001000a1124007805301f636b2029c2bf1b59003e00780c3000200140ba81690892226c97b811708f23694099800d039a137c029856b05a105a621f9425237d030e00780051b4600040ba8005089249d41178da4801f30b40078025000a05a41578001255200142248dd1018637b48a88263243208bc0f68dd8801f003c1418169258a0b02141c169000a36a2007cc2d0506003c14f42bf8186368a14fc001000a5132007c29f00021124061800e853f0a0c0b48eab03db0afc00040bf847602fa086c43b00510016a7f8004804f1b5c8874005800207b400181ed000a18443208017000211242d082fb24ea08b47ea8c89009e009a06ec1ed000a000414f80dd02190bee308800108923c445268fd485a3117c06841ed83da0b44000812d001a073426f843f08921194ad4884883db00140f6821905a2005c000812d001a024c18291b483db0b44002800101ba04ec0e681391d1218449ea81ec85a3001414fc001251e4b2a002c0050432009a141c89b0001043609d8eaa804f005c0864005800a009c7dc800125520114782800d050604e43c142839aa60004954811700da005c0e684df02f205dc10d810da3ce0002022c0012552112493a822f259208b43c18263007b4cd40e64027800a000422480271d1a3ad493a889b045e073414f8782804f0004224889b25ee009c0068479087e07342ba92b4804f04b40004005800a00047dc95670002112493a92c904c608b4851400580020014a618eaa801f476474440058002446444d91d91d1208bc15f8e948003001406e8000800b003c01e8309004e0c3c007803d000a00040128f0d1cb6159c26c8cf5031a0114224843f0d76398c2af955b1c5a0becac8884f0916058c28a88410a861b4438487172b3e390a013c00f007a38dc1878005000200947868e5b0ace1364224889925b2504cac8884904c610a421a91450a2a032c1158815044a045c3688e43064e08b41e6836a800300f40138e09001e3834000810d007a003c706948b185a4fac6cb410d807a003c7068e0b2916495418740c1887e51fa013d4ff007a003c18780050892382c70692cb2586211c0138fab241e4b2c4278841087e332c667852125ee522423c848308fa163c9dc91ff1c1e1b4438488870abe380c42a83d110d61c643a7400f818200940078005007a1124086912f1e1a3962086c0c1061e136422e85672825030601e800f29fe382a007cfb9061e) (q (ReplayFast.packedGroup 6 0x523ca67800f01a20bd4178803903560df2007c25d0c0e165c06e941f02a6003c74240dd80720374157829322a10abe06e825d167606ac1a38306836706cc9b540dd9d3a097459d81ab060e181c2c680390bbe1cd41578d4101ba0b32157c25d167606ac18386070b321ab481641ab84ba181c01c8587167616642c683ed27ae1074ae6873503560c840ee8d410742051418e41ab978e0fb4a4c8735205a0c5c1d081170356070c63e82af17321e1c724437d84f645421b9c56d2a410dbe1de92d4804f08c401340e1848e038216cc43f05b10cde004833682071fec081436d887e33ea075c08f01d504562ee8114841f10fc107403f86e200fa149c29315690d762cb858a86ab0dd4592435380be29a21a4c03919b90ad601c91f68427006415a41cb83962b2a0c5c05f0731034e069818a800f005c17982e104264f640039182868f4dac00b81b38366079a19bc475066d00c65578a7b15622a6c35a873f00610bde17b8aae867319aca0c82b8866f035c24a414182820cdc19c8d191e290d1602995d51cf10d06305837526d505060a095c71e350cf62c6831c8673155c2a78f12866f157c2ad85531e390cbe70a8e471ad23812194c893064207a2192c1cd08ed0c8e51c81cd1c390c7615f8a3915864ddc70e42bf857e0b3218cc00903cd0c461ab8a80861f4dc45404305860a2a7a186d10502e50c1656d874315bd0b06160849a85ff019c72742fb94ba204c52d42f7955a1cec55842eba93e50fc29e8630836306c40b942cd9c9e4ddc7b941ab835606b415c41b1ab7606c472342c78e4e15c43be42c5994a32843a18c5e858304e409e8e56857f1e1c72e94951cad0abe15785530a9a1e1c72b42af855e1e1c72842af8ab24ddc72e41419ae60502148c01d08b24ce43d480868517037c00e86bc8507037c78e427f87924b52125c16b026600ea095c12b1f1d0926523942a841b0b841fc4085890202149bb41c9802a0d620e3d16d10c6063a0ddc22f218106be9108e9e8337120445841998276153c26594ca830b03bc98141158496071a081c443049a030c0a1807e8187110c162403985d600e2042d4930a05014678992411ed900ee2ab94de807300042e6805122e2110c12f8019022e00eca04935d02a2061c5f8817300723b3477284611dd6155c0428e6a8073014401c91710076054400c825f26ba2fc41ff800103da173422181872812040c061403980323f7c57b8b3d0072066a081c1730d4a0bdc17282f10ca2196c3508d371af6061416a87c902ce2e3c5bf834d1725030e028803b0032097c9ae94090886173486380e12952189c33186530cc206ba028c0c300a200040cc8e231c9238bc01d81151c2a137c7028025248205ac3d587af207a1f7c081858d081a11e406092930375040e2e68103052206ee727824902e5045600080510332388c72480a10232045470241b1825638520ccc05100023924028800119c6339c2e6803b087e15d470281991c2a137c0a380c523c206c20ccc02509a602840b891af0f561f2c81c810480e307b41ff8b7f00e228ea07fc261283d018621f824d05b1014e0b581c880a3030c0298051007610fc00085cd0c2215d40cc8ea100c24ad46bf8479269205ca030c0011a16341c2ef8e6b2b1203fc2698065115a16342ca858f0f3a0a447cf956f00c205ca0ccc03b00a615d4028843f000217340cc84df256a35fc062847902e608bc1c381b18b9a091c8a886270c11066601284550076014c2ba8051000206641178173160611e40e688ac833345441319087010d05d60e682c680f308b41178078822310fc30284d50a29014e028800100a605640888e7880a7014c03180990076014400085cd02ea05cc1178133079a019c23187a520da1e1c2c6810307fe066475394e50aae16e454e84b7154105d6148858d27aa03fc08dc02510b103fe00095890f0d014e000803b00a2014c52f8f151cf203643ce405380760144000843f01fe05cc11780670f3a3e8402981b11d4204468be921880a7000401d811b00a63a8207fd3d502363a8491e8ee481f310fc38480c109aa1812061c11b0075014600080510076030c743802501f23cf401783551a923a1c21f85cd0aea03fc032811723c20a449ca817281ff1e743d08fa1105a46bc2048ecd08f24ad207cc00101863a1c01d843f0b9a1174a4d810f09b215ac0b98ecd2096049c6b840c3800200ec2e6843f1df6061c79e812d20ca1e1c3d1858d0fbe040c148802103da155c0d3816b1d0d01e6a0f817280a300040288dcf00f24a5477d4079800201446e7841d007615d403c822d17e2030c9ca806502e635fc0e640c38f4a1e843c48797105a3ecc9d584090816036c23c85b5041901e600f806704fe4cf48ed879d08f2036c0578fab09821e1c24585b50831014601d843f000217340618051030e369c012807880a3000401d80c3083a018c2ba80971552091c9b58a6717e201441178de9156205cc39e8709155d030e01d80012162477c3ca822d045e3fdc3848172809714a49cd403b8002012c01d934f1e7501e66f188591b89014e0128001248230e4772404ba3b2030c02980f90002012c0b980790c7217340008253289e47342408283027a20bc22e948f1f823924368945880f30004088844304b2470452986d10d1203fc9dd81750326132c78a404b80f2) (ReplayFast.packedGroup 6 0x4ca0c7c45b24dd04ce72483131dca044478a813300ca1e747cf8db7064e0e5a088cf1502ca3a82060ca6f010b00ec0268739007205042bd80850c4203040888f6d1bc6063c098848101be2d7c0a4831307a21b6442f418f8c42378ca5c8ee5023e063c92c91d28223096431084430e7204440fa831307a2317c8178aff037e328c36c82831bd506fe6079021037e1b1480c91f283eb18840a48b5f026237ac754828325b507c67798df51eb63aca088c2590c42110c0dd89e103e204c408841f19dda37ac7ad8ea88223113408887bd299106ee7c187bd1be9044627f884904d50306026803b00723c9c78a92bb1e3902160268739028200ec06080551eda392495587a31f820214189848103e9021612b806d826a4aac7e1808480ab00e401d80c100da0154a928e5080ab00ec060803900aa01b2060c04d007600360068f1480db396c7c192ab0f3e2124aa3403b809a1ce400082d900da00ec06080f907fe04440dbc24d029610fc55e809b00fd044639c81e502e6093421f873900720f84a7685571e823ba4878928481f31c241a780ff0d3e1ce417282f10d4210046a040c18002013416c806d0076030407c8a6f0e7207941ff871b087e00e463686c70e5e408c30286530cc24dea07cc0c10e3610fc39c803907c229bc1ff81e518d903062ab873900723d046c18d851c9a0f4c0dd8ee909be03e40f8822d00ce03043d1817307fe1f7c09981a9022206dc39c8aa5168e0af42858d4118b613a40588c36822331943639023022107c621f803907c207c40b983ff045e2fe207cc0391e8206ec77483d31b0a360c2ab8739049208b403387a30fbe03040b983ff0266538429980f9153e2d0c62e82bd0942351207cc73903b9030606092ad01f109261e9873903e205cc1ff822f17e507c621f870901820534a0f860706361a3c90541bbab0640349d3403b80da0b642ab8001009a1ce401c8a6f02e60f440dd862100761c6c21f8259049605cc01c812f068a060c12481f08077379c097803a837700e400082d900da0134537817303761c6c1e885570e720abc120843f00720f84162816b1c0a56b45b9850f0061092621f83e1161e143ca3041f1868a060c0f89527172907c61a28183174906ee72681bb1d4901b616c8557009a1ce42bd806d03ba0b64000806d02e60f4402687390af6155c01c81f1088609641f082c11ee21c6c6328e9f02d609245d242c18e7200e40b983d10aae0bcc09b86210072379c01dc03b1d4907c616c800100da05cc1e8804d0e7215ec2ab803905e6155c01c8f711c9a132c09b86d910c900ee0b59473248e00ea036c00105b2013439c857b007201b438d855705823292036c55700723dc4265806d099604c40f881c685e71c6c15742dfa17a0d1216cc04d00020b64537843f1a6e34d401c845f19510b6639c857b028200e478c871b055e329439a91c5204650ec6268ca306963da40b942d5809a003207fc0ff02aa09849568362859b0e6c0aa8261157a026a162cbb3049231b215fc11d1609092e0a58bdc83bb0ffc0f28c5e80ab04b402a41bb849604cc3c241b7a38a1b1ca1d822a80db2f3c726404d8e7201b40268d79001d013603681dd03760afc0db871b10ce1ce401c8b3b02e60f3c162943b009a31b2162cc292a4e30920ddc06d057e06dc0dd8739058a09a45378173079e0ae4671800e857308bc15c42c18e6a50ec7b441bb836e01b439c82c102e6003c6ba81bb19c50b16684800e85832bbc00741b78e7206da15fc06d0e7200e46c1800e80db1ce42ef806d001d0ae683b8066855f3294a938c5e85530cc403341e9a38a50ec33f41dd8e7209f40dbc315001d010e2408f70801f003c22191711676050c070400f801e00e40db8043002e4dac1239151077e2c9c13d81e723da0b84348837b05a906fe626834d1879029616280a50e9a1d1465840a5858a31b43a08c68808706dc01c800f2046025c9b5824722a21b141df8b2704f60bcc17a82e105523fe418281dd24ce0b6402180a5037d07769b586c5048e077480c891303d107769b593d507020772154c37515e50a4e0a295e283870cbc72441b7801e06dc384843f0072174c95f845f018906de129800f036e070c24d936b22a21b14803901903d2348c14a8a6d06222a7a0e1c1b7001e4dac2e9915127aa2cc41c081c322860a540eec3231455070e9ea833c836f094c01c800f20464dac8a886c5036e0fb41499007203207a20dbd36b0d8a45440db90070e1e40643409143052a0c120dbd1510ba6094c59881b7060a0a540f3804303d106de2e98b310e0a409c194804303cd06ae5b7874116e5003e007843f0063174c123860a801f003c01881ab15e600e4a409150835700e4018952704a6181c2cc85870cd606ac01c82530c0e161c0db80011e223dfa0dbc03904a6181c2c381b70432541417d41b7883a0bda0d5c2a9012610745e34031855e091c01840f38bea2c9a018c00f00620c1c01c86070b324dac8a883bf01e500c630380390bbe4f5c20e81ab05720adc0ee943b006106ae30393d7083a06ac01c8587178e0a548a841ab8c0e16642c694cf112650640db81ab067106de01c86070b3240b416f82e106f906ae18c93d7083a06ac15f81c3036e28b45a742bf98fa31543a58c90855f110c12f946083570b0415f40dd953e0d6c540400f84ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc3c181530e020fc43bd839d238a29c409080a12b3501c60b8845900ce1e747d093af297602243c185c302b901867258ea308b236040308de5012e0074038816305521804116878307e20a02038cde5028e15dc0e981cf07e2036c0b9822f2a61018626f8e4b1d461164030816300e21e0cabe84ac80e300943004061828e15dc030878307e240aa030c22f027255dc19381470aee03bc81583cb06ce282499e400b80a20154053800b013601846d38e79036e037ca7c8183068a39ac505811901ba055450a4061814e002c028805500c23c6c6f494730f561e7c3e590891c9e4a14a7c8eea80c3029c005809b00a2018422091a280c30154053800b0136079402880a700c208b4118817325060cd4a798701029a422c051839d07720622030c055014e002c038816b0136018206ec17310fe0f3451d406183460aa497e85470b2601845228a6d15a217c40b9872b03c60372038c5551b89002e053805100aa044478d8ea702d6002c07c940b02e60ffc0f694f900e1002e00b805500a2029c0888ea71e3605ac04c8e4f046603f497e8eeb111a01e40058f7f26a22912038c1831dd601c415f4111838607c40c183451cd607d473c940b02e6047407c801502222c320fac099148907c6a7c81b70387070c07c80170fea04460a58183068a427408841e583060d1452241c38ae602640258ac8814f029c028946b0386462470241c3a312068e2aa8d98814f014402a91270346393c75390890f4a151c11985930be2029c36884790aea146490d90ec8347014489381a3036f51ac70241a380a215dc893805501de012c57f80b126fa1c041f8821118f902c60b9823101620094a9985931c9a102c2ec88311052151c7d094270be246bc21486d129063852058c231181e164c64f80a703c602c461e404b8b26102c4148fa11f56012c749405180a2068c0d7c0011edd068e02a952300a20154751845903463c5c0b581b7037606bc04441b79e2e15442658bcf1c95068e02a80511d46068c0db8de50376070c75141bba21a09a47bd41b7811a3f34046955502e6050c38a8ee6834701448ec8e4a80a300040284159889644ba05ec71115b90146028815900a206ec02a81b7013607946d380191cf2154426582451f9a045c0d188610902037c0e390fd21c202f20f2c051036e026c02a81bb0aaa0064122807d085e431c13184591b8a04cc0b58173011242f43d587cb297906de02881b726ca369a0eecce910c64732060c0c12265070e00e8459038506de02a81bb00a215541228593036e05cc0a790bd054236e40e4c2631ad1070e043829121a61eaa0dfd55502e608c42c995331ee255541228a791f9a176403e8c13028610a47c88504836f0d0c11886dd182606fc60b4085827a066a028c1bb036e3a7c012808522fe01420dfd0d50cbd06de02a81bb037e06dc0e181731cf2154485e82df260239aa0e1ce7909961b7409b8192836f132c01281a9038605cc0db8f19219242f41318d6908c1070e26581a902663c6486482631f4a1eac8578ce8837f06ec042c08d2aaa02140b941bb80020154a3580fe836f49040d7c7ab215e03b20d4c0c11f2905060a0835281ff164c72384cb1c0a1164240916d1052290c1a98d6702e639342e192f901fe29c20d3c593035d068e0768e7882b337842aa8e9e82832314298900a826b0b8413d40118aee054c1f8801123e24df2030cd9904660182008c5770e020042099c16b22390446a04834503062e1a07fc263038503e6116823116f605ca061c48114864732042c231048a29b202ac00100a901e62e2826908b6221442d85b50c31015679e8f7500aa164c75080850aaa378c8938f15281601e41898f7704620f349328269110501e67508f751e7a3c542aa8de3002a502c18982310bb2110412290cd221201e403e40859eea164c79e8e4904663f2203cd409095201e47724061812e021202acf3d1eea3db402a85c50b2601841898231231501867ba8f3d0b263a844428e4908b617140308f15217a3b940b281e10f56402a060c7b3031501567ba8f6d1e7a3ddc2c9805500da0c4a02acf750b260152042c24314d901e60b28b8680db3f74a9c406184b64f742aa8de280ab176471d92f9064e287c772403b8e72013401d808500aa018478a8f3d07a601e478a81410af63db40ee8c5f04c204c45af8149071a52e4303858d038d018602a8085009a01b40db805500c201b616a855f00aa021401d804d0e7200e42bd81dd217a03042af84430e72077413089e1089a01b41e98c5f0ba60d02036ced11e8a049403640c18abe1ce47c181dd0376072475984d71de501e607c81b7018501b62668a2e80ab021401d804d0e72015478a8e491e7a0f4c03685d314de01e41ff824717e501b601d80551c92013478a80851e7a0f4c39c81410af63db462f813516be505c0364055810a013439c80c100aa0ffc0f28099153d0156537805481830134042803b0072389c7938eff02b255fa042c03b009a09f418a8085087e03040998d7b1e2a03fc18983d104963c54189812f0c42378c06f80391eee3b940d381110345069e3ed8fa1031e3a82099c0c1010a10fc01d803905aa092c2af862114de0c4c1e8812f0266157c13588510fc206a40d380df1b7a05946d541338c4207c2060c0850182137c01c82d0818300ec000804d0182) (ReplayFast.packedGroup 6 0x4b545b98745168606d41ba94e8807f051c39c83cf04622d0c59481b506de53a401f81aa806f1ce47238f6d0466486c07c92191dc63dc413185d9006e05cc388830d079e1b5c081410f801e0484007810f022e0572087c00f0daa043c27680ef0e72284456e813d0e220e4c095830e821f13b400781210daa043ca5c83250235043e0878145001e057627681210daa04f409d80ff81fe392209ec4ed0e722dc4095848116ad04ae5a5868b29a1048672581991ee9043e276800f0e7205cc38886d9079e4414081c21f16e102ee1189532816f17d4a0d40858a0202ec1a884cd014209948af8501016e02ec604830100bb20343e186c2801f0004007404387d60f8c17c400f801e010c046805d0042040c046955502e63cfc8938f3b0dba043c76684cd0b260212087c571011a03bc953405d80860234081804300ba023400a93df224e3dcc7be81730e223c1c09e810f1dd6133408dc5930335043e8938f73027a050c5b8405d8086023400a93df0086449c0468015001e01740df8f6e80bb15c404680ef254e05cc38a80f71dcd010e02e804301bb00e47a08e8701ba1622021c04300ba043670280391e723932021c05d001e010c086949b2b590436021800f05b60c32021c05d001e010ca4d8173045e043401c8f7f1d4e09a408d410da93610fc37e93b908f205cc1178d1d0b1a52c2021c05d0072010c7538f7f01fb0434032404381fa017437f8042821b42343ce40fd81fa017207cc24f1d3d02261b085ec80231c9c2b88455002201ac0b1879d021a225a02ec10f00ba02240108f3f1c5e3d0479d8e8701f20114a994089821e02247258e051c9a0476134883a8113043c04480e51e723a8a072c2332a6502267bd82330111018603087a48113440c7bd405d821e003c02e80211efa3dfc7278ea70b8a41ec0d48173099a564c775405d821e003c02e8f3f1c5e3d0474380892b263b342668f57031502267a08f3f08ce05ca02ec121022e043c007856f0112564c1f8805d1c963814726812b1c29017607291570f3a3e8408e87a5111a151c3ce805d20c61b443bd8717118a199473540e580ba3dec7528ee9046601ac22a84cd01ca52bc3ce412b899a06a2044c10f09da0222090c10f02c205cc0ae85c302be04ac11791630f4a04842a390791ef50586087800f0ade564c1f8902b02c6058479f8f411d0e3b342e2845302fa3a4a0b0c00f0ade0fc481581632b26043c0b08e4b1c0a393470a8455201617140bec1e10f550586007856f07e240ac0b1959322ae1e747d08f9f04ca3ba48058e6a82bb05740afc10f1e8205cc71784671e7d05760b9810f001e15bc095822f027e458c3d2812110323dec07286dd02f6436481583272a6904ae7258e051c9a415ca8c41218f3a3e843d285472a3204767ca8ea281cb458c3ce8fa11d4a0394774410f821e003c2b785d902421c9c08e812b1ede391c79d8e9f08aa00a43ce9088825720740c381ad0a2632d2090c10f001e00847be8f731c9e3a9c1198455040a0bfa08ec5d908ba1c9c8b78b35025618c413c8121103a03240b1811d1afa0aec6848ce3046607340084121a2de1c9c2b78f6f1c8e3cec6ba8e9f036204841198cef02c600420acc37321d503968ce80e4823b05f42b781fd08ba0bac1f486af058d043e2ec84ed001e1174222810f004201043938b350c6209e40ae8120821f003c22e84ed088a067c26485d9021e04740ac815d87e204ac1d88cb482b33df47278ea71dd608cc5f09219064e1ee2095c5d90ade07f422e8727166a0fc4315863120560b1c2d6817d0d5e19a49bf411d88ba13b4222819f09c206042ec810f02be0444131827704f204740908e4f0c52046a090c56f03fa1c9c16b83f52b1e0be208ec17309da19646be84890e26353a08dce4f24323a9a088c5d92715003e005800f011a040a06ec58d0429028e7528ee9275e3dda007c0010016028c6c3800e814703bc01c80a301ba10fc2bc84ad07e2054c26e92bd1db103762bc80a3087e1bf4a4180e0814715e407e83f10dfe1dec01c80dd014603f401c91c50222045c021c039008608b40b0411184ba0e7207ec039011103767268e051c8e029e8e6918f27f502261868173011238bc7268f391c09022604480a3a3b23cea044c22f008701943ce8fa1206a02247ca80428113120474f40118a0e01aa005c0110016015e0008f3e80ab42f4507401180aa002c00880011d0e3bec0b580dc8023015400580210022000404480571d0e373c051940b1e75028e00e954b1f4246bca9b4089a312015c7438a0f1b9e007479d845919d221747d0812b010e3b3413181430541015e0468057029e061202bd1271e76077450740118002002c02a80111df638bc08d8e868023002c044802100aa029c7178dcf012e3a1c00e805700223cea02bc57908b20fc402b8ecd028a028c0e940a7801602240108e2f1d0e029c07cc1530aee0fc4815816301bb3d3c7e540a79e76164c9bb40a382c604ec91d408980aa05640058e2f00f301148814047808e019a030c88d00f1002e000800a80a302b45ef400b80a201540058ea300c23c5c04480a31dce502c0dd8173023a4cc2051d4f901133a8c78b816b08b2392c07e8ee70112028c0b940899d463c5ca868d130111028e117846280c3002c02880551efa46242bb8ea31c9601847738071045a)) (q (ReplayFast.packedGroup 6 0xac0ad401184c616741a440078002001c0088e2f002a02347a98011000e38bc1518a0f224e3cec07b8f3e800f00440238001000e00fc0248039009e00a479d4049800e00fc32080070052012479d40478002004400380291e76005c023803900f23cfa014c13b01ba48c479f4011800200440148017000e00fc02380510093005c0248a710d5a18940264051a24e00e47258e0502e608c422a8025224e00e4725859300be33942059129106220a42e385c90a8e3e847d585f127364c5436d848b0b460324724848d107a1e0404f80a10a123852027c43f0dfa15dc024825d29364f442568bdb238a137426d94a50ef21a7c9e9404d84ee054c2bb870107e21de434f81c1205500a60008028808f0124023803e8053004400b8007009200fc01480478c8210fc2e9824722a20ad491685f504f616642cb82f505c2446c25692028053012401c8047005251ac75140478bb200e42bb8017045a08bc119822502e6360413c827702a61ab41f880e703820742014c0670f3a3e848ce80670f3a176401c8577019601a402387270051011e033879d1f563e843d2906d22063dd474993151f9201c40b185b504723b9a008c0010021010e119806100cd0046008808d002a3d4c0088015011a4f7c003803f01de15e453c8fcd02864db4020c6530cc2166c1094011800e004439c803f8c8e00e4322401180220434008803f009d004600386410082001c2b7864722de1c9c00b80490022392c7028ce71c8e33946708e1500be11542c9804314e21ab413b81c1054e4dfa021c4cd0a4206340b9830d0dba54e4458887b110211fc23d88031f82171c2e4856306050046003864700224e0484487a520da08cc00b8a7104c60a1c10384f1210500460b9830d045e01943d0882d1f9600447514041808203fc7254041a3b251ac7b7400f8ad605ecabb833b0215001e003800f009a001c01c8017001e1ce48a8936b048e15bc07983c303ce06cc44980a4807f3ce401c95a0800f000401f8015011a4f7c01f80071e7e003c8938f3b0daa011a01fc007001e3cfc717803f00863cec6a48041004e073491840438276120436a80430bc6164c025d19322d9010e09d86d522c655cc3d184252b3900fe00780071e7e05cc36b8e2f008a3e6a003c007002a02349ef8007224e00fc7b7800f0e7205cc36c91270e22010a023c08d0e7202f201fc007011a00fc00a93de8087023456e403f800e023400791270e7205cc3889598804f090c0a984df2aa20cd414992f90502176c0dc826e800f001c75180071c0a009c01f823302a615d4023403f800e381411981a6804f003c0b982310dae009cac54007800e00fc72584550086564c77381cd00ca1e747d08f9f1f2a3e947bd8263213e17640de832722be3dba021ce4b08aa05cc021822f272a093c3ce8f7b033a17640de84448087392c0b9822f2432093c1318f7b08ba044201fc00700be003c39c803f0086338c67384550096564c028822d00ba005c0a9856f01de1c1c0568e3b16620d540f381a503a102b62ec82a521f101460218007007e1154007805f009615bc02886d100bb569423c81530ade2b342178429016101460a980ef00a207440b18e932a861eaa025ce470daa120402595931c2a11dc26685e32b45012e723856f01de012c70a8477099a064a025c17b028a01440e84043807e003c003856f01de00bc02181530096564c0e6805d1455012e119908900a21e740e88fa1073d010e01f800f000e564c02186d52af23b8a021c233004e422201bc06b004f1e942a39506800f03bc0078739021e001c7258f6f1eea15d401381751dcd009e01293251eea36046be84df028e05dc013817302f2422c941816300123a4c3d5879f00ce08b4140940f043606d48c14027828e04e43008163039e074489094e9066e3ff40e54007821e03bc0078037000e009c0218e470aea054c7ac81d70776005c0694043a11207343ce8a2b1f3e054c7b692051dc5001e01b800f021e03bc39c803f028a001c36880431c8e15d47ac95812b4a058c2178479081220a47d08335066608aa021c145046628445368a2b015e02b455b8a810d260ddc1c18d312b82075a003c14501de012c6718ce71c8e15d426f817903ae05dc0218051045a001a028c0f9071640845788051165103e65808c1716e202b41c18c3e809708cc5088a6d15ba28ac0568391150100fe007817304621b5c2c98e9a806f043c077800f005e00dc2ba803f00961b4436b817302a6569423c805d1c2a39240b8802523023a4c2f083de80bb1b4c36b8233211207343d28ae916be2ca4836874b16860a2414681b506e2099c1858b0d167e0174196404b8aea009c0a9804b1c2a3924050817109a6009474991810f56170c3e5810501470c9c71d404b8e7208cc0e68b5f16e22ca41c5829f168609fc3a28b72804f05cc0138e1505ba3922013c173079e42240fb82b9039a1e943ce80a304c6206484f8327004d00fe007810f006e00fc36886d7009605ca058c4091e7220a4a138e4c8097051c26f85752afa146a01fc00f021e00dc01f85750162392402585931946327c38382090b3502c60a385750466011a01fc173001e043c01b8575007e03bc09c8e49009602c457f40478b26011a01fc1470e722d7c01f8b710e961cf45a18b73036a3ff4a74403f828e1ce401f817302f2) (q (ReplayFast.packedGroup 6 0x35bc8cf805680ab08149449043035e01740ba4035801a004401781b908b200d402a81e1016a47640018175035e025c02b857509be051c89d820b0f3e56141488067085e016a02ad19f00ae082c8868290806b06e40fc81b6801b004401a800d00aa0acc881923105b6011202ac01d0aaa493407640358022003404f80350ade4a2422e8054806b47344148fab25124e6c2aa848b030200d423087152b6e05ca01ac481239a20c42a3882f1f82164c05988291f42117427280350a8205f40b186d504de4d2c2f880c30b86098c11690dd02e502ce2a5856d02fa1b54139409f813e15bc22e80b3035a15547e581b3105202441408fd6816715bc22e84d92096554a04fd55301b203540bc4095831a01568e688291f564e6c2458455040620cc3cd801d00be02547d084810a423a4c7d293ab2672015471c816f02da07cc07180a10b8e20040ec878a80df1c543f283ed02e501567498fa524663f6499c400d80aa01bc008800d056609e42f28555036501560088055034a467c13c405580221554006806f062a027c08f81b303ba345c02a409f9f9620bc7e080b30902077468b8a3d02e608f40e381590122053c12a863b0af2027a059d19f0359003603780110166003494381a6816701bc008855501f600ac0fc80b302f103ee0fc818102f20774132406f80de00442aa8063005e03ec07682b3012e061422c81198aea3f2c918903d022e44ea07dc01d249903b607d818080df00442aa806e80830064020407b888201ec6af807d02aa00ac0c1941703da28ea06ac82b27e501be008806f08824d3c0c281f9230a0602037d34f023d004600881bb00de51ac008806f0006048203ac0a102320594174406f8022017c0e782110436115406a812b01da01a409a85d900de0504266812522120c9c79b915e80df084410d8069026a15bc22e814322de0674ac982cf261a1c4403a806f02e612446a7883503d501a62b7844102a201a4110827e81db00449a78121034603b409a84811a2e050485e817305561eaca0840ed802203548c4812a81ab00449a78121004a11540c6809b01aa08a409a813115f2050427290bd02e608c41e681a9215229e40838fcc81ab063404d81a324821eac85787cb01da087c09a814b21bd0046008806301aa11140018007041a06bc0db8481004a097476b8266841b000c003923f23b205e206ac011269e001c10681b7004a419412e88590f3a137c06a81b8841b48fca3580e680234d3c008820d051206bc506941085270f3436e836a835305cc38883ff03522292025c58d00950a36050811927390a26864826322fe3e92106c011002a0106a0585d9048a4324884940900824262008c00703c2072c0128593081620a42ec8fa11f5649047d293150022069206ac45d01a900ae015820c850f04d404781ac8507084c1598006850310b4825427f8882061a0d4c6d70dba06a213cc555030909de003812084e713ec137c6d50bd1031626f80c484d7502c0b94267833a06e2132c23d02e503869b5915101c202b20afca6502be298202ac055027909863d58d60817b20fc05e402b82ca00aa026c04d280d097691e817484b742f40b940ad8ba6091c9b59151245a0efc05640bd88b602f202ec32b00b9009e3f98026819f15cc067403b8a4200ea12cc4e7052507ae0f591cb03dd010e09080430375095e0d1959302810836029800c82bf52041dc820c805705ac0af4001800200aa0f6c00103d909260008f5084730004ad6421f800252f210dc0011979084e0008f7a8423000465f4209800234a2102c0011b0107f60008d7682e700040b941f58002338a0f8c00119c107960008e4c83c7000467241e18002392a0edc0011e3107460008d82839f00046cc41cb8002388a0e3c0011c2907160008e4e838700046c241bf800234320dec0010ac906ee0008de4837300047ba41b780023c5a0dac0011e8106ce0008f3a836300046a441ad8002391a0d5c0011ae906a60008f72834f00047b641a5800239220d1c0011bc5067e0008f76832f00046f3419380023dc20c4c0011efd06160008f3c8303000477d417d80023c6a0bcc0011e2505de0008e6a82eb0004773416180023ba20afc0011dc905760008ee282b300047754141800236e209ec0011d9904d60008de0825700046e241218002373a08fc0011c5d046e0008ce682230004752410f800239e2086c0011d41042e0008e9e8207000468440ff8002369a07cc0011d4503de0008ea681e7164c44440e78002001c77d4029a6d6454401480e186f203cc0f3409f87ee027a06ec5ef2211034e00a93e281a3110426f80d0807f120401f40d18296146a067c4872a3902fe10c80be81971c6c03c40a38146457a064c73900f102f67d0814081631a342f740afa94a1452056c135240502ae9b5915101a20efc8f540a5a4e644b2027c04f067615ac0bd9549028e13640bb91e904e203a417c83f3285d027e94f82ef09de0adc38681d280f319040054071a2a20a7407040698882054482e8e990d1615ac26c845d030e424c0ac81c4809310fc024406182864a8a02ec441030e076c2b385d520524aca024c6fd0c7a0122028d14b0156453a027c17b2aed0136845928304e6033c0c440498ba6535a023c2410cfd00fe05084cd023e071c8b69161032e3fa2015c22f0462392a014d171002e) (ReplayFast.packedGroup 6 0xd0c0148091015900a68a88263001a00b40c9845b005204d400e80870f5a1e5c9f9817880533f7c046802880e3502c00c800d00e224b40564071a816097c00c940922e205447ef844300e2026a052d029055a40a49e980ae80eb19842ed94a880cb1ebc43487b1111a116c38d855702d6450422b40638cce19542cb8420809740ec025405b8e36027a029c5c508ad012e2c995ae806709a4899900b242a05040038052805b029c006804b02c200b422c8032805b00340258161005a00ce019819e805b00b4006804b02c200bc0f2806500b63b7409881da80b700340258161038607440da805b03b6018c1244065805a01d4032800d0096058401781e5212205240ee817280eb00b4006802f03ca0194048808f03b60a2c0cb40658bbe003402581610386074401781e509da06d402d81db0286018c12290cd02e610bc36e8231221248b459680b12155016e006804b02c200bc0f2813304b500b6006802f03ca0064025816100be00b4109819f088645c412f83590996045c0a1817303b60a2c0b58551032e358c0da90e903221f72025c00d0096067c0e4800d01420494025819f11221f3c22c802f03ca133402f9511084d012e00684cd005e0794032807503b500ce006804b03b6016c85e8173026e00b436e81c303a2177c2768019048a0294ab080b3036a0f3411880330ada02e40e181d1245a10bc87c807d0d560c2404d40b9aa2642ac348901521f2037445240b3814a5584006804b03b6016c85e8173026e00b436e81c303a2177c27680b32a2642ac2c682cb0d22405487c9595090202e42f78c5916b206540838b9e8167003402581db04324a1c0cb40a580b600b42ef8245217a00640f584ed1861025685e8a792a2642ac0838691295a40542f78a13154606545244085a1f20892016c02d001a029c109406f8f5a20e400693fb042500b602d800d005a018612f8fdf22e200642e990c726d603841bc8295215500b602d804b001a13b48b8815b04be3f7c00c85d3218e4dac01480e104e20a54084920300260b8c0164029849a2af400a86210051012e025805b805e003405381e480a3001c08f8817039d012e02d806508b6012c0038121003a014466080a480a3016c0258007024215bc02b8051027a050c04a84292199014602d804b00ae017c03285c508b602ca025c06f001a15bc030809100963f7c0ba404b8ade0244006806100de016c18a8065010a05cc7eb8429085a0a3c21780190dba1714104804b00a10216006856f00c20824048814f07da095403fc07f03a6075c217817f242e03a2037c56f090201bc38a817280df04940508091029e0fb40e981d702c6036c211406580b615bc00681b501220184037816080c302440bd814300c2111c03283c319dd016e13e8007001a077c0cb802504c2148482a80850282330402d825702e502163e587b7215e120426680a1024a5534042915e8167133445d8806814b0b2409e408b88b60294045409f803a09a49f6406181220fdc030406582864c3c1614063828a5544a79833504864be46a58259087643e408982d3063101168a885f5002607fc13d4043825a22b2017c02f008601143d5879f14be344c022c0431f2a010c006802f03b641943ce8fa11f3e018c119822f007a05cc9ea936b008a0582031c00d005e076c832879d1f4204b402192192462098c8a8803c80870034021802f03b606d483291d903261e747d5812d03860c54031816302ca05ac0b0819f0ace000c98a939b115a10fc107859d091611e41ae82370a861f148ff4063801a010c01781db0a0e4192021c02f008606040128063005e44d40018069106e05e481e82970815018e11c80650f3a3eac9fd4045864e0a32021d1ad247e000c02b403d801a3e54109402f805e45f4022402f808a0034021801d005e084c1598f31036900be134800308b6010c017806300ae025c08c803c808b010c04f8045001a010c1099071056606d2022c0b323a200e48ab8193008a030e9ca81728167010c04fc45b11661eb441c948c808b15d46bf81cd00c900f622d91d9013e3d1c1319533246208b401e8044813f22cc82f87ab0f3e40f4aec80648087027c02182b30376010c04f91d9026a15d421f80b308f24ad45818241016b174c95f95d70a2902ce8ec809f026a15d420488291f3e4ccc0b9949b1afe068c902814080d30bf489a404384ee01a4127822f008605cc03493d5039a03f2021c00d0085027e003809300d203bc10c800304a645649f7858d0b1101a60348315013e09dc0598575001a070c07782830126094c10c9159227e4fbc88982b10b1a058c1318d8f081502ce0068283016615e42b78193031206640cf40b3801a02cc7228192816700340c980b3016a174c06140b581de024c9e881d7028a02d2061c0ef0126018c0fd95952226085c0eb40b3827608b400685d30166365404983ed25f602d63f2816081671204006860b0c121b442c6840f033620a426584cd1f56067c0b0817b22264e6c1b490d6813f00340cb4069801a09f4033c007032d010e0038043032d017685e817680b706eca8c819680ab220410390b5050a42aa01ad40924e2357a019c1ed035100467e581e0801b00e40068011003a00d422e805503c249348ec8003036e06bc02b856f09b2082c019904b0f2501566be820500aa06dc03481af0902)))) (q (q (ReplayFast.packedGroup 6 0xbc41d93c504c604d414380be8003002c18a8001005a06cc0d381fd02f209542b78091029e0fb403f400b805a002c07581b2801742f4016815d005a04d4014917f031d00262aa80288003000400c800b005a00a400681930b8a11640048179237a05740b581fd03560004290805f003a10bc01081b30022045c03980772212453c9fe91c5020e04241318a4b002640dc00d87ab100a14bc2918a3f1482492425180d701be04d424f821c802300b40058001001205e4014800d0326171422c91bd02ba00840d9841500210086016800d0326008412d401d801600b4014800d0326171422c800902f246f40ae8001003a0204620825102e600840d9401d805a002c014800902f200340c980010b8a11648de815d029205cc01081b31ac600460fc8134801700a40008441001200340058015004e076c2e2822702e600740a5940904da08b4073803d002207b4368857301a1009e000800b002a50340b5800b0052000422c800d02e6009c49681b5079a08c48ea826329f20584a8891bc804f05cc000800b005211642e291bd004224b422094f70279008601483cd00a1002e01480010882002422c800d001600840cb812b0b8a46f4125814080430024006802103f2076a010c1f900521714000826b00021104004824b003b1164290802b08c20a648d9400b800200242908029001a177c04d800b00320002005c0c900f50026000800b0042009c00e80090052003401881b51aa204f2018c00122720082013d12722720482010c009005a057405084d302e200a400681930b8a000400581b308b246cc0c5823f022e1f449698105085e436a005c521005200342ef827d000e002c0188078801709f401485df0a420034004800b019600a413e88c5111e1ecc019400b801a09f4004800100ce0584066826a801300042908029001a177c0a180270042001c321800900161fd4018c029001a00b401840219dba0002004c315005211642ef802d04ee06cc010801d088215d495a9483090a121c368804d00120dfc9259576801350240048f0b17910136014800d036a17140d887ab0f62415444685ed00a608b413180848063064c09a85c500b5009e29080010e7200a400685df1dba01e2008c0292a2e02f443d4001806200b401781ad00ae051c014802702e6000400681e508b200440e782ed00990046018802f005200340f285c508b2177c02f805900ca201c416801080b300c4016802f035a015c0a38029004e05cc02c8001001a0794290806f0da2012a037c029005a00bc0d681470aea00340f285c500de0fdc7e3804b06ca0d7c5a0406f805a00bc0d68575005200340e286d7194e47149c7957680cb1344267802d005e06b402b81470052009c0b98059003a00340f2811b03ea07c40f185250116098c02581470aea0634014802d0da21b5c36d94830a3206f421788710456193c19f857d20510166000802d005e06b42ba8029001a07942e285df0e3607141fb80111f8e012c414836506be359c2918b40800300b401781ad0aea00a400681e50b8a177c08f8061000e00040e7803d018244cc04f87ab0a4641540448a26804f00bc01681ad0236009a02bc02f038e015c0e7801d005200346a881e480af05c4014800d005e07942e2802d035a1164003908f02e6048c8d940318052003401781e50b8a11640e58031237a071a018c02f005200340f28459006201360e2871b00ad00c60178031023e00b40d684df009a033c0e580290bbe01642ed81f9039e166c9f54059805a00bc0d68521001a117c062404d805e072c01681ad0062047c290804d02e604bc0b5811b03ea003421780590476453caca9217238a0cfc032806f161e291c2f581c115d6005c06f81ce80df144c5e28bb506be2ecc14d8b9680cb2cbc5e28b8a80b300b401781ad0ae600bc01681ad039600c408f8521009a05cc0978059085e45aa02cc02f039605ac02c87ab26950166017802d035a10bc018811f0a4201340b981cb02d600a400681e50b8a07d422c805f100a14b4291823b229e56549fe9217067e01642898bc517462e845c2835f05362e5202ccb0916b6291ca4f4031805a00bc0d684df039600a400681e504d200c45e881c50f6241b40808173029a55f45ec40578b8a1684079861680a308c401ec02919ae02f43f8403197a209a40324029805a00bc0068029035e07841098441003200c40db8245281205d4028803d031e015c6b181ba80a300a40374031805e00a40f0802d231206ba014c00d005e00a40f2808700a200a4017802d035a021c00681f50236079422d805900ea029421f85752906071c050936b22a20efc9ab81170ba6091c018832704c6485c14e829b01d207540b18cb880eb15d48a8936b077e091c333835d0b2e01d499180b70402051c14e829b2a3d021e0069151010e16bc1ae4087805200bc0e5802d035a00340f2845b00b24544131811b03ea02640e280a5011a159c0d28065010d029605582470ba61c0c37895d70cda40a4ab0845e811b4dac123843f011a4d5a04cd36b22a20efc8f58247087e1bf42b9836d011b055c0524087805e00a40d2816b001a079422d923680b3091c21f811b03ea1c249ea811500c6071c81480a500e247fc2a585730396069402c81c480e315d417340618132001c04b4029801a00a40308172805301c47ef8019001a) (ReplayFast.packedGroup 5 0xb2013c02f0026110c004803101e2009a018c009005e004c0038ede805f00bc2de800c805f0064003800b005e4f8c00ed27d003900be017800902e61b74025402f8032425c016c01d000e49f40054027804e0072015c59300d900a6003800a804f00a400480070016037c0158479005e502c00c802d02e6008c14c80a1004e47fc36893ab0f2a1edc40a903d24b60b2c0198031064e29e4855824504460a5404d403186d608b40184033859600641e6800d04a200c68fc81ee804f008c05081730532001c00580df0036060c94281670f9a3e7c87e87db24b653ec1e68357001a09440138aec805f001c0059295002900ae003800b01be00ac016802328ce1eec3cc93aa805b006400380348057010c00a4029800e4a1c00540278032031c52880f5063e079a012c79d1f3e56d49b54001800206fa011c00102ed00860008110803b0004087401b8002043200bc0010205005600081688027000407c4011800203da006c0010105001e000800d000e043c041801101f2004c0b98231079a005400b80610036042c09b86dd2a720154a78401b8002003400a801700c2004407c8083008216f408840178002005c0098173002203e40068083000e043c00d8001046209147e68a7900fa045c1938441021654e440d82928037000400680830022006c07c401380020034041801101f2004c00dd46b02d1004e0008015001a001c087940b0026042a00ac0010022164c07c4013800200fc02e401180020044006801302d2001c03082470002043c0b98083045e0f3401c917d02bd004e00a9225049a003401c80e0802300040068007021e0044009810b059a10fc38493d523fe05a40bb88ab0219004e00080130b1a0034003810f27aa00fc0bb40138072003410a4011800200e400681bf0206085400b85fb008a11c49e9400da7d60004006801102d216343c3400d800200440b4812d001900460008415022e24b4085808f04a200340088149090205dc8e6803f105e16340114011800224b4085862101f205cc36e8415011e0864006818d012a056a006c001021e00340b4912701a63b7408581730e2a05da006c0010432043c04980ef22b2006c001803904a6044405493ee8017000407f400982160006004800100520034016811d03250026004802f000200a4006811d03c90026004940b02e600a405d800080130034005800902e6089c0cb400b800200a4118827d001a002403381db079a4cbc04e8fc680130024000c001004a4d640144001801a00bc0f2800d036a0004014800d0b26102c419879b125a065c9f9913903b50006006802d032600b401781ad000200b40d9802d0052)) (q (ReplayFast.packedGroup 4 0x4c9a7801e8017002c006800f003a001c01980390026176485e80231f9620a47cf80a2803b05cc00380330072004c9a7802b0019003e0148007006600e4009945f0029002e003934f0065000e010800b00060072002c06300e1000e0018005002a003c0b99593004604a48eb400f801e004c01c80350005003e0028015000604fc11a86dd006d001600c8021000e002c8cf800d00624d9400940038006009c00a4003800a003c001800c800b003c006800900920012007c00f28d6004a007c00909b20014682949b028e001c005802302e6442c5f34005800a00240138015001e00bc00982b3003f51ac006400f802a001c008861122a2004c2e282b3001a190c04b8233001e41fc0e686d71456054c0b94005807a098c0048011004e0054002801f02e6526c1598012803f09d4010801f03ee004a00fc2750042098c09c8017000e002c00f804f226a1684011883722b602849b587cb084a54aa002c007002a00440068097007e003c0b9802317ce1e948368004807f15ac26c81532936146c00986d1046641fc2e185c5030e0082013c009004e08a4010403d84c610a40038009001606842208013002a0acc838800c806b001c019c00b0042007c0344031803200be01c8020803300c401780130c2200648b8825f01c100c60178013289e) (q (ReplayFast.packedGroup 3 0x3400080170026002c004801d087e0012006c00d001e11e40108019002a102441987a701850036006800b0012004c21f801d0aea2c0c95a8011045a02d2008c00d003a002c004857500262c0c0b9843f256a008c00d84d3001e008400c8015024e004c005800900d61e747cf915d064e0904024804703d2004438d803b053a29ca006c00b0012004c21f801d001e008400c8015003600342ba92b5039a008c03584d3004900360068013003a003c0108019002a002c004822d045e05cc0a9937d0c8a0d8a009c00f0042006400a8013003a0acc072800c803b003c0168020801f00e40058009001e010400a400f8072) (ReplayFast.packedGroup 0 0xe000400780028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35043 : (runProg 6 (evenMask 217) (s35043,get4 s35043 0) p35043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h35 h38 h52 h56 h71 h74 h82 h85 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u52 (R u35 (R u34 Z1821 34) 35) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35043 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z980 91),(R Z4720 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z5473,Z1657,Z1657⟩,⟨Z2796,(R Z6889 u71 71),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u69 69),Z3814,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1203,(R (R Z4834 u8 8) u56 56),Z1203,Z1203⟩,⟨(R u34 (R u10 Z2135 10) 34),(R Z5774 u36 36),(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,⟨(R u121 Z2973 121),(R Z7080 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z642,Z4096,Z642,Z642⟩,⟨(R u27 Z1397 27),(R Z5052 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),(R Z6122 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,Z7431,Z3200,Z3200⟩⟩,⟨⟨(R Z771 u71 71),Z4444,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1536,Z5213,Z1536,Z1536⟩,⟨(R u57 Z2497 57),(R Z6620 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),(R Z4757 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1880 37),(R Z5528 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2839,Z6935,Z2839,Z2839⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3860,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1240,(R Z4856 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2255 108),(R Z5847 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7147 u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4176 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1429 91),Z5090,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6236,Z2382,Z2382⟩,⟨Z3234,Z7477,Z3234,Z3234⟩⟩,⟨⟨Z796,(R Z4516 u36 36),Z796,Z796⟩,⟨Z1552,(R Z5294 u56 56),Z1552,Z1552⟩,⟨(R u52 (R u35 Z2600 35) 52),(R Z6733 u71 71),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3375⟩⟩,⟨⟨⟨Z177,Z3665,Z177,Z177⟩,⟨(R u85 Z1125 85),(R Z4777 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1940 101),Z5656,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6989,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3885,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4877 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2271 108),Z6006,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),Z7301,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z695,Z4256,Z695,Z695⟩,⟨Z1496,Z5141,Z1496,Z1496⟩,⟨Z2430,Z6342,Z2430,Z2430⟩,⟨Z3270,(R Z7665 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z817,(R Z4580 u36 36),Z817,Z817⟩,⟨(R u91 Z1591 91),(R Z5359 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6777,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3433⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3745,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1141,(R Z4799 u8 8),Z1141,Z1141⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5735,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7035,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4028 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1380 91),(R Z4901 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R Z6069 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z7352,Z3180,Z3180⟩⟩,⟨⟨(R Z723 u74 74),Z4352,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1516,Z5177,Z1516,Z1516⟩,⟨(R Z2458 u44 44),(R Z6503 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3301,Z7724,Z3301,Z3301⟩⟩,⟨⟨(R u82 Z926 82),(R Z4657 u56 56),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1634,Z5441,Z1634,Z1634⟩,⟨Z2758,(R Z6857 u104 104),Z2758,Z2758⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z999 52),(R Z4733 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z5481,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2802,(R Z6896 u71 71),Z2802,Z2802⟩⟩,⟨⟨(R Z324 u8 8),Z3820,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4839 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z5779 u36 36) u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2977 121),(R Z7112 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,(R (R Z6138 u71 71) u104 104),Z2367,Z2367⟩,⟨Z3204,Z7438,Z3204,Z3204⟩⟩,⟨⟨(R Z775 u71 71),Z4460,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1540,Z5219,Z1540,Z1540⟩,⟨(R u121 Z2519 121),(R Z6628 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3326,Z7841,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4762 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z1889 101),(R Z5583 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2849,Z6943,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z463 10),Z3864,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1244,(R (R Z4861 u8 8) u36 36),Z1244,Z1244⟩,⟨(R u108 Z2259 108),(R Z5853 u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3075 u44 44),(R Z7158 u71 71),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z680,Z4192,Z680,Z680⟩,⟨Z1457,(R Z5098 u56 56),Z1457,Z1457⟩,⟨Z2389,(R Z6264 u104 104),Z2389,Z2389⟩,⟨Z3246,Z7482,Z3246,Z3246⟩⟩,⟨⟨(R Z803 u8 8),Z4532,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5300,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6742 u71 71),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3382⟩⟩,⟨⟨⟨Z182,Z3690,Z182,Z182⟩,⟨(R u85 Z1129 85),(R Z4782 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 (R u35 Z1959 35) 37),(R Z5676 u56 56),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u57 Z2915 57),(R Z7011 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6028,Z2276,Z2276⟩,⟨(R u121 Z3143 121),Z7306,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z705,Z4284,Z705,Z705⟩,⟨Z1503,(R Z5148 u36 36),Z1503,Z1503⟩,⟨Z2434,(R Z6464 u104 104),Z2434,Z2434⟩,⟨Z3277,Z7677,Z3277,Z3277⟩⟩,⟨⟨Z822,Z4596,Z822,Z822⟩,⟨(R u91 Z1598 91),(R Z5379 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2708 37),Z6791,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3754,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1158,(R Z4804 u8 8),Z1158,Z1158⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5747 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7057 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4044 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),(R Z4917 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6078,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3184,(R Z7375 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z729,Z4380,Z729,Z729⟩,⟨Z1523,Z5181,Z1523,Z1523⟩,⟨Z2464,Z6514,Z2464,Z2464⟩,⟨Z3305,Z7731,Z3305,Z3305⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4672,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1642,(R Z5450 u56 56),Z1642,Z1642⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6862 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1016 82),(R (R Z4747 u8 8) u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u35 Z1785 35),Z5493,(R u35 Z1785 35),(R u35 Z1785 35)⟩,⟨Z2806,Z6917,Z2806,Z2806⟩⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨Z1230,(R Z4844 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2197 108),(R (R Z5784 u36 36) u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R Z7117 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1421 91),Z5073,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,(R Z6148 u71 71),Z2374,Z2374⟩,⟨Z3208,Z7443,Z3208,Z3208⟩⟩,⟨⟨Z780,(R Z4476 u36 36),Z780,Z780⟩,⟨Z1544,(R Z5237 u36 36),Z1544,Z1544⟩,⟨(R u34 Z2547 34),Z6672,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3639,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1110,(R Z4767 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1894 101),Z5600,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2856,Z6976,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z475 10),Z3874,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1248,(R (R Z4867 u8 8) u36 36),Z1248,Z1248⟩,⟨(R u108 Z2263 108),(R Z5870 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3100 u116 116),(R Z7164 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4216 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1472 u21 21),(R Z5105 u36 36),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2398,Z6302,Z2398,Z2398⟩,⟨Z3259,(R Z7635 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z808,Z4548,Z808,Z808⟩,⟨(R u27 Z1570 27),(R Z5308 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2646 u99 99),(R Z6747 u71 71),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3388⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,⟨(R u82 Z1133 82),(R (R Z4789 u8 8) u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 (R u35 Z1969 35) 37),(R Z5702 u56 56),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3996 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u82 Z1344 82),(R (R Z4890 u8 8) u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2290 37),(R Z6032 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩,⟨⟨Z712,Z4308,Z712,Z712⟩,⟨Z1507,(R Z5154 u36 36),Z1507,Z1507⟩,⟨Z2439,Z6482,Z2439,Z2439⟩,⟨Z3291,(R Z7707 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z826,Z4612,Z826,Z826⟩,⟨Z1622,(R Z5408 u56 56),Z1622,Z1622⟩,⟨(R u101 Z2734 101),Z6823,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3449⟩⟩,⟨⟨⟨Z287,Z3760,Z287,Z287⟩,⟨(R u85 Z1175 85),(R Z4811 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),Z5751,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),(R Z7065 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4060,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),(R Z4962 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,Z6090,Z2339,Z2339⟩,⟨Z3192,Z7387,Z3192,Z3192⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨Z1528,(R Z5188 u56 56),Z1528,Z1528⟩,⟨Z2471,Z6523,Z2471,Z2471⟩,⟨Z3309,(R Z7806 u104 104),Z3309,Z3309⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨Z1648,Z5457,Z1648,Z1648⟩,⟨(R (R Z2779 u38 38) u56 56),Z6873,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3603,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1027 82),(R Z4753 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),(R Z5505 u56 56),(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨(R Z2829 u56 56),Z6927,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3839,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1235,(R Z4848 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2251 108),(R Z5811 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7125 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4156,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1425 91),Z5083,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,(R Z6160 u71 71),Z2378,Z2378⟩,⟨Z3213,(R Z7466 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z787,(R Z4500 u56 56),Z787,Z787⟩,⟨Z1548,(R (R Z5273 u36 36) u56 56),Z1548,Z1548⟩,⟨(R u82 Z2585 82),(R Z6723 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3355⟩⟩,⟨⟨⟨Z173,Z3645,Z173,Z173⟩,⟨(R (R Z1120 u18 18) u21 21),(R Z4772 u8 8),(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,⟨(R u101 Z1899 101),(R Z5615 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2889,Z6981,Z2889,Z2889⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3880,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1253,(R Z4873 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2267 108),Z5966,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3116 57),(R Z7172 u71 71),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4240 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1483,(R Z5117 u36 36),Z1483,Z1483⟩,⟨Z2417,Z6328,Z2417,Z2417⟩,⟨Z3264,Z7642,Z3264,Z3264⟩⟩,⟨⟨Z813,(R Z4564 u36 36),Z813,Z813⟩,⟨(R u91 Z1584 91),Z5318,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2662 52),(R Z6771 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3415⟩⟩,⟨⟨⟨Z192,Z3722,Z192,Z192⟩,⟨Z1137,(R (R Z4795 u8 8) u56 56),Z1137,Z1137⟩,⟨(R u37 Z1973 37),Z5723,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,(R (R Z4012 u8 8) u36 36),Z560,Z560⟩,⟨(R u27 Z1372 27),(R Z4896 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),Z6044,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,(R Z7345 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R Z719 u74 74),Z4328,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1512,Z5163,Z1512,Z1512⟩,⟨Z2449,Z6490,Z2449,Z2449⟩,⟨Z3297,Z7718,Z3297,Z3297⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4640,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1629,Z5431,Z1629,Z1629⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6833,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3465⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3805,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1189 85),(R Z4827 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,(R Z5767 u36 36),Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R (R Z7074 u71 71) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R u91 Z1393 91),Z5000,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z6100,Z2348,Z2348⟩,⟨Z3196,Z7423,Z3196,Z3196⟩⟩,⟨⟨Z753,Z4428,Z753,Z753⟩,⟨Z1532,Z5193,Z1532,Z1532⟩,⟨(R u108 Z2480 108),(R Z6610 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3313,(R Z7811 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z5463,Z1653,Z1653⟩,⟨Z2792,Z6882,Z2792,Z2792⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z4724,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,(R Z5477 u56 56),Z1658,Z1658⟩,⟨Z2797,(R Z6890 u71 71),Z2797,Z2797⟩⟩,⟨⟨(R Z321 u8 8),Z3816,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1206,(R Z4835 u8 8),Z1206,Z1206⟩,⟨(R u34 (R u10 Z2137 10) 34),(R (R Z5775 u36 36) u56 56),(R u34 (R u10 Z2137 10) 34),(R u34 (R u10 Z2137 10) 34)⟩,⟨(R u121 Z2974 121),(R Z7081 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z643,Z4100,Z643,Z643⟩,⟨(R u27 Z1398 27),Z5060,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),(R Z6124 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,Z7432,Z3201,Z3201⟩⟩,⟨⟨(R Z772 u71 71),Z4448,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1537,Z5214,Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R Z6622 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4758 u8 8) u36 36),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1881 37),Z5529,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2840,(R Z6938 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,(R Z4857 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2256 108),(R Z5848 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7149 u71 71) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4180,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1430 91),Z5093,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2385,Z6246,Z2385,Z2385⟩,⟨Z3239,Z7478,Z3239,Z3239⟩⟩,⟨⟨(R Z798 u8 8),Z4520,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z5296,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 (R u35 Z2604 35) 52),(R Z6736 u71 71),(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3376⟩⟩,⟨⟨⟨Z178,Z3666,Z178,Z178⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4778 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1941 101),Z5661,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2909 u104 104),Z6990,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z3886,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4880 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2272 108),Z6018,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3137 121),Z7302,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨Z1500,(R Z5144 u56 56),Z1500,Z1500⟩,⟨Z2431,Z6348,Z2431,Z2431⟩,⟨Z3271,(R Z7666 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z818,(R Z4584 u36 36),Z818,Z818⟩,⟨(R u91 Z1592 91),(R Z5376 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,Z6778,Z2700,Z2700⟩,Z3434⟩⟩,⟨⟨⟨Z247,Z3746,Z247,Z247⟩,⟨Z1148,(R Z4801 u8 8),Z1148,Z1148⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5736,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z7036,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4032 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1381 91),(R Z4902 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R Z6070 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,(R Z7371 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z724,(R Z4356 u56 56),Z724,Z724⟩,⟨Z1518,Z5178,Z1518,Z1518⟩,⟨(R Z2460 u44 44),(R Z6504 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3302,Z7725,Z3302,Z3302⟩⟩,⟨⟨(R u82 Z927 82),(R Z4660 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1635,Z5443,Z1635,Z1635⟩,⟨Z2760,(R Z6858 u104 104),Z2760,Z2760⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z1008 52),(R Z4734 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z5485,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2803,(R Z6898 u71 71),Z2803,Z2803⟩⟩,⟨⟨Z326,Z3823,Z326,Z326⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4840 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,(R Z5780 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R Z7113 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,⟨(R u27 Z1402 27),Z5067,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R (R Z6139 u71 71) u104 104),Z2368,Z2368⟩,⟨Z3205,Z7439,Z3205,Z3205⟩⟩,⟨⟨(R Z776 u71 71),Z4464,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1541,Z5221,Z1541,Z1541⟩,⟨(R Z2537 u81 81),Z6656,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3327,Z7852,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 Z1890 101),Z5587,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2853,Z6945,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z466 10),Z3866,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1245,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1245,Z1245⟩,⟨(R u108 Z2260 108),(R Z5857 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3090 108),(R Z7160 u71 71),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z681,Z4200,Z681,Z681⟩,⟨(R Z1468 u21 21),Z5099,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2392,Z6270,Z2392,Z2392⟩,⟨Z3251,Z7486,Z3251,Z3251⟩⟩,⟨⟨Z805,Z4536,Z805,Z805⟩,⟨(R u27 Z1564 27),Z5301,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2642 u116 116),(R Z6743 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨Z184,Z3691,Z184,Z184⟩,⟨(R u85 Z1130 85),(R Z4783 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1960 37),Z5677,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),(R Z7013 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3984 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,(R Z4886 u8 8),Z1307,Z1307⟩,⟨(R u37 Z2278 37),(R Z6029 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7332,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z706,Z4288,Z706,Z706⟩,⟨Z1504,(R Z5151 u36 36),Z1504,Z1504⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,⟨Z3280,Z7681,Z3280,Z3280⟩⟩,⟨⟨Z823,Z4600,Z823,Z823⟩,⟨Z1606,(R Z5381 u36 36),Z1606,Z1606⟩,⟨(R Z2722 u21 21),Z6792,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3756,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1168,(R Z4806 u8 8),Z1168,Z1168⟩,⟨(R u57 Z2067 57),(R Z5748 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7060 u71 71) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1385 91),Z4920,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨Z3186,(R Z7376 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z733,(R Z4384 u36 36),Z733,Z733⟩,⟨Z1524,(R Z5183 u56 56),Z1524,Z1524⟩,⟨Z2465,Z6515,Z2465,Z2465⟩,⟨Z3306,Z7732,Z3306,Z3306⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4676,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1644,Z5451,Z1644,Z1644⟩,⟨(R (R Z2776 u38 38) u56 56),Z6869,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3596,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z1018 82),(R Z4749 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),(R Z5495 u56 56),(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨Z2821,Z6921,Z2821,Z2821⟩⟩,⟨⟨Z396,Z3833,Z396,Z396⟩,⟨Z1232,(R (R Z4845 u8 8) u56 56),Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R (R Z5785 u36 36) u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2982 121),(R (R Z7120 u71 71) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1422 91),Z5076,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2375,(R Z6150 u71 71),Z2375,Z2375⟩,⟨Z3209,(R Z7462 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z781,Z4484,Z781,Z781⟩,⟨Z1545,Z5247,Z1545,Z1545⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6688,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3641,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1111,(R Z4768 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1895 101),Z5601,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2857,Z6977,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z478 10),Z3875,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1249,(R Z4869 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2264 108),(R Z5871 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3105,(R Z7165 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z685,Z4224,Z685,Z685⟩,⟨(R u85 Z1475 85),(R Z5111 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3260,Z7637,Z3260,Z3260⟩⟩,⟨⟨Z809,Z4552,Z809,Z809⟩,⟨(R u27 Z1571 27),(R Z5309 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2649 52),Z6764,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3390⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,⟨(R u82 Z1134 82),(R Z4790 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z5703 u56 56),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u121 Z2931 121),Z7024,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4000 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1351 82),(R Z4891 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2291 37),Z6038,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3160,Z7340,Z3160,Z3160⟩⟩,⟨⟨Z713,Z4312,Z713,Z713⟩,⟨Z1509,(R Z5155 u36 36),Z1509,Z1509⟩,⟨Z2443,Z6484,Z2443,Z2443⟩,⟨Z3292,(R Z7709 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z827,Z4616,Z827,Z827⟩,⟨Z1626,(R Z5412 u56 56),Z1626,Z1626⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6826,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3456⟩⟩,⟨⟨⟨Z288,Z3762,Z288,Z288⟩,⟨(R u85 Z1176 85),(R Z4812 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2102 121),(R (R Z5757 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R Z7066 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4064,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),(R Z4981 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z6094,Z2341,Z2341⟩,⟨Z3193,Z7390,Z3193,Z3193⟩⟩,⟨⟨Z742,Z4416,Z742,Z742⟩,⟨Z1529,(R Z5189 u56 56),Z1529,Z1529⟩,⟨(R u108 Z2473 108),Z6524,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3310,(R Z7807 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,(R Z5460 u56 56),Z1649,Z1649⟩,⟨Z2781,Z6875,Z2781,Z2781⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨(R u82 Z1029 82),(R Z4754 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5506,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R Z2830 u56 56),Z6929,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3854,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1236,(R (R Z4849 u8 8) u36 36),Z1236,Z1236⟩,⟨(R u108 Z2252 108),(R Z5812 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7126 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u91 Z1426 91),(R Z5084 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,(R Z6162 u71 71),Z2379,Z2379⟩,⟨Z3219,(R Z7467 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z789,Z4504,Z789,Z789⟩,⟨Z1549,(R Z5276 u36 36),Z1549,Z1549⟩,⟨(R (R Z2588 u98 98) u116 116),Z6728,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3359⟩⟩,⟨⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4773 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 Z1901 101),(R Z5616 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2894,(R Z6984 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3881,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1254,(R Z4874 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2268 108),Z5982,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),Z7295,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4244,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u85 Z1487 85),Z5120,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2418,Z6332,Z2418,Z2418⟩,⟨Z3265,(R Z7661 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z814,(R Z4568 u36 36),Z814,Z814⟩,⟨(R u91 Z1585 91),(R Z5323 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z6773,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3417⟩⟩,⟨⟨⟨Z193,Z3724,Z193,Z193⟩,⟨(R u82 Z1138 82),(R Z4796 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1974 37),Z5724,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),Z7029,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,(R Z4016 u8 8),Z565,Z565⟩,⟨(R u27 Z1377 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6054,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3176,Z7347,Z3176,Z3176⟩⟩,⟨⟨(R Z720 u74 74),(R Z4332 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1513,Z5165,Z1513,Z1513⟩,⟨Z2450,Z6491,Z2450,Z2450⟩,⟨Z3298,Z7720,Z3298,Z3298⟩⟩,⟨⟨(R u82 Z920 82),Z4648,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1630,Z5432,Z1630,Z1630⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6834,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3469⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1199 u71 71),(R (R Z4828 u8 8) u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u34 Z2122 34),(R Z5769 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2952 57),(R Z7076 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z622,(R Z4084 u36 36),Z622,Z622⟩,⟨Z1394,(R (R Z5017 u36 36) u56 56),Z1394,Z1394⟩,⟨(R Z2350 u38 38),(R Z6106 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3197,(R Z7426 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z754,(R Z4432 u36 36),Z754,Z754⟩,⟨Z1533,Z5199,Z1533,Z1533⟩,⟨(R Z2485 u104 104),(R Z6612 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3314,(R Z7815 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u91 Z967 91),Z4708,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,(R Z5465 u36 36),Z1654,Z1654⟩,⟨Z2793,Z6883,Z2793,Z2793⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3577,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R Z985 u81 81),Z4728,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5478,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2800,(R (R Z6893 u71 71) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z322 u8 8),Z3817,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1212,(R Z4837 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2144 108),(R Z5776 u36 36),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),(R Z7107 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z644,(R Z4108 u56 56),Z644,Z644⟩,⟨(R u27 Z1399 27),Z5062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2358,(R Z6126 u71 71),Z2358,Z2358⟩,⟨Z3202,Z7433,Z3202,Z3202⟩⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨Z1538,Z5215,Z1538,Z1538⟩,⟨(R u57 Z2503 57),(R Z6624 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3321,Z7836,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3619,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4759 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 Z1885 37),(R Z5538 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,Z6940,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,(R Z4858 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2257 108),(R Z5849 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7150 u71 71) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4184,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1446,Z5095,Z1446,Z1446⟩,⟨Z2386,Z6252,Z2386,Z2386⟩,⟨Z3240,Z7480,Z3240,Z3240⟩⟩,⟨⟨(R Z799 u8 8),Z4524,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z5297,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u35 Z2606 35),(R Z6737 u71 71),(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3378⟩⟩,⟨⟨⟨Z180,Z3670,Z180,Z180⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z4780 u8 8) u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5671 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6991,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3891,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4881 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2274 108),Z6020,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3138 121),Z7304,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z700,(R Z4276 u36 36),Z700,Z700⟩,⟨Z1501,Z5146,Z1501,Z1501⟩,⟨Z2432,Z6450,Z2432,Z2432⟩,⟨Z3274,Z7673,Z3274,Z3274⟩⟩,⟨⟨Z819,(R Z4588 u36 36),Z819,Z819⟩,⟨(R u91 Z1596 91),(R Z5377 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),(R Z6785 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3437⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3749,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1154,(R Z4802 u8 8),Z1154,Z1154⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5737,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7053 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4036 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1382 91),(R Z4903 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z6071 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3182,(R Z7372 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z726,Z4360,Z726,Z726⟩,⟨Z1520,(R Z5179 u56 56),Z1520,Z1520⟩,⟨(R Z2461 u44 44),Z6512,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3303,Z7726,Z3303,Z3303⟩⟩,⟨⟨(R u82 Z929 82),Z4664,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1636,Z5445,Z1636,Z1636⟩,⟨Z2762,(R Z6860 u104 104),Z2762,Z2762⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1009 52),(R Z4738 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),Z5487,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36)⟩,⟨Z2804,(R Z6899 u71 71),Z2804,Z2804⟩⟩,⟨⟨Z390,Z3824,Z390,Z390⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4842 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u35 Z2181 35),(R Z5782 u36 36),(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨(R u121 Z2979 121),(R Z7115 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1403 27),(R Z5069 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2369,(R (R Z6140 u71 71) u104 104),Z2369,Z2369⟩,⟨Z3206,Z7441,Z3206,Z3206⟩⟩,⟨⟨Z777,Z4468,Z777,Z777⟩,⟨Z1542,Z5235,Z1542,Z1542⟩,⟨Z2541,Z6662,Z2541,Z2541⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3635,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1095,(R Z4765 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z5591,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2854,Z6971,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z471 10),Z3868,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1246,(R (R Z4865 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u108 Z2261 108),(R Z5863 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3094 108),(R Z7161 u71 71),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u10 Z682 10),Z4204,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1469 u21 21),Z5100,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2394,Z6272,Z2394,Z2394⟩,⟨Z3257,Z7487,Z3257,Z3257⟩⟩,⟨⟨Z806,(R Z4540 u56 56),Z806,Z806⟩,⟨(R u27 Z1565 27),Z5302,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6745 u71 71),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3385⟩⟩,⟨⟨⟨Z185,Z3692,Z185,Z185⟩,⟨(R u85 Z1131 85),(R Z4784 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1961 37),(R Z5689 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2924 57),(R Z7014 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3988 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u10 Z1319 10),(R Z4887 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2285 37),(R Z6030 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),(R Z7335 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z707,(R Z4300 u56 56),Z707,Z707⟩,⟨Z1505,(R Z5152 u36 36),Z1505,Z1505⟩,⟨Z2437,Z6473,Z2437,Z2437⟩,⟨Z3283,Z7686,Z3283,Z3283⟩⟩,⟨⟨Z824,Z4604,Z824,Z824⟩,⟨Z1620,(R Z5386 u56 56),Z1620,Z1620⟩,⟨(R u101 Z2729 101),Z6818,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3445⟩⟩,⟨⟨⟨Z284,Z3758,Z284,Z284⟩,⟨(R Z1169 u21 21),(R (R Z4809 u8 8) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2093 121),(R Z5749 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R Z7062 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨(R u91 Z1387 91),Z4922,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6082,Z2329,Z2329⟩,⟨Z3187,Z7383,Z3187,Z3187⟩⟩,⟨⟨Z735,Z4388,Z735,Z735⟩,⟨Z1526,Z5184,Z1526,Z1526⟩,⟨(R u108 Z2467 108),Z6516,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3307,(R Z7803 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4680 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1646,Z5452,Z1646,Z1646⟩,⟨(R (R Z2777 u38 38) u56 56),Z6871,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3599,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,(R Z4751 u8 8),Z1021,Z1021⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R Z5503 u56 56),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2824,(R Z6924 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3835,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1233,(R Z4846 u8 8),Z1233,Z1233⟩,⟨(R Z2222 u99 99),(R Z5788 u36 36),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z2998,(R Z7122 u71 71),Z2998,Z2998⟩⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5078 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,(R Z6152 u71 71),Z2376,Z2376⟩,⟨Z3210,(R Z7463 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z783,Z4488,Z783,Z783⟩,⟨Z1546,Z5261,Z1546,Z1546⟩,⟨(R u52 (R u34 Z2555 34) 52),Z6702,(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,Z3352⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3642,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1115,(R Z4769 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1896 101),Z5606,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,Z6979,Z2858,Z2858⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3876,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1250,(R Z4870 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2265 108),Z5907,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R Z7170 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z686,Z4228,Z686,Z686⟩,⟨(R u85 Z1481 85),Z5115,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,(R Z6318 u104 104),Z2406,Z2406⟩,⟨Z3262,Z7638,Z3262,Z3262⟩⟩,⟨⟨Z811,(R Z4556 u36 36),Z811,Z811⟩,⟨(R u27 Z1572 27),Z5312,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2651 52),Z6767,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3412⟩⟩,⟨⟨⟨Z190,Z3718,Z190,Z190⟩,⟨Z1135,(R Z4791 u8 8),Z1135,Z1135⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z5713 u36 36) u56 56),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u121 Z2932 121),Z7025,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4004 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1356 u74 74),(R Z4892 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2294 37),Z6040,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3172,Z7341,Z3172,Z3172⟩⟩,⟨⟨Z717,Z4320,Z717,Z717⟩,⟨Z1510,(R Z5156 u36 36),Z1510,Z1510⟩,⟨Z2444,Z6486,Z2444,Z2444⟩,⟨Z3294,(R Z7710 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z828,Z4620,Z828,Z828⟩,⟨Z1627,(R Z5413 u56 56),Z1627,Z1627⟩,⟨(R u101 Z2738 101),Z6828,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3462⟩⟩,⟨⟨⟨Z289,Z3763,Z289,Z289⟩,⟨(R u85 Z1178 85),(R Z4814 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R Z5759 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R Z7070 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4072,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1391 91),Z4988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,Z6096,Z2342,Z2342⟩,⟨Z3194,Z7395,Z3194,Z3194⟩⟩,⟨⟨Z747,Z4420,Z747,Z747⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨(R u108 Z2474 108),(R Z6606 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3311,(R Z7809 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u27 Z945 27),(R Z4696 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,Z5461,Z1651,Z1651⟩,⟨Z2784,Z6876,Z2784,Z2784⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,(R Z4755 u8 8),Z1032,Z1032⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z5507,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2834,Z6931,Z2834,Z2834⟩⟩,⟨⟨(R Z405 u104 104),Z3858,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1237,(R Z4852 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2253 108),Z5829,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7127 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z674,Z4164,Z674,Z674⟩,⟨(R u91 Z1427 91),Z5085,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,(R Z6166 u71 71),Z2380,Z2380⟩,⟨Z3232,Z7474,Z3232,Z3232⟩⟩,⟨⟨Z790,Z4508,Z790,Z790⟩,⟨Z1550,Z5282,Z1550,Z1550⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,Z3372⟩⟩,⟨⟨⟨Z175,Z3661,Z175,Z175⟩,⟨(R u85 Z1123 85),(R (R Z4774 u8 8) u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5634 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2900,Z6986,Z2900,Z2900⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3882,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4875 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),(R Z5998 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3123 57),Z7296,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4248,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1489,Z5131,Z1489,Z1489⟩,⟨Z2427,Z6338,Z2427,Z2427⟩,⟨Z3267,(R Z7662 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z815,(R Z4572 u36 36),Z815,Z815⟩,⟨(R u91 Z1586 91),Z5326,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6774,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3420⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1139 82),(R Z4797 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1998 101),(R Z5728 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),Z7030,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4020 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1378 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6058,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,Z7348,Z3178,Z3178⟩⟩,⟨⟨Z721,Z4344,Z721,Z721⟩,⟨Z1514,Z5171,Z1514,Z1514⟩,⟨Z2451,(R Z6501 u104 104),Z2451,Z2451⟩,⟨Z3299,Z7721,Z3299,Z3299⟩⟩,⟨⟨(R u82 Z924 82),Z4652,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1631,Z5436,Z1631,Z1631⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6836,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3470⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3811,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1201,(R Z4829 u8 8),Z1201,Z1201⟩,⟨(R u34 (R u10 Z2126 10) 34),(R (R Z5770 u36 36) u56 56),(R u34 (R u10 Z2126 10) 34),(R u34 (R u10 Z2126 10) 34)⟩,⟨(R u57 Z2953 57),(R Z7077 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,Z4088,Z639,Z639⟩,⟨(R u27 Z1395 27),(R Z5020 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),(R Z6110 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,Z7428,Z3198,Z3198⟩⟩,⟨⟨Z757,Z4436,Z757,Z757⟩,⟨Z1534,(R Z5204 u56 56),Z1534,Z1534⟩,⟨Z2488,(R Z6618 u104 104),Z2488,Z2488⟩,⟨Z3315,(R Z7816 u104 104),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z971 91),(R Z4712 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,(R Z5471 u36 36),Z1655,Z1655⟩,⟨Z2794,(R Z6885 u71 71),Z2794,Z2794⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4732,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5480,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2801,(R Z6895 u71 71),Z2801,Z2801⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4838 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2155 108),(R Z5778 u36 36),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),(R (R Z7110 u71 71) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2365,(R (R Z6137 u71 71) u104 104),Z2365,Z2365⟩,⟨Z3203,(R Z7436 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z774 u71 71),(R Z4456 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1539,(R Z5218 u56 56),Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R Z6626 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,Z7840,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3620,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4761 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5550 u36 36),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2842,Z6941,Z2842,Z2842⟩⟩,⟨⟨(R Z455 u74 74),Z3863,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1243,(R (R Z4860 u8 8) u36 36),Z1243,Z1243⟩,⟨(R u108 Z2258 108),Z5852,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3052,(R (R Z7151 u71 71) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z679,Z4188,Z679,Z679⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨Z2388,(R Z6262 u104 104),Z2388,Z2388⟩,⟨Z3245,Z7481,Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),Z4528,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),(R Z5299 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2633,(R (R Z6740 u71 71) u104 104),Z2633,Z2633⟩,Z3380⟩⟩,⟨⟨⟨Z181,Z3689,Z181,Z181⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4781 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1958,Z5674,Z1958,Z1958⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7010 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z541 91),(R Z3976 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4882 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2275 108),Z6026,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3142 121),Z7305,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z701,Z4280,Z701,Z701⟩,⟨Z1502,Z5147,Z1502,Z1502⟩,⟨Z2433,(R Z6462 u104 104),Z2433,Z2433⟩,⟨Z3276,Z7675,Z3276,Z3276⟩⟩,⟨⟨Z820,Z4592,Z820,Z820⟩,⟨(R u91 Z1597 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),Z6790,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3439⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3752,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1156,(R (R Z4803 u8 8) u36 36),Z1156,Z1156⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5740,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R Z7056 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,(R Z4040 u8 8),Z596,Z596⟩,⟨(R u91 Z1383 91),(R Z4911 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6072 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3183,(R Z7374 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z728,Z4364,Z728,Z728⟩,⟨Z1521,Z5180,Z1521,Z1521⟩,⟨(R u108 Z2462 108),Z6513,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3304,Z7730,Z3304,Z3304⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4668,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1640,Z5447,Z1640,Z1640⟩,⟨Z2771,(R Z6861 u104 104),Z2771,Z2771⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u18 18),(R Z4744 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z5490 u56 56),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2805,(R Z6900 u71 71),Z2805,Z2805⟩⟩,⟨⟨Z391,Z3825,Z391,Z391⟩,⟨Z1229,(R Z4843 u8 8),Z1229,Z1229⟩,⟨(R Z2193 u44 44),(R (R Z5783 u36 36) u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),(R Z7116 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,(R Z6146 u71 71),Z2371,Z2371⟩,⟨Z3207,Z7442,Z3207,Z3207⟩⟩,⟨⟨Z778,Z4472,Z778,Z778⟩,⟨Z1543,Z5236,Z1543,Z1543⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6666,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z1109,(R Z4766 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1892 101),(R Z5598 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2855,(R Z6974 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z472 10),Z3873,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1247,(R (R Z4866 u8 8) u36 36),Z1247,Z1247⟩,⟨(R u108 Z2262 108),(R Z5869 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3097 108),(R Z7162 u71 71),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u10 Z683 10),Z4212,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨Z2395,Z6276,Z2395,Z2395⟩,⟨Z3258,Z7488,Z3258,Z3258⟩⟩,⟨⟨Z807,Z4544,Z807,Z807⟩,⟨(R u27 Z1566 27),(R Z5307 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6746 u71 71),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3386⟩⟩,⟨⟨⟨Z186,Z3694,Z186,Z186⟩,⟨(R u82 Z1132 82),(R Z4787 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1962 37),(R Z5698 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),(R Z7015 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3992 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1329 u18 18),(R Z4888 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2287 37),(R Z6031 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3155,Z7337,Z3155,Z3155⟩⟩,⟨⟨Z711,Z4304,Z711,Z711⟩,⟨Z1506,(R (R Z5153 u36 36) u56 56),Z1506,Z1506⟩,⟨Z2438,Z6474,Z2438,Z2438⟩,⟨(R Z3288 u56 56),(R Z7706 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z825,(R Z4608 u56 56),Z825,Z825⟩,⟨Z1621,(R Z5404 u56 56),Z1621,Z1621⟩,⟨(R u101 Z2732 101),(R Z6821 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3446⟩⟩,⟨⟨⟨Z286,Z3759,Z286,Z286⟩,⟨(R Z1170 u21 21),(R Z4810 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),Z5750,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R Z7063 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z609 108),Z4056,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1388 91),Z4924,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z6084,Z2332,Z2332⟩,⟨Z3188,Z7385,Z3188,Z3188⟩⟩,⟨⟨Z738,Z4396,Z738,Z738⟩,⟨Z1527,(R Z5187 u56 56),Z1527,Z1527⟩,⟨(R u108 Z2468 108),Z6521,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3308,(R Z7805 u104 104),Z3308,Z3308⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4684,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1647,Z5453,Z1647,Z1647⟩,⟨(R Z2778 u38 38),Z6872,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3602,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1026 82),(R Z4752 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),(R Z5504 u56 56),(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨(R Z2827 u56 56),Z6926,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3837,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1234,(R Z4847 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2250 108),(R Z5803 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7123 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,(R Z4152 u36 36),Z671,Z671⟩,⟨(R u91 Z1424 91),Z5082,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,(R Z6158 u71 71),Z2377,Z2377⟩,⟨Z3211,(R Z7465 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z784,Z4496,Z784,Z784⟩,⟨Z1547,Z5267,Z1547,Z1547⟩,⟨(R u82 Z2574 82),(R Z6713 u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3353⟩⟩,⟨⟨⟨Z172,Z3644,Z172,Z172⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4771 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1898 101),Z5607,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2887,Z6980,Z2887,Z2887⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3879,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1251,(R (R Z4872 u8 8) u56 56),Z1251,Z1251⟩,⟨(R u108 Z2266 108),Z5954,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3112 57),(R Z7171 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z687,Z4236,Z687,Z687⟩,⟨(R u85 Z1482 85),Z5116,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2414,(R Z6320 u104 104),Z2414,Z2414⟩,⟨Z3263,Z7640,Z3263,Z3263⟩⟩,⟨⟨Z812,(R Z4560 u36 36),Z812,Z812⟩,⟨(R u91 Z1580 91),Z5315,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2656 52),Z6768,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3413⟩⟩,⟨⟨⟨Z191,Z3719,Z191,Z191⟩,⟨Z1136,(R Z4792 u8 8),Z1136,Z1136⟩,⟨(R u37 Z1972 37),(R Z5716 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),Z7026,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4008 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),Z6042,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3173,Z7342,Z3173,Z3173⟩⟩,⟨⟨(R Z718 u74 74),Z4324,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,(R Z5161 u56 56),Z1511,Z1511⟩,⟨Z2445,Z6489,Z2445,Z2445⟩,⟨Z3295,(R Z7711 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z829,Z4624,Z829,Z829⟩,⟨Z1628,(R Z5414 u56 56),Z1628,Z1628⟩,⟨(R u101 Z2740 101),(R Z6831 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3463⟩⟩,⟨⟨⟨Z293,Z3799,Z293,Z293⟩,⟨(R u85 Z1187 85),(R Z4826 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2112,(R Z5760 u36 36),Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R Z7071 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,⟨(R u91 Z1392 91),Z4989,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z6098,Z2345,Z2345⟩,⟨Z3195,Z7396,Z3195,Z3195⟩⟩,⟨⟨Z751,Z4424,Z751,Z751⟩,⟨Z1531,Z5191,Z1531,Z1531⟩,⟨Z2477,(R Z6608 u104 104),Z2477,Z2477⟩,⟨Z3312,(R Z7810 u104 104),Z3312,Z3312⟩⟩,⟨⟨(R u27 Z947 27),Z4700,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1652,Z5462,Z1652,Z1652⟩,⟨Z2790,Z6881,Z2790,Z2790⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3614,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1040 u116 116),(R Z4756 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1879 37),Z5508,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2837,Z6934,Z2837,Z2837⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1238,(R (R Z4855 u8 8) u56 56),Z1238,Z1238⟩,⟨(R u108 Z2254 108),(R Z5839 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7146 u71 71) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z675,Z4168,Z675,Z675⟩,⟨(R u91 Z1428 91),Z5087,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,(R Z6168 u71 71),Z2381,Z2381⟩,⟨Z3233,Z7476,Z3233,Z3233⟩⟩,⟨⟨Z793,Z4512,Z793,Z793⟩,⟨Z1551,Z5283,Z1551,Z1551⟩,⟨(R u52 (R u35 Z2597 35) 52),(R Z6732 u71 71),(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3373⟩⟩,⟨⟨⟨Z176,Z3663,Z176,Z176⟩,⟨(R u85 Z1124 85),(R Z4776 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1939 101),(R Z5648 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6987,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4876 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2270 108),(R Z6000 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),(R Z7299 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z691,Z4252,Z691,Z691⟩,⟨(R u85 Z1493 85),(R Z5134 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,Z6340,Z2429,Z2429⟩,⟨Z3268,(R Z7664 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z816,(R (R Z4576 u36 36) u56 56),Z816,Z816⟩,⟨(R u91 Z1590 91),Z5354,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6776,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3432⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1140 82),(R Z4798 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z5734 u56 56),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨(R u121 Z2938 121),Z7034,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4024 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6060,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,Z7350,Z3179,Z3179⟩⟩,⟨⟨(R Z722 u74 74),Z4348,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1515,(R Z5174 u56 56),Z1515,Z1515⟩,⟨Z2455,(R Z6502 u104 104),Z2455,Z2455⟩,⟨Z3300,Z7722,Z3300,Z3300⟩⟩,⟨⟨(R u82 Z925 82),Z4656,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1632,(R Z5439 u56 56),Z1632,Z1632⟩,⟨Z2753,Z6838,Z2753,Z2753⟩,Z3472⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3813,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1202,(R Z4831 u8 8),Z1202,Z1202⟩,⟨(R u34 Z2134 34),(R Z5773 u36 36),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u57 Z2956 57),(R Z7079 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z640,Z4092,Z640,Z640⟩,⟨(R u27 Z1396 27),(R Z5038 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),(R Z6112 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,Z7429,Z3199,Z3199⟩⟩,⟨⟨Z760,Z4440,Z760,Z760⟩,⟨Z1535,Z5211,Z1535,Z1535⟩,⟨(R u57 Z2490 57),(R Z6619 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3316,(R Z7817 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u91 Z979 91),(R Z4716 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,(R Z5472 u36 36),Z1656,Z1656⟩,⟨Z2795,(R Z6886 u71 71),Z2795,Z2795⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35043 ok35043)
