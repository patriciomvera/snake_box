import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s25589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150422813661565763608) (lf 57349) (lf 57349)) (node (lf 2023609) (lf 139654084493438) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 1153049056546455564) (lf 140202699612375) (lf 140202699612375)) (lf 141304224522429)) (node (node (lf 5704491033) (lf 8412679153700431380508) (lf 5704491033) (lf 5704491033)) (node (lf 7084401006900703232156) (lf 127551335628812) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 108203214755541699262988326) (lf 1062958370958917674) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227913)) (node (node (lf 12819095707) (lf 9297996775047603634216) (lf 12819095707) (lf 12819095707)) (node (lf 745551) (lf 999920071542030428) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 1153052355081388112) (lf 139104396091621) (lf 139104396091621)) (lf 3211591)) (node (node (lf 2751782949) (lf 1135030262943416416) (lf 2751782949) (lf 2751782949)) (node (lf 8120967253) (lf 1153042459476590600) (lf 8120967253) (lf 8120967253)) (lf 8121131061) (lf 3441023))) (node (node (node (lf 1335431) (lf 1117024659184746520) (lf 1335431) (lf 1335431)) (node (lf 8120639513) (lf 1135039062794535012) (lf 8120639513) (lf 8120639513)) (node (lf 6510321745) (lf 8707755000186771390490) (lf 6510321745) (lf 6510321745)) (lf 141304358887647)) (node (node (lf 14429642899) (lf 9372062967922403770396) (lf 14429642899) (lf 14429642899)) (node (lf 12953575611) (lf 98417297195044) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 999902477678149692) (lf 66527500754985) (lf 66527500754985)) (lf 3162395)) (node (node (lf 12953297049) (lf 9150539916047970631720) (lf 12953297049) (lf 12953297049)) (node (lf 5436465223) (lf 129749619933192) (lf 5436465223) (lf 5436465223)) (lf 13503584176538450182190) (lf 3195229)) (node (node (lf 10994520702000933650442) (lf 8264979113515059462196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14967070931) (lf 1044919782924828684) (lf 14967070931) (lf 14967070931)) (lf 991351) (lf 1134999473395925003))) (node (node (node (lf 1368199) (lf 8486258964412544385052) (lf 1368199) (lf 1368199)) (node (lf 94905178115550791936065562) (lf 103366105989128) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1053968771944571042) (lf 90165322530852) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70927023611969)) (node (node (lf 85232590957989897477251082) (lf 1144046257351671838) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559295) (lf 990895284127760444) (lf 17248559295) (lf 17248559295)) (node (lf 132506789388489) (lf 1062958370958999622) (lf 132506789388489) (lf 132506789388489)) (lf 3309867)) (node (node (lf 1351717) (lf 1144046258022760488) (lf 1351717) (lf 1351717)) (node (lf 184724396580942) (lf 1071946878649925640) (lf 184724396580942) (lf 184724396580942)) (lf 8855513644349823500462) (lf 3228009)) (node (node (lf 130854635823270) (lf 8412724206189379584058) (lf 130854635823270) (lf 130854635823270)) (node (lf 105181121531399715726983196) (lf 129749620178956) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1121531563521933496) (lf 6198817661073102192664))) (node (node (node (lf 1206980094170578948) (lf 6862999529118679597084) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723570810909) (lf 12012830732) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081112293) (lf 8191345250811324891172) (lf 134706081112293) (lf 134706081112293)) (lf 141303956250849)) (node (node (lf 4093878285) (lf 7084333443002902364200) (lf 4093878285) (lf 4093878285)) (node (lf 125358017413252) (lf 120958292295760) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040960235) (lf 9445795924111591833670) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 1008911881190768704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 134155184283858) (lf 108857020432392) (lf 134155184283858) (lf 134155184283858)) (lf 2007267) (lf 3391859)) (node (node (lf 3825639461) (lf 9298276011418640646208) (lf 3825639461) (lf 3825639461)) (node (lf 8265136760400524181660) (lf 122052099571724) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889607261) (lf 9150341748868272947224)))) (node (node (node (node (lf 90119) (lf 963880281621315608) (lf 90119) (lf 90119)) (node (lf 1564839) (lf 1080987070233313366) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 738675006653104154) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513900345131228)) (node (node (lf 10182981046451145162756) (lf 9150593952646429409308) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 9298010295745849426076) (lf 846775146571595802) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608643271) (lf 129749620490282) (lf 128108608643271) (lf 128108608643271)) (lf 3178765)) (node (node (lf 1826975) (lf 8265006128515753967656) (lf 1826975) (lf 1826975)) (node (lf 12175328519692063621130) (lf 1062971565836959838) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057627309) (lf 9445732885811436437596) (lf 132507057627309) (lf 132507057627309)) (lf 3162443)) (node (node (lf 57728185999397) (lf 139654084264062) (lf 57728185999397) (lf 57728185999397)) (node (lf 1549291054145634328) (lf 1153043558988234760) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 7852564533) (lf 131951999082526))) (node (node (node (lf 872488965) (lf 6862900449926877265948) (lf 872488965) (lf 872488965)) (node (lf 16711622837) (lf 1144052859924365436) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 999883785980477466) (lf 141302345490653) (lf 141302345490653)) (lf 140203773386943)) (node (node (lf 1253401) (lf 9297915704756752678942) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 1062947929356861476) (lf 12819325103) (lf 12819325103)) (node (lf 1621361843598295080) (lf 1153024867290447932) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3293467)) (node (node (lf 1581209) (lf 9150548923247225389096) (lf 1581209) (lf 1581209)) (node (lf 7449731143) (lf 846761396367736840) (lf 7449731143) (lf 7449731143)) (lf 140203907735787) (lf 3342685)) (node (node (lf 130304812884133) (lf 1080969475765305396) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846119067) (lf 90165322481676) (lf 16846119067) (lf 16846119067)) (lf 2089207) (lf 16107765827))) (node (node (node (lf 22541666164743) (lf 810742501396086812) (lf 22541666164743) (lf 22541666164743)) (node (lf 1126004373065261234) (lf 12013142024) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520101) (lf 891802891542118436) (lf 59930162520101) (lf 59930162520101)) (lf 70926620958785)) (node (node (lf 837756402579759250) (lf 864785697729937448) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1153027620231151800) (lf 1044938479656304700) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803241) (lf 8560280150977884684358) (lf 136905372803241) (lf 136905372803241)) (lf 3211569)) (node (node (lf 10773348921001831055364) (lf 1008901985586118702) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430150867) (lf 120952453414920) (lf 14430150867) (lf 14430150867)) (lf 132507192107241) (lf 3244397)) (node (node (lf 20401471528) (lf 9150620990736868098106) (lf 20401471528) (lf 20401471528)) (node (lf 123709890978005) (lf 999902477677985804) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675) (lf 8264852997332330070040))) (node (node (node (lf 113261375897734) (lf 8486313007608072929308) (lf 113261375897734) (lf 113261375897734)) (node (lf 106115557187757) (lf 108863664209932) (lf 106115557187757) (lf 106115557187757)) (node (lf 134705812644005) (lf 9445723847825856102436) (lf 134705812644005) (lf 134705812644005)) (lf 9482770506747171569856)) (node (node (lf 12684861595) (lf 9150368779262130241576) (lf 12684861595) (lf 12684861595)) (node (lf 12027736550504854511682) (lf 135804584968272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846282987) (lf 1062970465587003472) (lf 16846282987) (lf 16846282987)) (lf 3195197)) (node (node (lf 8412526040113556504708) (lf 1144019870012129344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 122609976631495) (lf 1071965570347876360) (lf 122609976631495) (lf 122609976631495)) (lf 2023635) (lf 3408249)) (node (node (lf 134702859493557) (lf 1008923977697722454) (lf 134702859493557) (lf 134702859493557)) (node (lf 9298167940976408625308) (lf 140746078945292) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889361469) (lf 131952939302936)))) (node (node (node (node (lf 286739) (lf 8412724187497681911832) (lf 286739) (lf 286739)) (node (lf 9076653869361316282518) (lf 1117024664016584800) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 846761397710192666) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9335178535360133824700)) (node (node (lf 10182981059645553180676) (lf 1080989265364287516) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4362592287) (lf 135800021450778) (lf 4362592287) (lf 4362592287)) (node (lf 127008828350631) (lf 891816085681651772) (lf 127008828350631) (lf 127008828350631)) (lf 3293453)) (node (node (lf 14966579355) (lf 9371810772940340330536) (lf 14966579355) (lf 14966579355)) (node (lf 1794255) (lf 90162369495048) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 9445795936206219739228) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178833)) (node (node (lf 128104447402149) (lf 8486313017503677579310) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241869907) (lf 1153051255569743880) (lf 6241869907) (lf 6241869907)) (lf 16712114357) (lf 837761894164414504))) (node (node (node (lf 2483134469) (lf 9297870667660967264284) (lf 2483134469) (lf 2483134469)) (node (lf 16711622825) (lf 3422650376) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668572) (lf 1153006175592775706) (lf 140752589668572) (lf 140752589668572)) (lf 9445881518900173848766)) (node (node (lf 466969) (lf 8264952079822667284510) (lf 466969) (lf 466969)) (node (lf 17114325167) (lf 12013142058) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659625) (lf 8781650081564498575420) (lf 128108608659625) (lf 128108608659625)) (lf 3195173)) (node (node (lf 1008911880251736216) (lf 9298167911833444024360) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1695943) (lf 1062934181702746120) (lf 1695943) (lf 1695943)) (lf 140203907735759) (lf 3514795)) (node (node (lf 129754989961380) (lf 9150620987438333214772) (lf 129754989961380) (lf 129754989961380)) (node (lf 53332555816989) (lf 1062939679260966924) (lf 53332555816989) (lf 53332555816989)) (lf 8658034793) (lf 5829873772398985314328))) (node (node (node (lf 9740061028098481635332) (lf 954857689472204828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35738222026781) (lf 122057803939848) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745918501) (lf 8781541981979301953572) (lf 64328745918501) (lf 64328745918501)) (lf 141304358969537)) (node (node (lf 981886983952621714) (lf 1008900885806055464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14295867593) (lf 999907980940656710) (lf 14295867593) (lf 14295867593)) (node (lf 9150666052579048063144) (lf 8560289158177139441734) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391797)) (node (node (lf 125905424130211) (lf 1116991675178090548) (lf 125905424130211) (lf 125905424130211)) (node (lf 14430134419) (lf 891816085010481160) (lf 14430134419) (lf 14430134419)) (lf 132507124990184) (lf 3162479)) (node (node (lf 1466419) (lf 1144024269400817728) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 108857020432396) (lf 139103053766813) (lf 139103053766813)) (lf 16980599003) (lf 9297870665461944008728))) (node (node (node (lf 679955) (lf 7084387479601361141788) (lf 679955) (lf 679955)) (node (lf 106115557138605) (lf 12013142028) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676901) (lf 9445732855025110859812) (lf 15906676901) (lf 15906676901)) (lf 3162371)) (node (node (lf 120958896808090) (lf 7084360464600666636328) (lf 120958896808090) (lf 120958896808090)) (node (lf 118210990497927) (lf 129754385449040) (lf 118210990497927) (lf 118210990497927)) (node (lf 200118431989860) (lf 1062971565098647632) (lf 200118431989860) (lf 200118431989860)) (lf 3375425)) (node (node (lf 6912598055) (lf 1008922876307046484) (lf 6912598055) (lf 6912598055)) (node (lf 1108003719927611542) (lf 127550328799240) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056371) (lf 3219847)) (node (node (lf 1098981675520925874) (lf 131956429357152) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825364451415) (lf 1071977664975962124) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768237) (lf 6862999526919656341528)))) (node (node (node (node (lf 1106053) (lf 9371954879332323426328) (lf 1106053) (lf 1106053)) (node (lf 4362543145) (lf 9372063005305799114848) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 891797393983979546) (lf 70925010329693) (lf 70925010329693)) (lf 70927023595583)) (node (node (lf 2080563219) (lf 1117024659453181980) (lf 2080563219) (lf 2080563219)) (node (lf 8523341883) (lf 846775147242684452) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 8707755018878469062716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227925)) (node (node (lf 1302681) (lf 1117002670025932840) (lf 1302681) (lf 1302681)) (node (lf 1810637) (lf 5368807432) (lf 1810637) (lf 1810637)) (node (lf 1957999) (lf 8781713150650979549278) (lf 1957999) (lf 1957999)) (lf 3293521)) (node (node (lf 127554691580068) (lf 8486511175887282241582) (lf 127554691580068) (lf 127554691580068)) (node (lf 14967087323) (lf 891797393312530444) (lf 14967087323) (lf 14967087323)) (lf 16443547861) (lf 131952669949963))) (node (node (node (lf 1543577607) (lf 7084306414808068325404) (lf 1543577607) (lf 1543577607)) (node (lf 33539064422427) (lf 98416625664008) (lf 33539064422427) (lf 33539064422427)) (node (lf 15369789603) (lf 8560289133987883630618) (lf 15369789603) (lf 15369789603)) (lf 70927023841377)) (node (node (lf 32437673631771) (lf 131954818400286) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575929) (lf 103359462211635) (lf 4362575929) (lf 4362575929)) (node (lf 136904835915977) (lf 9445804925813288452156) (lf 136904835915977) (lf 136904835915977)) (lf 3326245)) (node (node (lf 6644129827) (lf 1080990365681238056) (lf 6644129827) (lf 6644129827)) (node (lf 184724396580942) (lf 990882084149297160) (lf 184724396580942) (lf 184724396580942)) (lf 140203773452463) (lf 3408231)) (node (node (lf 7449468971) (lf 8265006138411358617658) (lf 7449468971) (lf 7449468971)) (node (lf 68725987057693) (lf 5369053196) (lf 68725987057693) (lf 68725987057693)) (lf 141303956185273) (lf 8412417942723020161048))) (node (node (node (lf 352267) (lf 1116987276057837596) (lf 352267) (lf 352267)) (node (lf 68723570860061) (lf 130853897093128) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474425509) (lf 1044925280483409956) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751857)) (node (node (lf 6241361947) (lf 1135001675372658728) (lf 6241361947) (lf 6241361947)) (node (lf 15369576581) (lf 1112518863621029958) (lf 15369576581) (lf 15369576581)) (node (lf 8255283307) (lf 8707908146763358076998) (lf 8255283307) (lf 8255283307)) (lf 3424567)) (node (node (lf 95119098552453) (lf 131953878990906) (lf 95119098552453) (lf 95119098552453)) (node (lf 696403) (lf 1044938474622779400) (lf 696403) (lf 696403)) (lf 1007667) (lf 3309935)) (node (node (lf 1532083) (lf 9371954901322555981888) (lf 1532083) (lf 1532083)) (node (lf 139103322218701) (lf 1062958370958917644) (lf 139103322218701) (lf 139103322218701)) (lf 17114816699) (lf 7895963151853741735960))) (node (node (node (lf 945853788618670227) (lf 1080969474154692636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139101174472861) (lf 122057803939852) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731273482311) (lf 103359462211626) (lf 57731273482311) (lf 57731273482311)) (lf 3547567)) (node (node (lf 1288081174635470874) (lf 9371756729744811786280) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 1035941177416278150) (lf 135805658841168) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507057873125) (lf 1071984262045827152) (lf 132507057873125) (lf 132507057873125)) (lf 3506497)) (node (node (lf 15503515811) (lf 1008923975818674262) (lf 15503515811) (lf 15503515811)) (node (lf 5839167513) (lf 999920069864292360) (lf 5839167513) (lf 5839167513)) (lf 9224480056518695862450) (lf 3539325)) (node (node (lf 1515699) (lf 131956697792612) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 1071978764487606284) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719085) (lf 7896044216647034552344))))) (node (node (node (node (node (lf 155653) (lf 9297996766251510611992) (lf 155653) (lf 155653)) (node (lf 1564851) (lf 1144052857240010876) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 1071986461069115404) (lf 122610245099679) (lf 122610245099679)) (lf 139104664527069)) (node (node (lf 5704687641) (lf 8412724189696705167388) (lf 5704687641) (lf 5704687641)) (node (lf 9298023808194401697964) (lf 129749620252684) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214782563847118569510) (lf 120952453726250) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3260681)) (node (node (lf 14966579355) (lf 9371783751342576058408) (lf 14966579355) (lf 14966579355)) (node (lf 876623) (lf 1044957171353976926) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 8560289170271767347292) (lf 132507057823917) (lf 132507057823917)) (lf 3227975)) (node (node (lf 2751782921) (lf 1144037462198173792) (lf 2751782921) (lf 2751782921)) (node (lf 6510256153) (lf 1044957166320730120) (lf 6510256153) (lf 6510256153)) (lf 8389566565) (lf 131951596429336))) (node (node (node (lf 1335443) (lf 1144046256949018648) (lf 1335443) (lf 1335443)) (node (lf 12953526453) (lf 1117024664419237990) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 8781541976481743814682) (lf 8657838173) (lf 8657838173)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 9372080982320913285148) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 90167940087844) (lf 12953575599) (lf 12953575599)) (node (lf 66527500738601) (lf 1044938474622943292) (lf 66527500738601) (lf 66527500738601)) (lf 3195163)) (node (node (lf 1581213) (lf 9298113868637915480104) (lf 1581213) (lf 1581213)) (node (lf 6376005711) (lf 130849265778696) (lf 6376005711) (lf 6376005711)) (lf 13503516619794991923246) (lf 3244381)) (node (node (lf 10994736874783047434250) (lf 1080966177230372916) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16846151899) (lf 1153006175592333324) (lf 16846151899) (lf 16846151899)) (lf 1040503) (lf 1134999473396146216))) (node (node (node (lf 1630343) (lf 1080956280014962716) (lf 1630343) (lf 1630343)) (node (lf 105016045559963) (lf 108863664209928) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 990882084149346340) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 85232590957988797898440714) (lf 783720904437121064) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953559225) (lf 1112510066856788028) (lf 12953559225) (lf 12953559225)) (node (lf 132506789388457) (lf 1071965570347958342) (lf 132506789388457) (lf 132506789388457)) (lf 3326251)) (node (node (lf 55528894308389) (lf 9298275998224501112872) (lf 55528894308389) (lf 55528894308389)) (node (lf 22549364817) (lf 1153011673150554120) (lf 22549364817) (lf 22549364817)) (lf 9372026984762365821102) (lf 3309929)) (node (node (lf 4362461225) (lf 8486511182484352008250) (lf 4362461225) (lf 4362461225)) (node (lf 12839492374438441861148) (lf 891816085010481164) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153058410315186360) (lf 774706007527112728))) (node (node (node (lf 1433735) (lf 7084360458003596869660) (lf 1433735) (lf 1433735)) (node (lf 11658900736126696767516) (lf 16576233484) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15906709733) (lf 8560280132286187012132) (lf 15906709733) (lf 15906709733)) (lf 141303956250817)) (node (node (lf 6241361933) (lf 8264925063722461151272) (lf 6241361933) (lf 6241361933)) (node (lf 125358554284164) (lf 120954265763920) (lf 125358554284164) (lf 125358554284164)) (node (lf 15906726115) (lf 9445804931310846591046) (lf 15906726115) (lf 15906726115)) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 131954281644096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1761367) (lf 990900775847247880) (lf 1761367) (lf 1761367)) (lf 2007251) (lf 3539315)) (node (node (lf 4094074917) (lf 9372062987713613070400) (lf 4094074917) (lf 4094074917)) (node (lf 9298167940976811344028) (lf 127550328799244) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 68727732019293) (lf 954857689203769368)))) (node (node (node (node (lf 155655) (lf 1008916277895102488) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 1144046261109768278) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 8707601877799440515098) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131196)) (node (node (lf 10182981059645553180690) (lf 9298167905236374257692) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 9298023808193998979228) (lf 891811142845382682) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777095) (lf 140746078945322) (lf 131407277777095) (lf 131407277777095)) (lf 3195149)) (node (node (lf 14966841503) (lf 1080969474959999016) (lf 14966841503) (lf 14966841503)) (node (lf 1695949) (lf 1112518865231642718) (lf 1695949) (lf 1695949)) (node (lf 139104127393965) (lf 8707908158857985982556) (lf 139104127393965) (lf 139104127393965)) (lf 3195211)) (node (node (lf 57727112224777) (lf 1135043457082949752) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248956256280) (lf 1062977062656868360) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980582645) (lf 810740295393411083))) (node (node (node (lf 73733) (lf 8264852999531353325596) (lf 73733) (lf 73733)) (node (lf 12953526441) (lf 9372081032898448162936) (lf 12953526441) (lf 12953526441)) (node (lf 15101321437) (lf 1044919782925271066) (lf 15101321437) (lf 15101321437)) (lf 9445881521099734106334)) (node (node (lf 204823) (lf 864785697058848798) (lf 204823) (lf 204823)) (node (lf 12819325087) (lf 1071955128611618852) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404901) (lf 8707854098070271393852) (lf 132506789404901) (lf 132506789404901)) (lf 3359007)) (node (node (lf 1843353) (lf 8486511172588747358248) (lf 1843353) (lf 1843353)) (node (lf 7449862223) (lf 84667764260872) (lf 7449862223) (lf 7449862223)) (lf 132507192090799) (lf 3162463)) (node (node (lf 12617883812) (lf 1080980470881746996) (lf 12617883812) (lf 12617883812)) (node (lf 9224371956933029675162) (lf 990882084149297164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023655) (lf 131956428505099))) (node (node (node (lf 9740061028098481635332) (lf 837764099160358940) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1126004372998078618) (lf 7986610184) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328745951333) (lf 8117459195324550135844) (lf 64328745951333) (lf 64328745951333)) (lf 141304359002361)) (node (node (lf 981871590655615122) (lf 109962706878504) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 581699) (lf 1071960077420576828) (lf 581699) (lf 581699)) (node (lf 132506789159081) (lf 8707854103567829532742) (lf 132506789159081) (lf 132506789159081)) (lf 3244337)) (node (node (lf 10773348927598900822020) (lf 837768498280611892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698586323) (lf 122052099260424) (lf 14698586323) (lf 14698586323)) (lf 141303419363565) (lf 3260781)) (node (node (lf 20401618990) (lf 1135039059975962682) (lf 20401618990) (lf 20401618990)) (node (lf 123709890977949) (lf 1044938474622779404) (lf 123709890977949) (lf 123709890977949)) (lf 8523833403) (lf 8412426949922274918424))) (node (node (node (lf 1204243) (lf 1080962877084827676) (lf 1204243) (lf 1204243)) (node (lf 139101174472891) (lf 108859637678092) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241445) (lf 8560289139485441769508) (lf 15638241445) (lf 15638241445)) (lf 9482770506746634698944)) (node (node (lf 14832345243) (lf 9297942731852075089960) (lf 14832345243) (lf 14832345243)) (node (lf 12027664488512300269574) (lf 127555362160720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764565946594) (lf 1071977664975962192) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277117)) (node (node (lf 8412526040113757855876) (lf 123158725492832) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609976533143) (lf 1153030364848504840) (lf 122609976533143) (lf 122609976533143)) (lf 2023603) (lf 3424633)) (node (node (lf 134702859460773) (lf 1035945575461994582) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 999920069864292364) (lf 1826911) (lf 1826911)) (lf 68727329366109) (lf 1116987275789402136)))) (node (node (node (node (lf 548883) (lf 8486511163792654336024) (lf 548883) (lf 548883)) (node (lf 1515577) (lf 1135039062526099552) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 8117414153830718210074) (lf 1843297) (lf 1843297)) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 9150611967044938924060) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 1044933530176258074) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 8117459208518689669180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326221)) (node (node (lf 14966841503) (lf 963880282695057448) (lf 14966841503) (lf 14966841503)) (node (lf 1925327) (lf 2818670600) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 9445804943405474496604) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211601)) (node (node (lf 128105521160357) (lf 8264979110216524578862) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241869851) (lf 1153052355081388040) (lf 6241869851) (lf 6241869851)) (lf 16980549861) (lf 864783491727163403))) (node (node (node (lf 303109) (lf 774711505353768988) (lf 303109) (lf 303109)) (node (lf 16711622809) (lf 12012584968) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 8191345245313766752282) (lf 6913040483) (lf 6913040483)) (lf 9408965512754617893054)) (node (node (lf 3825410057) (lf 8412526032412612132894) (lf 3825410057) (lf 3825410057)) (node (lf 17114325151) (lf 16576544810) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803303) (lf 9445732868219250393148) (lf 136905372803303) (lf 136905372803303)) (lf 3227941)) (node (node (lf 1335331) (lf 9371954888128416448552) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 1071941381091704840) (lf 16040845519) (lf 16040845519)) (lf 140203907735727) (lf 3375461)) (node (node (lf 1433647) (lf 1117024661063794740) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 1071946878649925644) (lf 68725718605853) (lf 68725718605853)) (lf 8121032761) (lf 6198808653873847435288))) (node (node (node (lf 1188972293469052932) (lf 963864888726962204) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 68723839311931) (lf 127555362160648) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604255219359170596) (lf 9445624768634053771300) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358904033)) (node (node (lf 1286173) (lf 1026915284315570216) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 1112511167039520838) (lf 13758963845) (lf 13758963845)) (node (lf 9150666052578913616040) (lf 8707863110767084290118) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424565)) (node (node (lf 99517413499043) (lf 1135006073687605300) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698569875) (lf 103359462211592) (lf 14698569875) (lf 14698569875)) (lf 140753663541484) (lf 3211631)) (node (node (lf 434227) (lf 1080987068756918336) (lf 434227) (lf 434227)) (node (lf 123709890928845) (lf 990900775847247884) (lf 123709890928845) (lf 123709890928845)) (lf 16980598971) (lf 774711505085333528))) (node (node (node (lf 1812127763) (lf 9297996768450533867548) (lf 1812127763) (lf 1812127763)) (node (lf 139101174472885) (lf 7986610188) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547813) (lf 8781695104366632828964) (lf 16443547813) (lf 16443547813)) (lf 3195139)) (node (node (lf 1302559) (lf 8264952085320225423400) (lf 1302559) (lf 1302559)) (node (lf 127008023044231) (lf 129750358917200) (lf 127008023044231) (lf 127008023044231)) (node (lf 200119438647402) (lf 1071978764487606352) (lf 200119438647402) (lf 200119438647402)) (lf 3408193)) (node (node (lf 11745435815) (lf 1117009267364134996) (lf 11745435815) (lf 11745435815)) (node (lf 1108007568553853078) (lf 129749620490248) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1859795) (lf 3375485)) (node (node (lf 1098979476296319140) (lf 1117015866312949856) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909938719) (lf 1153042459476590604) (lf 52232909938719) (lf 52232909938719)) (lf 141304224768189) (lf 7896017195049270280216)))) (node (node (node (node (lf 1204357) (lf 9150611964845915668504) (lf 1204357) (lf 1204357)) (node (lf 4362543129) (lf 9372081019704308629600) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 8117459189826991996954) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634747966)) (node (node (lf 5838725143) (lf 1135039057962696732) (lf 5838725143) (lf 5838725143)) (node (lf 4228243487) (lf 891811143516471332) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 8781541995173441486908) (lf 1908841) (lf 1908841)) (lf 3277077)) (node (node (lf 1581215) (lf 7896161319033439420456) (lf 1581215) (lf 1581215)) (node (lf 1941709) (lf 120952453169160) (lf 1941709) (lf 1941709)) (node (lf 69826438324327) (lf 8781713156148537688168) (lf 69826438324327) (lf 69826438324327)) (lf 3342673)) (node (node (lf 127555698237606) (lf 1080987067548958766) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832853203) (lf 84667764260876) (lf 14832853203) (lf 14832853203)) (lf 16443547829) (lf 131952670171176))) (node (node (node (lf 2617319431) (lf 7822176177757792567324) (lf 2617319431) (lf 2617319431)) (node (lf 34638576050203) (lf 98417296834568) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 8707863086577828479002) (lf 15772475619) (lf 15772475619)) (lf 70927023841345)) (node (node (lf 50031738724379) (lf 8486511167091189219358) (lf 50031738724379) (lf 50031738724379)) (node (lf 8657575997) (lf 103366106153020) (lf 8657575997) (lf 8657575997)) (node (lf 136904835915945) (lf 990900775847329862) (lf 136904835915945) (lf 136904835915945)) (lf 3162411)) (node (node (lf 11208532131) (lf 9150620980841263448104) (lf 11208532131) (lf 11208532131)) (node (lf 184724396580942) (lf 999889283538255880) (lf 184724396580942) (lf 184724396580942)) (lf 140203773255855) (lf 3457383)) (node (node (lf 11142328850567594852390) (lf 1080969476167958586) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 68725718556701) (lf 120952453414924) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284712) (lf 8486204919017992585240))) (node (node (node (lf 1206980094170578948) (lf 1135001674567352348) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35738221977629) (lf 98416625664012) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676963) (lf 1062939679261327396) (lf 15906676963) (lf 15906676963)) (lf 141304224751809)) (node (node (lf 33537051025421) (lf 1144008874627416104) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369674885) (lf 1112519963132674118) (lf 15369674885) (lf 15369674885)) (node (lf 7315742763) (lf 8781695123058330501190) (lf 7315742763) (lf 7315742763)) (lf 3473719)) (node (node (lf 125905692598437) (lf 1135009372222488634) (lf 125905692598437) (lf 125905692598437)) (node (lf 761941) (lf 1062952873400696840) (lf 761941) (lf 761941)) (lf 111830139851395718072385586) (lf 3342703)) (node (node (lf 1466531) (lf 1117024661869101120) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 1071965570347876364) (lf 139103322218653) (lf 139103322218653)) (lf 16846250171) (lf 8264898033328603856920))) (node (node (node (lf 3557007379) (lf 9298023790048298139676) (lf 3557007379) (lf 3557007379)) (node (lf 103915996946589) (lf 122053777408012) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029942616135) (lf 108857020432426) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 1288081174635470870) (lf 7084387486198430908456) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1035945575865442438) (lf 140749501890640) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091627) (lf 1153049056546455632) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 11745419399) (lf 1117010366875762774) (lf 11745419399) (lf 11745419399)) (node (lf 8120967255) (lf 1044956066809085960) (lf 8120967255) (lf 8120967255)) (lf 2007157) (lf 3359103)) (node (node (lf 1564857) (lf 131956832010342) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 1153043558988234764) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224719037) (lf 8264979098121896673304))))) (node (node (node (node (node (lf 286725) (lf 1080969473886257176) (lf 286725) (lf 286725)) (node (lf 1466535) (lf 1080987070099095636) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 1153051255569743884) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 5704687645) (lf 8486511165991677591580) (lf 5704687645) (lf 5704687645)) (node (lf 9298023808194401697948) (lf 129754385448972) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563297027211302) (lf 122052099571754) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293449)) (node (node (lf 1302679) (lf 900825489865179176) (lf 1302679) (lf 1302679)) (node (lf 647179) (lf 1112516666208354398) (lf 647179) (lf 647179)) (node (lf 139104396091597) (lf 8707863122861712195676) (lf 139104396091597) (lf 139104396091597)) (lf 3293511)) (node (node (lf 2751766537) (lf 136355549380728) (lf 2751766537) (lf 2751766537)) (node (lf 8120868889) (lf 1062971565098647560) (lf 8120868889) (lf 8120868889)) (lf 8389566549) (lf 94568469520412))) (node (node (node (lf 89070240841860) (lf 774706007795548188) (lf 89070240841860) (lf 89070240841860)) (node (lf 12416622761) (lf 1135043461646352504) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 9445624763136495632410) (lf 70925010313297) (lf 70925010313297)) (lf 141304358756543)) (node (node (lf 14429642887) (lf 8264898036627138740254) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 135800692539428) (lf 12953575583) (lf 12953575583)) (node (lf 1621353597059760168) (lf 1062952873400860732) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244315)) (node (node (lf 1843357) (lf 9371900844932887904296) (lf 1843357) (lf 1843357)) (node (lf 7449747535) (lf 140746078388232) (lf 7449747535) (lf 7449747535)) (lf 13503584176538449985582) (lf 3277149)) (node (node (lf 10994736881380318601226) (lf 9150422829054728552500) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14967070875) (lf 90162772344844) (lf 14967070875) (lf 14967070875)) (lf 974951) (lf 131953878130746))) (node (node (node (lf 13355901063) (lf 9150341751067296202780) (lf 13355901063) (lf 13355901063)) (node (lf 138001394393243) (lf 135802974158856) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930430972003) (lf 846766895268331556) (lf 59930430972003) (lf 59930430972003)) (lf 70926889590849)) (node (node (lf 102814874558611) (lf 810742502201393192) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559293) (lf 999902477677985843) (lf 17248559293) (lf 17248559293)) (node (lf 136904835899561) (lf 1153030364848586822) (lf 136904835899561) (lf 136904835899561)) (lf 3457327)) (node (node (lf 10773132748219717271556) (lf 9372062974519473537064) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107619411) (lf 108856349114376) (lf 6107619411) (lf 6107619411)) (lf 9372026984762097385646) (lf 3178861)) (node (node (lf 167130062766120) (lf 9298167921729048674362) (lf 167130062766120) (lf 167130062766120)) (node (lf 12839492372788973043740) (lf 103359462211596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523849851) (lf 6641539518842936737816))) (node (node (node (lf 1433759) (lf 7896017197248293535772) (lf 1433759) (lf 1433759)) (node (lf 11658900734477227950108) (lf 103366105989132) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 130307766132901) (lf 8707854084876131860516) (lf 130307766132901) (lf 130307766132901)) (lf 141303419248833)) (node (node (lf 6241624093) (lf 8412499016312405999656) (lf 6241624093) (lf 6241624093)) (node (lf 125358554316932) (lf 135804450734160) (lf 125358554316932) (lf 125358554316932)) (node (lf 16846266603) (lf 999920069864292432) (lf 16846266603) (lf 16846266603)) (lf 3440955)) (node (node (lf 8412490009117514285188) (lf 1116998272247857216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839151175) (lf 999907975236206600) (lf 5839151175) (lf 5839151175)) (lf 2007219) (lf 3252619)) (node (node (lf 93091568025198314593337380) (lf 9372081002112122585152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9298167940976811278492) (lf 129749620490252) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889492573) (lf 963864888458526744)))) (node (node (node (node (lf 286727) (lf 131954818351128) (lf 286727) (lf 286727)) (node (lf 1368215) (lf 1080989269927690336) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 8781388854094412939290) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345000124)) (node (node (lf 10182981059645284696068) (lf 9371954881531346681884) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4362592315) (lf 1112497969947000858) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 1062970465587003434) (lf 128108608413863) (lf 128108608413863)) (lf 3244301)) (node (node (lf 10671579287) (lf 9150449844055423057960) (lf 10671579287) (lf 10671579287)) (node (lf 1794253) (lf 1071984262045827123) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167116) (lf 8781695135152958406748) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244363)) (node (node (lf 3825541129) (lf 1144050656337707128) (lf 3825541129) (lf 3825541129)) (node (lf 1794139) (lf 1071984262045827080) (lf 1794139) (lf 1794139)) (lf 16712114405) (lf 810740296400142376))) (node (node (node (lf 2483101701) (lf 8412426952121298173980) (lf 2483101701) (lf 2483101701)) (node (lf 16711688377) (lf 12013461516) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 1062934181703188506) (lf 17248821471) (lf 17248821471)) (lf 9445881521099734106302)) (node (node (lf 1677910025) (lf 1008900885134966814) (lf 1677910025) (lf 1677910025)) (node (lf 17114325179) (lf 103366105989162) (lf 17114325179) (lf 17114325179)) (node (lf 136904835916005) (lf 8560289152679581302844) (lf 136904835916005) (lf 136904835916005)) (lf 3440927)) (node (node (lf 15101075609) (lf 1080987067146305576) (lf 15101075609) (lf 15101075609)) (node (lf 14966972615) (lf 990876586591076360) (lf 14966972615) (lf 14966972615)) (lf 140203907735783) (lf 3277151)) (node (node (lf 15839109284) (lf 1080987067951611956) (lf 15839109284) (lf 15839109284)) (node (lf 1810525) (lf 999889283538255884) (lf 1810525) (lf 1810525)) (lf 2023639) (lf 131956428505155))) (node (node (node (lf 1188963496369373188) (lf 864785696924631068) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1548349) (lf 16576544776) (lf 1548349) (lf 1548349)) (node (lf 59930430971941) (lf 8191246171619522560036) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002353)) (node (node (lf 981886983952629915) (lf 954857690277511208) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 680003) (lf 108863664291910) (lf 680003) (lf 680003)) (node (lf 136904835670185) (lf 8781641079862801956934) (lf 136904835670185) (lf 136904835670185)) (lf 3309873)) (node (node (lf 10773348927599102173188) (lf 864790096044884020) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14295916691) (lf 129749620178952) (lf 14295916691) (lf 14295916691)) (lf 141303419363561) (lf 3309933)) (node (node (lf 167130062766120) (lf 1008916280579457088) (lf 167130062766120) (lf 167130062766120)) (node (lf 139103053766869) (lf 1062952873400696844) (lf 139103053766869) (lf 139103053766869)) (lf 17114833147) (lf 8486213926217247342616))) (node (node (node (lf 188435) (lf 9297969746852769595420) (lf 188435) (lf 188435)) (node (lf 103916399665325) (lf 135802974158860) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443613413) (lf 8707863092075386617892) (lf 16443613413) (lf 16443613413)) (lf 9482770504547611443392)) (node (node (lf 121508719730843) (lf 9371729708147047514152) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 135805256138832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1153042459476590672) (lf 1941613) (lf 1941613)) (lf 3309885)) (node (node (lf 3154452519) (lf 16107765932) (lf 3154452519) (lf 3154452519)) (node (lf 1108007568553951430) (lf 120952453726216) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056419) (lf 3449251)) (node (node (lf 846777897163571364) (lf 131955758268502) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690001951) (lf 1044956066809085964) (lf 53332690001951) (lf 53332690001951)) (lf 68726792364093) (lf 1144008873553674264)))) (node (node (node (node (lf 548899) (lf 1080987066072563736) (lf 548899) (lf 548899)) (node (lf 4362543157) (lf 1144046261780856928) (lf 4362543157) (lf 4362543157)) (node (lf 6510338141) (lf 8191201130125690634266) (lf 6510338141) (lf 6510338141)) (lf 2089087)) (node (node (lf 1677910023) (lf 1080990364875931676) (lf 1677910023) (lf 1677910023)) (node (lf 4228341807) (lf 1112516661644951578) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 8191246184813662093372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178773)) (node (node (lf 1302685) (lf 1008916278968844328) (lf 1302685) (lf 1302685)) (node (lf 1925339) (lf 103358119641096) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 8707908159957497610334) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244369)) (node (node (lf 101166412513444) (lf 9150422825756193669166) (lf 101166412513444) (lf 101166412513444)) (node (lf 6376087635) (lf 738675003700232204) (lf 6376087635) (lf 6376087635)) (lf 16980549845) (lf 864783491928686632))) (node (node (node (lf 1351813) (lf 6641584557038233780252) (lf 1351813) (lf 1351813)) (node (lf 9150449853405299277976) (lf 7986053128) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 8560280126788628873242) (lf 15504023779) (lf 15504023779)) (lf 2105473)) (node (node (lf 12349284502) (lf 9150395795362336374814) (lf 12349284502) (lf 12349284502)) (node (lf 1581121) (lf 127555362160682) (lf 1581121) (lf 1581121)) (node (lf 132506789404873) (lf 9445777904215524180028) (lf 132506789404873) (lf 132506789404873)) (lf 3260709)) (node (node (lf 2885984291) (lf 1080989266169593896) (lf 2885984291) (lf 2885984291)) (node (lf 1827023) (lf 846766893925957640) (lf 1827023) (lf 1827023)) (lf 131407411994799) (lf 3391845)) (node (node (lf 3154468903) (lf 1135039059573309492) (lf 3154468903) (lf 3154468903)) (node (lf 68725987057749) (lf 1153011673150554124) (lf 68725987057749) (lf 68725987057749)) (lf 113643749955258445950943288) (lf 774704908015468568))) (node (node (node (lf 106507) (lf 1008900885000749084) (lf 106507) (lf 106507)) (node (lf 33539064504349) (lf 135805256138760) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132963) (lf 990882084149657636) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001)) (node (node (lf 1946378253) (lf 131952939434024) (lf 1946378253) (lf 1946378253)) (node (lf 15369674953) (lf 1044943977214443590) (lf 15369674953) (lf 15369674953)) (node (lf 1925227) (lf 8781650087062056714310) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 125905692565667) (lf 1144013272942362676) (lf 125905692565667) (lf 125905692565667)) (node (lf 981902380739747986) (lf 990895278289027080) (lf 981902380739747986) (lf 981902380739747986)) (lf 140753663541480) (lf 3244399)) (node (node (lf 483379) (lf 9150593972437638709312) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 999907975236206604) (lf 139103322218709) (lf 139103322218709)) (lf 17114816747) (lf 6641584554839210524696))) (node (node (node (lf 10403111059) (lf 900825489059872796) (lf 10403111059) (lf 10403111059)) (node (lf 106115557073053) (lf 16576544780) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074085041039229092) (lf 9445777891021384646692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293443)) (node (node (lf 1288063580369010710) (lf 9150395800859894513704) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1035945575865450695) (lf 135805524607056) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1639378441399517284) (lf 1153043558988234832) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440961)) (node (node (lf 15503532199) (lf 1135023665873649748) (lf 15503532199) (lf 15503532199)) (node (lf 6510272597) (lf 130849266335752) (lf 6510272597) (lf 6510272597)) (lf 1859763) (lf 3391869)) (node (node (lf 1098981675319574692) (lf 1135030264822464608) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105785658228184424664186958) (lf 1044957166320730124) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180253) (lf 8412526029114077249560)))) (node (node (node (node (lf 1335429) (lf 9298185917435860516888) (lf 1335429) (lf 1335429)) (node (lf 8120705081) (lf 1080990369707769956) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 8191246166121964421146) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634616894)) (node (node (lf 14429659287) (lf 1144046257217454108) (lf 14429659287) (lf 14429659287)) (node (lf 8523341871) (lf 1112497970618089508) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 9445624781828193304636) (lf 66527500755045) (lf 66527500755045)) (lf 3293461)) (node (node (lf 1843359) (lf 8265096200508301541416) (lf 1843359) (lf 1843359)) (node (lf 15906611405) (lf 122052099014664) (lf 15906611405) (lf 15906611405)) (lf 69826438291535) (lf 3195219)) (node (node (lf 127555698237604) (lf 1144046258425413678) (lf 127555698237604) (lf 127555698237604)) (node (lf 16846135515) (lf 990876586591076364) (lf 16846135515) (lf 16846135515)) (lf 16443416757) (lf 1116985074618007563))) (node (node (node (lf 4764803079) (lf 8264898035527627112476) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550665770) (lf 135800692178952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 8781695098869074690074) (lf 15504007331) (lf 15504007331)) (lf 70927023808609)) (node (node (lf 50031738740763) (lf 1080987066475216926) (lf 50031738740763) (lf 50031738740763)) (node (lf 11806492703664705601592) (lf 103362079621180) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608430249) (lf 999907975236288582) (lf 128108608430249) (lf 128108608430249)) (lf 3195179)) (node (node (lf 15235063971) (lf 1117024660258488360) (lf 15235063971) (lf 15235063971)) (node (lf 22549241934) (lf 1044925280483049480) (lf 22549241934) (lf 22549241934)) (lf 9372026984762366017742) (lf 3539303)) (node (node (lf 16040452263) (lf 1008916280176803898) (lf 16040452263) (lf 16040452263)) (node (lf 12839492374438441861204) (lf 122052099260428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445854497302812360888) (lf 1080949682676662296))) (node (node (node (lf 147335430619140) (lf 1144008873822109724) (lf 147335430619140) (lf 147335430619140)) (node (lf 68723839311925) (lf 98417296834572) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 1071946878650286116) (lf 130307497681061) (lf 130307497681061)) (lf 141304224686305)) (node (node (lf 51129237069837) (lf 6641611585233067819048) (lf 51129237069837) (lf 51129237069837)) (node (lf 125358554317000) (lf 1153030368271532102) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449960491) (lf 9445777909713082318918) (lf 7449960491) (lf 7449960491)) (lf 3506487)) (node (node (lf 125905424130181) (lf 109964049088576) (lf 125905424130181) (lf 125905424130181)) (node (lf 14832804051) (lf 1071960072789655560) (lf 14832804051) (lf 14832804051)) (lf 2023669) (lf 3482023)) (node (node (lf 1466515) (lf 1135039060378615872) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 1153030364848504844) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026) (lf 8486258962213521129496))) (node (node (node (lf 5704687635) (lf 1008916278163537948) (lf 5704687635) (lf 5704687635)) (node (lf 139100905971869) (lf 127550328561676) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273252903) (lf 990900775847247914) (lf 57731273252903) (lf 57731273252903)) (lf 3178761)) (node (node (lf 10671579287) (lf 8264979106917989695528) (lf 10671579287) (lf 10671579287)) (node (lf 15638012103) (lf 140754065293392) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639781) (lf 1071986461069115472) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)) (node (node (lf 15503581351) (lf 131956429127776) (lf 15503581351) (lf 15503581351)) (node (lf 6510272537) (lf 1062970465587003400) (lf 6510272537) (lf 6510272537)) (lf 8389599349) (lf 3383707)) (node (node (lf 1515687) (lf 136355549610104) (lf 1515687) (lf 1515687)) (node (lf 123710025195735) (lf 1062977062656868364) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653533) (lf 8412553050711841521688))))) (node (node (node (node (node (lf 548869) (lf 9371810764144247308312) (lf 548869) (lf 548869)) (node (lf 1466519) (lf 1144046260975550548) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 7305649328194964455450) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104127525053)) (node (node (lf 10182836931263069306884) (lf 1080987066340999196) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 9298023808194401632412) (lf 130853897093132) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777123) (lf 127550328799274) (lf 131407277777123) (lf 131407277777123)) (lf 3326217)) (node (node (lf 1564831) (lf 7822284270745919422504) (lf 1564831) (lf 1564831)) (node (lf 876635) (lf 1062971565098647603) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 8781650099156684619868) (lf 139104396091565) (lf 139104396091565)) (lf 3342663)) (node (node (lf 7046766629) (lf 138554572636284) (lf 7046766629) (lf 7046766629)) (node (lf 8120967193) (lf 1071978764487606280) (lf 8120967193) (lf 8120967193)) (lf 8389566517) (lf 131951864864796))) (node (node (node (lf 1089541) (lf 6641539521041959993372) (lf 1089541) (lf 1089541)) (node (lf 12416622745) (lf 1144050660901109880) (lf 12416622745) (lf 12416622745)) (node (lf 8657838161) (lf 990876586591518746) (lf 8657838161) (lf 8657838161)) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 9150341752166807830558) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 1044933530847346724) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598311464) (lf 1071960072789819452) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3277083)) (node (node (lf 15101075613) (lf 8265105207707556298792) (lf 15101075613) (lf 15101075613)) (node (lf 6375989319) (lf 738675003700232200) (lf 6375989319) (lf 6375989319)) (lf 13503584176538181550126) (lf 3293533)) (node (node (lf 10994736881380117200906) (lf 8265006135112823734324) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569883) (lf 891802890870751244) (lf 14698569883) (lf 14698569883)) (lf 2040055) (lf 131954280783936))) (node (node (node (lf 13356032135) (lf 9297915703657241051164) (lf 13356032135) (lf 13356032135)) (node (lf 855787295844221082) (lf 5369126920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731139264549) (lf 8191201135623248773156) (lf 57731139264549) (lf 57731139264549)) (lf 70926889394241)) (node (node (lf 120409073885339) (lf 837764099965665320) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248559289) (lf 999902479355985980) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803273) (lf 8191345269503022563398) (lf 136905372803273) (lf 136905372803273)) (lf 3178801)) (node (node (lf 10773348927599102173218) (lf 9372080988917983051816) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 102157552558725185994768402) (lf 5369053192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9372022478413690945710) (lf 3195245)) (node (node (lf 167130062766120) (lf 9150611983537613340730) (lf 167130062766120) (lf 167130062766120)) (node (lf 12839492374438441811996) (lf 990895278289027084) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389615707) (lf 6862900447727854010392))) (node (node (node (lf 1695919) (lf 8264952078723155656732) (lf 1695919) (lf 1695919)) (node (lf 11658900736126696718364) (lf 108856349188108) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443580645) (lf 8781641061171104284708) (lf 16443580645) (lf 16443580645)) (lf 9482770506747171700960)) (node (node (lf 51131384569869) (lf 8486285992607378423848) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 122057803939920) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 1044956066809086032) (lf 16040943843) (lf 16040943843)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 1135012670757371968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376054855) (lf 1062958370958917640) (lf 6376054855) (lf 6376054855)) (lf 2056439) (lf 3375481)) (node (node (lf 103916265447589) (lf 131955624050772) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298154428528259072156) (lf 130849266335756) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889492541) (lf 1008900884732313624)))) (node (node (node (node (lf 548871) (lf 1117002668952191000) (lf 548871) (lf 548871)) (node (lf 2023591) (lf 1080990369439334496) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 84667764391962) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513899808129212)) (node (node (lf 10182981059645553131524) (lf 8486529180390187106332) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4362592303) (lf 98416626106394) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 1062971565098647594) (lf 131407143526599) (lf 131407143526599)) (lf 3260685)) (node (node (lf 12819095707) (lf 9298023796645367906344) (lf 12819095707) (lf 12819095707)) (node (lf 1925325) (lf 84664140267528) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167084) (lf 9445777921807710224476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342667)) (node (node (lf 7046766601) (lf 1144052855360962684) (lf 7046766601) (lf 7046766601)) (node (lf 6376104027) (lf 1071986461069115400) (lf 6376104027) (lf 6376104027)) (lf 16712114389) (lf 837761893560287243))) (node (node (node (lf 106501) (lf 9150296715071022415900) (lf 106501) (lf 106501)) (node (lf 12416524441) (lf 98417297514532) (lf 12416524441) (lf 12416524441)) (node (lf 17248821469) (lf 1071941381092147226) (lf 17248821469) (lf 17248821469)) (lf 9445881521099733975230)) (node (node (lf 204809) (lf 6862999530218191224862) (lf 204809) (lf 204809)) (node (lf 12819226783) (lf 135802974158890) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659657) (lf 8707863105269526151228) (lf 128108608659657) (lf 128108608659657)) (lf 3490079)) (node (node (lf 1843393) (lf 9150593959243499175976) (lf 1843393) (lf 1843393)) (node (lf 16040714439) (lf 999883785980035080) (lf 16040714439) (lf 16040714439)) (lf 132507192058031) (lf 3318163)) (node (node (lf 15839232173) (lf 9298167918430513791028) (lf 15839232173) (lf 15839232173)) (node (lf 68725987057755) (lf 1044925280483049484) (lf 68725987057755) (lf 68725987057755)) (lf 2039929) (lf 139654083887171))) (node (node (node (lf 1188972292462395396) (lf 109962706780188) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35738222026805) (lf 120958292295688) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328477483045) (lf 8707755005684329529380) (lf 64328477483045) (lf 64328477483045)) (lf 141304358969585)) (node (node (lf 981886983818403986) (lf 963864889532268584) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 811075) (lf 135802974240838) (lf 811075) (lf 811075)) (node (lf 9150666052579048063176) (lf 9445723866517553774662) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326257)) (node (node (lf 95119098552483) (lf 131953476337716) (lf 95119098552483) (lf 95119098552483)) (node (lf 14698602707) (lf 130849266024456) (lf 14698602707) (lf 14698602707)) (lf 141303419347177) (lf 3342701)) (node (node (lf 20401618984) (lf 1135017070146060352) (lf 20401618984) (lf 20401618984)) (node (lf 121510733455517) (lf 1153024867290284044) (lf 121510733455517) (lf 121510733455517)) (lf 16980599019) (lf 9150296712871999160344))) (node (node (node (lf 221203) (lf 9371756723147742019612) (lf 221203) (lf 221203)) (node (lf 139100906021037) (lf 5369126924) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 8781650068370359042084) (lf 134706081079461) (lf 134706081079461)) (lf 9482761497348356702400)) (node (node (lf 14832607389) (lf 6862999535715749363752) (lf 14832607389) (lf 14832607389)) (node (lf 127008023060679) (lf 129749620490291) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517284) (lf 1044957166320730192) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935)) (node (node (lf 6912548903) (lf 963886880033259604) (lf 6912548903) (lf 6912548903)) (node (lf 1108007568553951382) (lf 122052099571720) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056403) (lf 3187075)) (node (node (lf 9002857885867424759972) (lf 1117010368754810966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 1062970465587003404) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658288700) (lf 6862972505321892069400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298167903037351002136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120639541) (lf 9298276029010826690656) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051153) (lf 8560136011600552755226) (lf 53332690051153) (lf 53332690051153)) (lf 70927023726687)) (node (node (lf 5838675991) (lf 9150620974244193681436) (lf 5838675991) (lf 5838675991)) (node (lf 4228341791) (lf 98417296883748) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 8560181066288524214332) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195157)) (node (node (lf 12953313437) (lf 131954818482216) (lf 12953313437) (lf 12953313437)) (node (lf 128657491869900) (lf 108856348868616) (lf 128657491869900) (lf 128657491869900)) (node (lf 9298240007367613317292) (lf 8781695136252470034526) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260753)) (node (node (lf 1044936279962468516) (lf 1080969475362652206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6376087579) (lf 846761396367736844) (lf 6376087579) (lf 6376087579)) (lf 16980549813) (lf 954855485616971816))) (node (node (node (lf 1105927) (lf 6862945485923151052828) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 16575987720) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 8781641055673546145818) (lf 15772459235) (lf 15772459235)) (lf 70927023841401)) (node (node (lf 1269787) (lf 9297969747952281223198) (lf 1269787) (lf 1269787)) (node (lf 4362592317) (lf 130853897093162) (lf 4362592317) (lf 4362592317)) (node (lf 132506789404841) (lf 8781713131959281877052) (lf 132506789404841) (lf 132506789404841)) (lf 3309861)) (node (node (lf 2886000675) (lf 9298185926231953539112) (lf 2886000675) (lf 2886000675)) (node (lf 1958095) (lf 90165322481672) (lf 1958095) (lf 1958095)) (lf 140203773485231) (lf 3424613)) (node (node (lf 4228243499) (lf 1144046258828066868) (lf 4228243499) (lf 4228243499)) (node (lf 53332555767837) (lf 108856349114380) (lf 53332555767837) (lf 53332555767837)) (lf 136905641238713) (lf 6862891440528599253016))) (node (node (node (lf 221195) (lf 131952939335708) (lf 221195) (lf 221195)) (node (lf 68723570860085) (lf 129754385448968) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241507) (lf 999889283538616356) (lf 15638241507) (lf 15638241507)) (lf 141304358772929)) (node (node (lf 4093878299) (lf 1116987276863143976) (lf 4093878299) (lf 4093878299)) (node (lf 14295834757) (lf 1062958375723958342) (lf 14295834757) (lf 14295834757)) (node (lf 7449976939) (lf 9445732873716808532038) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 99517413531813) (lf 864793394579767354) (lf 99517413531813) (lf 99517413531813)) (node (lf 1744981) (lf 999902477677985800) (lf 1744981) (lf 1744981)) (lf 140753663525096) (lf 3285391)) (node (node (lf 1482931) (lf 9298167925027583557696) (lf 1482931) (lf 1482931)) (node (lf 123709890928797) (lf 1044943972181000204) (lf 123709890928797) (lf 123709890928797)) (lf 17114816731) (lf 6862945483724127797272))) (node (node (node (lf 14161240211) (lf 8265006121918684200988) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472877) (lf 122052099334156) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 9445795905419894161444) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 9297969753449839362088) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 963883583378350214) (lf 130853897093200) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 200119438647396) (lf 1062977062656868432) (lf 200119438647396) (lf 200119438647396)) (lf 3473729)) (node (node (lf 11745419427) (lf 1144030865128407124) (lf 11745419427) (lf 11745419427)) (node (lf 8120885333) (lf 140746078945288) (lf 8120885333) (lf 8120885333)) (lf 1728691) (lf 3416479)) (node (node (lf 93696104730989123072213014) (lf 1144037464077221984) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 1062971565098647564) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180221) (lf 8486313005409049673752)))) (node (node (node (node (lf 1204359) (lf 9150620972045170425880) (lf 1204359) (lf 1204359)) (node (lf 8120639529) (lf 1117024664285020260) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 8560181047596826542106) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985951)) (node (node (lf 10671546515) (lf 9298275991627431346204) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 90165322604580) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 990895278289190972) (lf 57731273498665) (lf 57731273498665)) (lf 3326229)) (node (node (lf 1286297) (lf 8486457129393218813992) (lf 1286297) (lf 1286297)) (node (lf 1695823) (lf 127550328242184) (lf 1695823) (lf 1695823)) (lf 13503584176538450182222) (lf 3227993)) (node (node (lf 58827831894059) (lf 900822192135553076) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832853147) (lf 999883785980035084) (lf 14832853147) (lf 14832853147)) (lf 9298276040562678857908) (lf 1116985074618228776))) (node (node (node (lf 1237127) (lf 8412471988117571960860) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 12012830728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 9445777885523826507802) (lf 15772442787) (lf 15772442787)) (lf 70927023808577)) (node (node (lf 85232590831888008332066826) (lf 9150620975343705309214) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575613) (lf 135802303152188) (lf 12953575613) (lf 12953575613)) (node (lf 136905372803301) (lf 1044943972181082182) (lf 136905372803301) (lf 136905372803301)) (lf 3244331)) (node (node (lf 1017911383462019235) (lf 1135039058768003112) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 184724396580942) (lf 1062939679260966920) (lf 184724396580942) (lf 184724396580942)) (lf 9372026984762366017710) (lf 3211625)) (node (node (lf 16040583343) (lf 1117002671233892410) (lf 16040583343) (lf 16040583343)) (node (lf 12839366271999406669852) (lf 127550328487948) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315284664) (lf 9150287705672744402968))) (node (node (node (lf 147336437276682) (lf 1080959578549895196) (lf 147336437276682) (lf 147336437276682)) (node (lf 68723839311901) (lf 135800692178956) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789605) (lf 1153011673150914596) (lf 15369789605) (lf 15369789605)) (lf 141304224686273)) (node (node (lf 51131384569883) (lf 6862972514117985091624) (lf 51131384569883) (lf 51131384569883)) (node (lf 116561924391044) (lf 120952453726259) (lf 116561924391044) (lf 116561924391044)) (node (lf 8255266859) (lf 8781713137456840015942) (lf 8255266859) (lf 8255266859)) (lf 3522871)) (node (node (lf 99517413499013) (lf 954868685662224448) (lf 99517413499013) (lf 99517413499013)) (node (lf 16443482325) (lf 1153024867290284040) (lf 16443482325) (lf 16443482325)) (lf 2056437) (lf 3359091)) (node (node (lf 1482805) (lf 1144046259633373248) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 120952453726220) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2072701) (lf 1080956279746527256))) (node (node (node (lf 3557007385) (lf 1135017067730141212) (lf 3557007385) (lf 3557007385)) (node (lf 139100905906333) (lf 127555362160652) (lf 139100905906333) (lf 139100905906333)) (node (lf 108203214782563847118798886) (lf 999907975236206634) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 1302683) (lf 9150422822457658785832) (lf 1302683) (lf 1302683)) (node (lf 15570903238) (lf 999920069864292403) (lf 15570903238) (lf 15570903238)) (node (lf 139104127639725) (lf 1153051255569743952) (lf 139104127639725) (lf 139104127639725)) (lf 3162439)) (node (node (lf 1384489) (lf 1117015864433901664) (lf 1384489) (lf 1384489)) (node (lf 8120885273) (lf 1071977664975962120) (lf 8120885273) (lf 8120885273)) (lf 8121131109) (lf 3408255)) (node (node (lf 1515671) (lf 138554572865660) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 1071984262045827084) (lf 140202833862871) (lf 140202833862871)) (lf 141304224653501) (lf 8486340027006813945880))))))
set_option maxRecDepth 524288 in
private def p25589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b47034e278816387e1d083718b5a0dc2703c325063e381c70f87710c4219fc206840b061a0c541d285ad1c4e2f64610802900ba1a4439786c119b338a40348543006e1534027818f19b138a61828303036638746404e27863e0c0c18084f31c2a1d143a58bd317321dbc3ab80df0d761c941e283571c4e01a42a18547003201042a68d9105c9389e1828303036638745db4e25863e387c7108e171c47334c70a8bd49c43338470a8bdc9c3f337c70a8bda9c3b08e40d24e1b8732103270ccb6516d22dac70bc3990c4210a42064e138606384c27987470ee21c4c7074e15805237f2709cc990576326418f8bd91c0e1dc436481cb039e06cc0bf8069003e00640108b670052061402e8c4f0d221cbc3768e1101a6039c06d8ccb0c263082708c26703be06bc0b04e0f884e0d0a706c6930dde1c6c1a14e0b993a188464d4e09860613cc6694e078d161d1c18184f316ce2f64702c02900b9380e1a181cf1c0337ac38c4dfd860637da6b0c5ad0b521042689c2050aea125202dc05b0d121a2c3b787710d4219fc05f800b009d025604a84211bfa3584192830b0086042403481b3084e0c641858d1317e62e046f88d551a1d16de2db85789bfb10846fe4dff83be059a6fecd6106420c642138cce9bf300a40274d61812a3584210831906420c94209830d061637f466646a78eae1a9a6b0c0951bfe0c94209830d06163584084840d0c4a108418c830b008601a40d98b7f1aaa37e46864d6186160c342098dfc8133030406180991ac203ea6ffc319012a0c94209830d061610846fe8bf08bf7188420645f38be617ec2bc4dfd8c4204242064dfb830e355a6fcc2fd05f205f40e04db98e8a1d343b7872f0d421a446dc4df78e86017204ac31b012937d62f680e71be713cc694805e8e4f377c39342c185820b1c1084d8b83ba076c01247439a5213ca04ac32306320254059c42117d5025619183191bea0c2c6fc8df7008637c46f98029031e0c841918325060610846828aff160201746aa86910d161cbc3b8874d0d9a1d0c33f84f1039e013c0298445051e025401d80b3070e07dc25386df1b1612126fcc321064610846634df786460c942108d069beb10845bc4d55805235526f9c4211a0537c624582fd05f137be33785330cd137b601481b31aab063c6aa4deb8e5e1b326f4c1090811379e38d872906760c041df4d099bce37a420d84211a1137a66f38ced082a33d26f3c41d084e108c6724de5820a041c1084de382de05626f0c02f00c234a42784ddf8e5e1d32207c03505c5102e2078311081537762988529062d376e050836e9b1f16a41568d8e8c5f16a43174dd983ae089c0f8424783b2091a6ebc0ef06c1375609a8d269ba71dbc33e4dd188560f926e7c05d0d161dc433f804c8e1f1c3c1844dcd80ba372e19d8dc98d261bbc38d42478556091a2dfc5a70b7d1b162d386c49b8f0174346804f1b3f1d9434045c38b4e170a3bdcd9f0ef537163b887469a6b169c69a4dc3846634d211fc1d5047d37063788dbf8efa1dea6dec5a7046216f26ddc06f017d36e602d8003017d36de05f8d2b0d111b1626686c49b6b028c6d9c34906e136c6395876f0e211bee37d86fd0ef11b4e3b686d28dc31df4370449782ea125a6d7c4550af136b62d384c50b79368e0ea82970172168411080931b4536ae2b7860c9b530ac42a04d958b2636526d3c22b1b4b0a9c1644da381ee35860fb8d610d592e760728b9c9b4316a42e6862a9b3f1df43b34d9d83b217641254d9b8dea1dae3b6876a83eb075c0fa4d998982155a6cbc5cd0c153656280860a9b271b443b4475d8b2e183233cc6790df51cee3ae873a8ebf169c2c68d9103fa16f233dc67b0ebe156a6c8c435092d1b463bb86d09b1f176431746d58cf61b540fb4d8d8ae208426c5c6790e7936262cd81f283df075c0f741f383ae07ca6c3c0ef0c1508f60ea823c9b0b136c2794d838b9a18b26c0c22f1af935fe3f583810fc535f604e80b48d371d5c34d4613873e032a0f6c1d703d9183e309855f0c1d35ee41c88f104aa23ea6bcc21d042e23c26bbc5ad013a0d241b74d5d8b4e16346ae4d7583b2091a6b7c5a71add34be0fb8d2f0de1246e2d3891a9ae716ac0bc843d092935c62af856f06c135be118858f0b8135b64ed8a250c76289a6b5c9610c7e260a6b4c22f033519de33b87429acf08ac0cd8d6584120b226b1c22d0b8524a649785a70fb624a44974d618eda1b626afc5a70d8b08c42e1419d8eba1b120ccc19903fa06726aec2310b8124a611985c2923708cc2e04375923624a449783751241246e48d892706ee247248dc37b0702246a6adc17d086a12526acc58d0b75355e0188d5580ba354e0e48d518d161dc436441a380b2068a6a7c76f0d7535363478d4b8eae1c926a4c34b0af1351e2c985789a8b00b40c5804e9a8719dc3604d4189c20c5a35bc72f0d6d34fe1d085788d7b1dc435e4d3d874a0c5a693c0311a4e017602a805c9a77061469cc03d009d34de26e81b9034534d62c585be9a671dbc37f4d3189b613c2697c77d0da934b635d876f0d1134ae3b786a09a531d3439786909a4f0524692c68d0d671d943594d23889a13c22c2c3b50b0a17ba0aec33700d105460a8815d004934860be84989a3f288c24f893c9a3b05d424a447f813a0dba0acc43308fd053e0a781590049) (q (ReplayFast.packedGroup 6 0xc843a6831f060a0adc5788af519d22f9402f86910e5e1b3437681cb039e06cc0bf818500d2316c00c8021008200fc70885e919fe0b0470e42b796a2026405483210e9a0c7c18182b706420c7c18283030602179c2f68bdf19da017c70c86910d120e94397876f184e394436086a10186320c00881a681530c843a68327063e0c140548be115ce2ba46788e1500be177c2f3869119ea1cbc21786cd0396073c0d9818f00d233bc020803f0a9a0b0433586231ca902a6190874d063e0c1421583991c2e35840548af117ca017c348872f0d9a1bb40e581cf036605fc0c2806918b600640108e4f1c2102a6190831f060602a415bce1509e61d1c3a587710eae1b2437581cb039e06cc0bf818500d238845d440a986420c7c2ef85e715f638c204ccb5106421d3418283030152026458c8b6d1bea2dca04ccb510e9a0c840548327060a0c0c3988b510e9a0c8418f80a9056e0ae415d82b5064e0c141808e1d0b262bbc5798be519fe00a470c805f074a1a243458c2d0ede1dc470586a10cfe02640c18d388b272d44190831f06060c0427987470e961dc43ab867f0e7e1c9470a8bdf078a0d5c5f4842d0c42386418683a31c2618442c9858b0cda15345f1818f1a72009c1724e138cd619a42a685af17c6063c69c84a9004e384a70ec321060a177c72e85ed17ca33fc014842d0c42017c335868b0a9a1dc470e8cf69cbb0c841828bdf19da00a4216862100be19ac345854d0ee2339c70ec67f1cb102a615d832706420c7c0548b6f1c2e2dda054c2bb056a0c9c19083051cba2f846788cf51c2a00a4217805f0bbe094c344868d0ede1d9435086991c3a30a4075839f07c6184c098835700d602a40444e1d860a0c0470e4e5d85760c8418f842b0732385c6b08cff17d22bec70a8e4f8bbe38c23a6c32906422f9c070830306420ca467e8be7063e0c9c679810916ea00a402e86910e5e1d3427884430d1a1d9434c86890ede1a843668e15060a37d46758e5d0396073c0d9817f030a01a47278c5c9cbb0c9c194832119e610ac1828301056a094c12e8e1d185e03ac309813100d602a40434e5b8a9a328a72cc18f1a711d863b0855a9caf2cac11c8b469ca3309c11c8c828e6333945f08df519e11abe39886ae9c1708e46444e0786b60efa649c7210e2530763a387710e252d4660e8c991c0e394464985e5193a32441918c95085a30746488bc3064a0c8c64a8c991c0e394464985e51c16327464d85df063e042470c831516a200a402e86910d161cbc3b886cd0cfe394c2a68c97031e355402781b3006e0572729c66b1c66150a728cc1d19222f0c1918c95064a326c7288c9d16a200a402e86930dde1c6c7074e31863238c2728c399063e3862723c0891c8b19fc34bc7710d2d1a063b2868100a5390e01b804e9c6338c41ef4e4186be0d746104e3186be0d7463f4db58b5a36d2717c02f00562c5a714c7650d31387603780c29c1305cc0e04dd1831e36ce05780538056014a124c1d9049133661cc8dd098ff308418b4c258b5a36ca610c4e909ce15e260ece07063e0c141818c1d184a31fc19283231c5e38247218e290212188470c8315074a3904014805d0d221a2c39787710d8219fc70e8df519b2308270ec31f183638740348543006e15347238cc89c3b06cc70e8c7c9c530c141818e449c3304242fd4e098bce17a46654c7f998217b465d4c2597b217b45e94c1d9c0e0c646128c1d19822f442f38cc5085e0c7c1818c7f073e306406d8e090d221a24345872f0ede1dc43a686cd0d821a8433f84f11ca6110c70c80f31b7538662178acd159e01a45b08019006e010401f802905ca0b041e78e29026131fe2ef830506020f941ef80d301d60d5c7284c1d860a0c8c5ea8cd30bce335c2178e19073e38c460e805f0d121dbc3508305060201bc63f80c29c33177c182830107ca0f7c06980eb06ae017c70c8c1c984b177c1828301073210ac1f283df01a603ac1ab8c2517a239467288c18984b0c941828301184a179c5ec8c211ca3017c70cc02f00de1a24346876f0eca1a8434c8e56984b0c7c084839907d60c141808e511c32017c01486890d1a1dbc3b286a10d32396c70b8e591849396e1828301184639660378e578186095c0474e55858208442dc866e9ca70c1418181b3039631ec12981a49c9f00640108e4e9ca32f742fd8bda9c9f06bc0b24e4d9c96330c1958cbc9c970c941918cd49b2f0e6470b8d970819392621183bc9c8f063c02745fb885a17ea722ccd31bea331a721c30506062f746708df5199d39061828303162e2d9c6fa8b629c7f06bc42b4e3d8b2a15e26e9c5d304911ba636487710dd11aee6e986ba9c7710641e14e3984560b226dcc305060236e270ec3050606387271bcd4f0e8938d61ad83c49c632f5406d8c1c9c0f381c7184e3383660ad40e54e3199822f4470a8b609c5f0c141818cdf17b637d46664e2d8eae1baa715c6ef0d2538a6054804c9c130c1406d805e9c0f381c0798323021203fc64a8e09183a1d143b786a1060a0c0463f80d7018131fe11c8c7e9b770c141808dba9c4b1b240e54e238d761dbc36347218ee21c82710c01900423842709c44305c9381e7038c9916a238545e14e07864a384c191831f060a0c0c7038b671c322d8c6fa8b169c0f0c8c7108e071c4538867098e209c0f0c941918e131c4a) (ReplayFast.packedGroup 6 0x1e9622c86fb890e110205ec0bd07e703fc69b8c10817b02f47028b52817b02f42158ca1085e104c3e18ca500aa1a443448d431a660fcc37d815d036631e426d81a5034608dc00a86db071a0e5c0668c108df700dc0218c911c160baa1f9c689194232a46528055157e329c2a984d70c2e1bec6088613073e03346c18d8f0f5e230450583f30db51bee34487091c560e5c38783f90f0e1ebc05c8d8f0f4902f66dd87c3194a1a443448e2b1a861bec65380bd0c260e7c066801f046e05740d98c7909b6069205ecd33194a01546088ddb036606fc63c8d75017a136c0d281a3017600543874ddb98220cdc652805502ba00dc0218c910596376c650839715ea1c3a6edc3990ef91bee3488ddf075a135c27984f10b06376c2338deb039607242928293043218ec2e282bd0df617ba6edc1b918f1374e198804300d1370e39f8dbb805e01723c2c5d9055a092205ecca500aa31e40d784db0f0a212c41280bd0db536de2158399066610326d6c48b05f1369e02187348f873294069802f00c21a443e183030ee21a2469580eb182236ec0798099063e350c6f58b53008601a40d981c902fe06146228d97888631e40d781a302662b0601a8164915b0b2c36d47c381a6329401780610d1a38a43488d431bd638ac0758c1100de01545a98ac119220cc40218d3700d206cc092811f18f206bc0e484db1c26068c0bf8185034a110c00a8c450e1e007405e81df115a1f0c1c1808e9a6f03cc084876f072e3282560cb5318f200bc02a803d01a6018434480eb18220b2c6998e2b09b61c3c1c683971942042421583350efb10243bbc36305d51dd61998d968ee301546f0476f805e36da3b6c321067902a619b80a88bf70ccc2fd4765866e38623b1c5a51bc5068602c81a0834f01640d341598b4a0562240c5a50901120e2d28482890b169424241a580b206922dac0591a6d16862d085b48c3b168c30e461b8b46186a120c1d50481030e02b80c28183015c06042e985960ba2176c2cb05d91d8624e89fc817f015c05f41e583a60792175c2cb05d5017e02a805e80c30154030475183b2374a3a0cac10e6f0c847254735865e37c237ec3331c2d1b9e37e86e68daf1db436b46ef8eda1cda361c6ef0d851ae637786b88d3f1bbc34f43478ee20d1a36ec7710db9005e3b880168d631dc4358472f8eee1d82395c7770ee91c7e3bb87348dc71ddc37146ab8efa1aaa376c72f0dd91c763b287408e1b1d9438f47038eca1c0a36dc76f0db519c63b786708e171dbc3a847098ede1caa2adc7630ab50d1e38e834686131c3418446dd8e160c2236dc709061107de36e81f68db31b6c0fb46d78db207da339c6d703ed005e33980168ceb19d400b46718ce2005a6c8c5a71b85125e2d584969b070d446ed4d798b52360a6b1c2311b591d7e256875e9abb16ac6c84d5b8caa369a10fc21f1af135662d38d589a43169c6b14d1d8b56356a315c5a90c55092e0ec824a8c6716a4319462d8b5218b22e0c5a70b8116f62d385bc8b77169c2dd46318b5218c203cc1dd00f107c60eb81f09a2716ac69044998b561262249c5ab09251d5e2d58d1c892b16ac24a413f83b604fa23fc5ad08fd0db62d6836c86df16b41b743738b5a0dca2b5c56b1a2513162628d5c8e5b1d5c3964db780aa03540378db700c1388601a831906be11cc1724aef865e0c5a3acc39d15dd1a663b286990111119e397875888af115c23385789c3b0c6417f82e09c27015426d8de09c23185c2924e0b86c60d9c6508de9866a0e642158de895eb136c63c46ff8dfe1dbc33e8af49beb135c2924df380562bd25a8c0af0e360134343c6ef0d0d1a4e34986ef0e360cf2345c68b0ee219fc57ac0af00992bce2f683c282d700f46fc41638326084200ec16b003a058a086c10d04212bbe1cd8578958700340254ac19c9a0c9c1948cf28d53350c35446df83ee1bf436f46a38ee21a8a0e2c17f0389261e0d7816a8e9b063c02947478cfe1cfe3b8868a8e632b04561821082b7056c0cc4725805634e2375c03505c11b3e0148e588d9b175c31746c18bda13ca350c029031e188e02e85939aa2073a02dc02900b50c161ad8088858307ec0e042b99aa2072a15bc60f035e261a054c623037e150a04ccb510642026465282b7178a0c845a98e150bbe02a40718c9e856f2d441908099194a2f14190831f064e32845a9803d0652329c18280291c2a017c2ef86910d161cbc3b886cd0cfe0adc64f85e5195210b43108e19009e0c540c78e5b1ca50ade2ef80a986420c7c1938ca10652329c55f8abb08560e64718409996a20c9c190809901e6042407f8c2917c2036c182830100be1a243b786a1018208e4642409996a21d3419383210132097c05480e11631097e07080e517bd02a6054825f01c22f8212fc2b9063e0e6470b82b704bd0ae60708be4856f0c7c18185e709e638543a782b70dde1b3a15bc0d3039606cc034801f0196035c5cd425f81c22fa2054c31f057602a458c8b6f16ee039c70b8b6c8153097c15d831f056e02a415c8e1501ce33a215ccbdf17d2037c70c83a517350ade5f08e1519e102a618f8e1717d2385467f409996a20c843a68327060a0c0c04c8b1916de2dcc0548df516d902a618f83050606385c5bb85e71be5026604c8b5106420c9c05482b719ca2f8467885ed1c290ade5a880990152))) (q (ReplayFast.packedGroup 6 0x3c1c389833a9e1f13942718f0d86be0d742bc4f07807a1a243468d331b3e3c1a785c135002d2d460158b509e1302bc0444f07809a0df41754f058db61c42781c4db089a13c477c86b98d721d3a780c71106713bfe0168d390eda1c6e343871a9dfb18842054efb8bfa0f7a70ec4711c393be609a81489def1c0c38a4ef5866a1022779c4db1de313c460e876c9a5313c4694805c9ddf00a4776c76d1b93372402e4eeb87261b72728c1091ca1370e19e8dc30e253ba635d80529d530ca47544ee787460e847684439887205dc09f4ee589b61b6a184c70306113b8e26d86dc9dc30cbc63f4edf89b6068a76ec01103453b6e10b85a09db308340e045d98bb2022276bc3e507c216542e785788bb3002c02642ad8bb20ab43164ed586920d82769c3a9074e3b4622d846d0af13b3e235816682f305e421e813e9d9b135c2784ecb86561b6a764c69f0e513b1e09985b49d8b06f40df82109d870d441b84ec1838623426dccdb919213afe00580889d7b0cd418b4ebb8e7e0fca2adc23f0dce156a75cc03f0082084275bc035061a0ea41d3847305c9376e1948dda821b043c0864eb599220c5a759c02102cd3ac602382109d5f01bc0444ead89c21e9269cc18b1a7136b61978dac8ceb350c33a4eab80fe02fa752c4e115dd1a9671486a49d4304d40d04ca78b223a8264fc367193d27ae1b3847b13d5328e21783e4994311dc17d4c9f865211ec1744c9189ca31e62718578978b0c747524b538b3a07ba55fc59b03e92aee39f8e168dff0d9c1754073978a01cc5a98ca119461bfc64f8abb19220cc40218abe988b015426e8e051c561c3a55fc2f90916329c74e8c4501c639d463c4abb8dfe327c0398e9d188a061470b868d1b3e05aa37fc07315762afc37f833100860be4244831d08c60b741ae835f1d071d642bc84e51d4d1bfe37f8c909d030cdc2a484e108ca3a0a37fc0731d02329c37f84e1066e3a9a754c4dd0db93a9e18d83169d4b144428a85fd0aa93a7618d8e9c9a6f138419785491a6d3a8e09e848908813a8611485be9d3f008c0b24e9d88e21baa74dc1851cff39fc0b54e99845207c2650cca105fa328a741c0c11d05137e26f81a49d2f06143a3ce050e8e37e274ac73f00b9328e6518bc516a63a4e0c78e919cc23812747c0d500c13a3607f806889fb0c6c22d846d05aa1d641f384fd062d3a2e1d385789d1300a40c78dc6994332845e24e83863a14343018759062d32865a98c91007a00a47418c45030a371a37fc6ff07320c9c6504e8785521d42742ce7f0d9d3a0e039831b15762afc238803505ca0bfc7418ca709c20cdc2a480c1062e143471ec34b1c793a0e5a98c911d030ca437f8c9f1c1700f4345c02901c61a2a37fc03d0052382c37f82ea9cff1d1c7024e7d8e7e381273dc00d05d939e618e8e778bfa143273ac031026a0184696cd2d0b6939ce39f805e8ce301bc3388e6e80a3061405780509ce308942ce81f09c7b174471e4e6f8d120182736c03508e20b92735c1df011d39a608a80689ccf0ab42ec86329b5f11846d7473b886a125236cc73b0db139960d981c89cc70184730c68d1cbf367c6d94e5d86920dba345c68b00c1396e27085490a21394619a840c95730e3c55c4e199c5601826f8c31b08da14542ca82e49bc716543064db986ba0b926cbcd330cf901ce0398bc4831b15342fd86210319101e31084069a7b01bc06c80be89eb177c27a4ca58bca13da608c13503452bd624582f4957b01ec0a24ab9882a0efa3d2c3331a791df62f284f2847700540d1418d862a14f2060c13d0f4902f6397873880e702f464f8ca5031a0c04181877d01e603fc60880dd1b7213cc2f2805f01fe304407986910d12350c69580bf0182004403981af01fe304455c8abd18f2045408c811b034608ec3da884d036a22b610d8d2e8f871bd415e477d994a063418f8b530132010c03481b31c0a1a446f581c9030a31140bf83031bbe13c46a18d96831b02f464f818d01e603fc60880dd0efa1a2402f477d817a327c06e8ca500aa2bd46f1418d817a327c70b8ca5017a327c02a86910d12377c0c68ca716a61df457a84f30db6179470c8ca88efb0b2c648804302ba1cd40d98d55194506363488d431bbe1a2402a84d709e613c42f285e30bd622b45a9818d036601a43be80dd0f85063634884671bd614942918d550392072c219818d030a0a4c15e86f50dde114a3becc1100aa1a244568d33003e00dc0218c9105961b6c1c6838f01963284092877c915b0cd41988ca119220e3c45647c395722af41c98df11bc61b6c14b801505961f0c64881a31c9f0cc402181b300d104ee09d802488e7117c23985789c9b0e942fd4d2f9a5e0af2256c58d095a10d423a46798cf2156a725c6210cd538661c6838f0bf632826f1cd2b0726378c05f4e1781c6017a709c6d70f0137c669583930186378e00986da9bc301bc0614ddb88f60bb2382c2ed0a46119c38247c39a560e4c36d82cf00260b34061855b0dce08f21f9c02900c102f61f980bd063e0c0c6528b530132385470280430bbe1a440348ddf1bd606cc27881cb1aaa072422182b5194605fc0c28c450f8610ac650832b0e6a329a3e1c0bd063e010c03487c315762afc0988ddb19420cac65381bf037a122c0d782fb003a027411382109bb70c6466c4d3789161502460c3970edd) (q (ReplayFast.packedGroup 6 0x63209dc2170275042e216810a868f0b341a34feb85263faa7edc2991fb5202e197880a9f0710bc7c14f4985323d22726c1031c991d8e24f87629b070cd408982b100d1156611385588183139c0604d638b5a360a2c6c58d1ac507ae2bc81eb02d13f4618e8fd0a0330e7c07583e4a02f0e3c1fb4db19b620fe26d4cda90a7940561cc842b07c1404e235840ea0230e747684de786420bb265cc103074a03a406547298e5238ac70b4bcf846616fa5afcbcf16bd1afe19683168d671acc35f46d58daa1bc415e4cb58cf61dcc2f7469f9bce1a1c34f85d8996700b40c28fae9953163c2dd4149801a052264ec1b91df2072435986ca98ff0d741e48c7e979f2f3c014807300ba1cfc3898cb3179e00a402e873f0e2632a464e8043066201cc084806903663cdc6aa8cb90e6a32d2654cbcf0052017439f87130eda32a274ace950d9d403e165838f064e1b6a806cd9f0e2a3d82805c03d0dfd402601e86891a661bfa771c3bf06463b8a803c343200b1c6c6d95003805602bc2ec4f1f8842385c071835b1e3d32ce7c08cb2a00336cc74ace950cfd39b618d8e6c9fef003435e8ede9d0f0d241b64d93871e3b2a2a2c26f1d0d14fe2a283130a7d04ee7fb8d931db5011e023813a8dff0c9c37f4fff8c62363c15382868a7714dc29d83169ffb17242f74ffb81aa03645f74fd985323f627fcc4c91abd3fde2c081e49feb196c1168d349fe71b8411f4ff181de3f727f7c58b0b753fb615886309fd718ec7f4c5c50c393f9e154824a9fcb0aa42a147c38dae191c3e14fe39a9e34ac0d281a1060e00440614d258bde1cac3b4414b9a4a052a7f0c42b02613f7e15885cc9fbb18041f24fdb8b9618727ecc5cb07de18727ebc591045217027eac2290b2207ba7e9ce2d0d1d3f46303851285e302941788c249b4b08b43288da49aa3072c6a880609f9f163c48d410b8c4a042c2064fad872608e47d686a91e993f3670081ca9f97104c2064219839208640e54fc981ce017a7e3c1350b693f160148fc380ba1cfc3898f369f8306140e74fbf830a072236ac0390da9016e02a805a9f7b010c0124f4d89ba3d327ddc71b06853ebe01e8faf0ed93ee611381ec9f6f04d40e486c91bd61af438c81a306060cf27dac4dd026a148c36181a28a4f010c38c852708ce0c1c28f4fb399260f0a7d8c2a7066a18c269cc0211ae60be23adc02d1a711b0e361875a9b0f0f7c1f085630ade361a21ac43509253ebe38d804e9aa7354c02f4fad8472037c06140fd80ea03f40654fab844a07b26d6c0431b5911be237845d0af1149e19887190e22119c38483f907ea03cc1b1806905f606cc23b85269f5304740344341882e0d027d3c33d012a0d0a7d2c2c50aa93c961868f249f47075414b86de890310cc2404fa184ee183a7cfc325067d3e760b2801d027a07ac2bc4f2789b60cfc60e84f082b33c9c0ac4f9b863a0c5427d83e685db00f41764f9988b611b43ac83de9f2f028c1b74f9588ca143a70cc3c31c321ca277dc59506c13ac61cc84291df51bae17e86ea808b01147584f93822203427c8c1e310911b5601d86d49f1f25fc1c289709b97372c0304f8d80860cc417b4af5865e2bd2759c0191d653e2e0148dce9f130c641724f878046059a340c6810d193e1618c82dc93e711cc4abc03505c9252e4a589571092093c42649579296094412a894c8d4f01bc01786a70185252e425894b04b6255a4adc1d903ae27ca4a9c0ef050d1bde37b896712a6093c4ad46f78dee255c12b894c8def094c12e894a833b067437b4f8381de18041f149f381de0b14300828493df061c0f1814c901f11543ac480b891e0bea353c6a70d1e01822acc59d03e50a766df85a3053a3d442ac86d4901320244f7880b06f6203a4f7c37f06fa27ca404c9e910120e1c4f74f8188360d0619183409eff063c0c38b3e9efb0c54186854b0a193b6e2c08eda912b128444a4f7b8dc21dca7bcc31506223dde2d585a90a793dd606d805e9ee7011417c4f719062209c12b88289abb12bc6ae4f6f922e27e425189fc9edb0d6c7b34f6b89ae0c9436d43fb81e60d8c1fd4f059e0a0cfa7b4c0dd072602fa7b3c0e31c2e35341df4f658e260cf2771cd4b0e2e0cfa36ec38f06461b721f4c0591dc50f8e1f1830d07d13d8e1cc87649ec3108419d47438e860182309c0eb0c2534f61c98d3c95730d6c55c4f5f89b6069a7aec33b1eb72aec3894517807a0baa287c50f061e145a7acc52f1eaf05f424a4f55874a03327a9c0251b1605dc10845d18b9e174418b4f51853a186a7a7c019004205a27a6c1b903493d2e18c8316898b13146b782e29a5300c42268d289e93172c11f4f478b8a186a7a2c63b1e870a4c15e4f4185220af279fc3391b620fd279ec715067917362e6862e9c770e3c71d4f3b87320ccc18b4e1d806a387279cc03100b93cde192833c9e6b00f46edcddb1e673bdc3b64f31856618ca797c42506713cb61aa8c789e57177c1ef4f298db61d142794f27826e05c40d14ef587323bd2792c3150a213c8e075839f07c13c8618a83e09e3f38ac6f34f1d8bbe0f9278dc03d1be5101e19984069e331af439f805509b61b7402f805d017600140d34c798a2e14442e78c789e2f118c72d4db9806a38846dc4f158bfa10bc1f283150a193c4e2b984ea9e2300d423582e49bff37fc0464f078e7e) (ReplayFast.packedGroup 6 0x3bc1444aa98bfe06aa54dcaa9153600d452e8205040607e41038a63227e2a1c0ca8185228229740eb81ab14ca078c46251418032138419b8ea70ae215dc0ec81d7228206cc847815d1cd203fc08d82850c0e0eaa8a0c03514ba06147db513f94ba080c0fc8207040a298c89ec135030a2a9e2da81b91c46072254dc035004e01745538f0722762a6a553c02700ba1a346cf8035227a0bf46e88aa6a27b00d400c8577040e3e341b7908f036644f46aa8aa7a2762a9a89ec019040a080c39a81c095532a1401a8aa9227702bc3405139a0861dba89bc6330ccd44d618d84630a1940a601a81a9205144ce0418052a263096c4774faf8056063c7d7512f94b20614555510f9486061454d49a384ba094c4d1504f860e0f1233ac6751ebd40a60ed81d708e205a2767c1db03ae3b3a7fec31b05fa443a7b5c31d1d49372e0178dca90f70e94068487190f6095c4384d398b0e3ff263cc39f20510bde18e8c790c06143a007c04306620bdc69c904e801300240078f6a89eb110c27a83dea25b117c275512b8be619bc33585b90c4a0842894c2ff05bd449e17e91209e2715bc78951259cba0f9a21dc43b0929448e1b0840e8b37166c2bc512188d64472182c0110609447e6ef87191ec135366a683c6901f118440750238dba408a88ec03506320b8288dc03d1e5702bc7c547338632388401a8f890886117c27787591e5519ee33d873308a5446617f8e9ca0230e6c8085117807a4452840d081201544566f9871b1e6d444e1ab8f84a22308dc068510f88c60b72184c2cb071e0c248054e7b81ca17b41e347558b2e07d2381c4d70652148c3a987550d7a1c0c73d8edea21b001476f50e199224382885c237215943f60718e1721fa1a3a884c03100c11aa63548de0a20f16c45084c9f993e42063819080a20b00bc7e15103864a44060189026a1ff0c641f248919122210c0a1886a8c1715bc305408783c6021a0a5c0e103c6052c03044a5894a1c7638e8714a1fb352c55c4a6394c629841084a0b8c2e282a511c47b0b62288a87dc69b0d6943e6192832317f1304e06a8c129b57158c6d550f781a62ae24f3c9e7101a0e144fe50f581a2032c074824881db180407650f390ee222c31d888c9b1b159c6c6485390aa20941f68852a1e327f44fd84a1122d2ca607080d5165143be0358cb882f73d4c0bd8210809305140058049010d43b62fe842f2065069e1808303018600440d350eb8bd238ea783c3211e0d43a618a83e6a1cf17a41e350e582fa1342796cf251e59438e2f88578a1c3181c18e8514a1bf2ce406e8b26819f033c03b8578a1bb062c77c50db9a6a16fc2c783e6a1b303fc06850d781ce036c61350d5931218fc4c250d38bbe0a0a868d08d08ce1c6479b4339883e0ce2810d0210d1d433e0778284a0bb417434850cd9a960f12865c56f0c11295652a8a5304210116022836b05f5432643c86451131431e0708072a18b0c1c1de50c389ae43062f38df6a17f0c0c27950bd8b4e16a433650bb9d16034285cc7510f0a19aa7f1c23901b63f8c73750b783fa02d217bc04305ed03b61cf80ed07c91dde69987771bd142d606a90931cdd1a060c286811e7137fe00881331bfd0636084818ca16706cc6ab50b18a9a1884162866aa09303ac82450af858a03a409850ad81d60e7c81d50ab81c642a62f28742a14f136c5a350a584ee04c2851ccef118230aa816c3272059428609e8024a13f128c448509d83ce08d2846c3252119426e07783e2a13302040295097896e154284ac3231a313de67bc8d60a1270cac81645b7815e036404444698af211a42db509184723d32847c335021201a2846c4d70a45422e1b180f3202d3c06210905f064a3c0237fcf811dee1bfa60ecc1d067142262d685a908153b9602c8ee4a10f11ec25245b78422058c2db84d0a10b3b2c5e0501ba0361492841c0ff0c25420638a8f80a0ff06b4145507d983a13da83dc2a3059141e615181c0a0ef34cc805507589ae0ca436d5073854e18c2838c3630a2d41be09a81e3028941b60048d92a0d704f42204ecb80b23b2a82fc05720bd41a62108342a0cf17b4832c4d709e5177631385dca0c714e417d506184f6059a82fc3931ed53b661058ed8a0bb377c27b42c183fa0b0282dc1d703b6059a0f6c157044a09ec0f6505988f6411282bc33d1c0338040e44673836a06dc339505589b63042154c2a90381411626e9044a0a703cc727416180460582828c1bf1ba50a968288dd3054a0acc334505185620a8c334503d866240f2827cd63004941360dc85249e53135c7944e6b9cd605a2089c1bf022605720b1c19102c53f2e26b87130ea63e7c29286151f95412e26d8bb6a0930e7c066502d80ae40b2823ced7062d41160dc8522a08703cc6e950418a461c2c3634e9f80363a7a81fc5a90b5a0424208503d8b5616b402182faa07703fc0665039864a0c8c6835037864a0c845b4503586420c8c5b25033863a143418a83dea0630ca428b502f864640b61cb86da9d970e3c26e8ecaa0570e4c1c78c28a05307740ec80cea04f1a4c02e4e8b87523a2a812c30d062a1452811c713068140866a58e3aa03f079c00e41ef8b3607ba359c6b30289407618e860701de336280dc70b0e2138461958e1093df00cc4f74fff9b423ffa353c0d50d4d3c5618e8f149d530164754418d8666)))) (q (q (ReplayFast.packedGroup 6 0x24c41db8846a2df45bc41e4975876e25d28b8c2a31ea544961cf839b00f1287e1a791249127036406a8bf2911f0c6c17248419082287c4494841911e20fc24e8840911f1284251888e9143190c31c88a08ef71dec7ed47618ec227e28b7c91d077624c28b6c259173945ae185830d0819228e5af87c3083e01ca446c63d11452226444888b0c6e22328b4c89b0c6e2272609c64311352e763218b5e972f2e745cb80e318252e5e5ce8b96a1d30c3c8744d1f8b4e16a433348959132225442147618ec227ea5cec0e101ae2e7250fc897093e2112179c2f31a3e287a150c2a10491459642a885b076a21427a8c5cb0dc236fc6e381b91ea116de015835b0b6d45462748316a29f00c46e64b51807a2d428a6c5bb1ab2162c28650e38d7a0fa40dc80151dbd43762ea862a9e4310647b344558a9e11526a0c3371a812d6621785fd07c511861878f2088ab115464885f908c2143a22ac5110a26118422a90e2829b00b40254147829a00140a34a1d935e2d6459c49af830e06145bd4939935e093c4eb4935805a4372184c32706110bce1798935093a24e2179c4a309422872052cd63004a0bcc0528372a28708240fd81948d733be435c8d309d6b3b9c75a44fb89f60c5a747c73f1d1d421e0d9908c988f01bc1c9802b188d41d66109144a07f06fc0ae502d8d1a406e6cf8e290bb13d662598f58844b075c11282108caf195c3184d9b9b363b6a46fc28f051a237a49ec63f12793b5e1f58d089adb3b5c6b6914f13bd3e7622d8e829ef3010c8474d3b805a34ea59acb351e7b06145acc18f16792cd65ac818716693b5e30a91509d9f18fc8a64c63863a318a448c035112134e612b8d389d87086c7a04e8f805e3a3a75fc2cb20593aa61658ea8958f11745634e07806a3b3a520c0351481371e14c9142996f0ccc7bc4c7f866a40fa050c0a11d852bc60138af087a70f4c63f45278656149a2ecc02b0bb132c682d8f9c995f0c5476b4cad8baa0c5a5adcb5b00e532ae3468d9f194738a475f804a988f0d6c5e68ec90b6d2f362108e0696b72f346238cab16b6328c3e1832d073210ac084908f1e9610340d984d50c2a14dc65b832520363cda655c04316b5328e20d8bcd19330c8c6514c479e3e32aa5adcc4716b532563c2840a988f326460ac03d064237cc6cf8f3c9793135c195852296af0b2c83a4ac58e7e1c4c834471d830e1db4226871d210d014601680508f872f245ab802900ba01cc5ab802922ca30545628c470f8632bc5ab8e9d05fa063c6564c158d1a367c6d98b56958f04f42478db4958b2d5c562803d192a0cc401b873f0e261a446f580731e6e061419e81c919620c040d9815d1d1a03cc3b78c14958b1a346cf8b57030a37e23e1cbc900e62d5c014805d0e7e1c4c3468d9f158a2b1c8b48cad1aaa1a840c78343204e0a3c6e380531c2a00ec01c821b0f8545a639f871300e61db464a80430e6a3cdc65851678052409a8b2cf071929458e39a801902951a7e0158421015e1a7a6d4c53d1b521b328b0c3130a19457e2b9856106c13dce7b98e5c9b1b3634317515d86fe20328adc0e72211456630a83f4a0c341840b251578a660ac431651558aee0dc28a9d14f1ad945466b69151229f18fc8a751518c6e27728a7c6451451453631b863d13ad452e103857706dd41ee115907aa29300f480587070d0e37ca8a3c53502fa10ea771c38f08363db2651c02f1b99318e2fe8ca2975f105c1c78ee2967b2cf45d74c59846e3d3259ecb3d1c0a1cfc3898c63067a316235fc3a50d7d1a7e1ad869e9c973c3c7a546138206184a720c58f0b8131d6088840c98e710b47254c6b9c824512631cc6318d60c8c62c4c6398b20c946398b3d175e00a402e873f0e26383c1a18c7508423d8c63150638802418a85bc3251ec13ac618e8eb0978f163c76a4b97978e03645cb4db589c6110237ec20d216d101e1cc84071b6a1bf28a2c3191e75450e2e5823ca27f11c4560510f81ba018283bc351014201e27dec58f0b7d3cce7998de69e3300bc3a140078e7e01740038f189f2700c46948303204d3bbe021833105f13bb61928e5b9e6e1c4c81386bd15af00142da4aa9874a07640ee8f929537181c84d4a85806e06cc8474a79830a355a0edc1db03ba3ef252cc4e114730c7479d4891840a07e40cd8a4082970c6c0a54027804e076c0ee8025006e010c4488a3914b229965218a5b805e3bb252cc74702fe2904777910e94af2aa489a4a4183b6075c2388166947328e40ed81dd004a010c01b85650aee28cc5348a5d1cda3a7417883611be637a433e907714f128e60ed81dd004a010c01b8205040607e41038a3314d2298c01681850596016409a804f0cfe1ac40a28205040607e410381e314ca450452d8a6300de3c2a448c02703b60774012804315ae295c7778a848297118c17e82e08093003402440279536295c01a8a3b1466009c79c86911a8607e410281950636080c10381d7147e04d42da8a59112206ac520814b03c6110c4628e5b030e2952448c4e1066e3a9c1c68a33006a28ec00c81f9040a0654101820703ae450451c876f227e0354079815d036637ec52a84630a9244d413f8890a27f450427083371d4e006401a8a33063628ec2b88205040607e42bb8207227e0eac84781b31bf63c5c52a514183b2077407f80e9019144fe0ec81d70c0e) (q (ReplayFast.packedGroup 6 0x71e05d849b004e18d40e8821d075e087c11e8217052a0a5c14c81c70d92371435186bd09e609044868655128909062e48edb02761da4608872b048234f469c421f8c6a177c32f864d0cb213cc3ca8793122224343a28f491db640bc3bd42178176074410e83af0936009c276863503b2075c11e821f042e3b6c09d87670ed21b441ba88c9121e0a141c043758c6a0744162865515960dd44a3838111b50dd66e38f511f8e388c0e3421f8c6a0744486879f043e250c16286550ee6172456589451b7e3d4411f8fe9038e424c363423d8c6a198c32786611222242411e83750ee50ebe24d86350dca1b9c3b587791db608f410fc90d0cbe087a11ec6350cc619843088909084234e210fc635121a21144a186651a720ee4497421d8c6a075c4788835058a1954331865f0cca2b2c47c88f511ee23cc1d785cb053215f41dc823d1ef617ba05dc63503a207640eb82b5017623bc146821d11ee0a142e48acb075e08f4371877f0de60af410f88f50c9e198447c88f308363faa1d7c2050406075c0dc81c111b9087614686350cba193432c88f311f223d410e82bd0de20dd66df841b1fb502ee15a849b004e18d410a8375051a0af437a86f10de61b4c3b586e11b7e1cac76d80bb0bbe193432c84f30f3a1e7c4a287451e9240bc7ed40bb804e18d40e88205040607e410381d903ae0a145658325075e1cc469c8c790f421e8c4238a8901763ca21d7c4ed075e17241c0823f01b220ca1d7c7a10f46211c4a18f290cc20ec449843818b0e0ebc0f24375856a126c0e88205040607e410381d903ae231c41b837512020a141d98acb0e620c941c043b3856a076424d83751202085401384ed0c6a10bc47e83b30c9e240c20d8feb1b823d0a1d9c1d903ae0a1431a88ff02760ebe0a081b0870307643c7879107720ecc7824375842a18d432686590a390486476863503a207640eb8af711ca2bc42a884d70936048415a837507020944039895b050a2b84326865909e61d141d78215080a147648188ff1b363d0a202c215051a0af437a86f10ed636fc76d879d0f3e25146c98fda875f07640eb878b0f1a23bc47a88f91b2608747a18dc11fb509460ec81d7075e094489843af83b2075c41a824f106d0e0657880d31e3229c21bac121056a23b40ec81d70bbe239c039828506ea15942bb895b1bae2b84538835b21fa24742168ae686eb04840e888e50aa22bc41c08571040607444768413056a177c334863303b2075c4738073050a15942bb8dd711ce01cc15a81d903ae177c14284130cd2034c0ee8375080210140688a8f00de256c5708a71076a00bc70b89210d1a0e1c34c438183a22bdc476864f09660e04473807309ae256c5708a71075e0ed402a8e170f2e247c49286890a3a1b6a1c0c2b503b2075c2ef88e700e60a142b285771bad04860e888e50aa223b40908381098e198c482438189360e0403981d115ee18d42b2857703b2075c16288f111f61e5448685c91db61d9c3b4872b1a720eb441c89110ca624242c28361120d20e66df86e11ea2371c7ed81c71d961b1a1c0c073058a1844039863503b2075c46488f111f6243c486860104fe193476d8ae1107224443b380d90b960a647f9412191da04841c086118cc61964487438191da23940e885510242093424d85710aca07640eb81171af6243c486865d0c2224241ee8381120d045e31a81d903ae195432f8665128e240447b89431262095476d88470ece045c6df8fd91151048647486630cca07640eb8a2d11de23cc47a8259106a0e1c09087d4945b095c13088fd11fe20dc09083870fad23a60ec81d711e2095c47d48e583a22bdc476854f15d6239455848e783b2075c129825d11dd23960e8854f0ad61594102820303f206e40e088c311ce140c472849d0b8223a2476c1d10ae2081410181f90c5a154c276802715ee2bec0e08ab1037223b44618aa103520b24516807291db0744102820303723f1c0e088c311da353c28386c711d618ec0e34a2d85762382003c0071ec911d6886805c85d70c8c81341d185d608140fc81d109da009c5758a7103362954014847500863a545664475831e13b40138a7109c20cdc5208ea715420e34859847491a71b2435e8c1088eb29c40ae80f301fe1dbc54741d185d62bc42ab86350aea1594102820303f2081c52981d1088611d401a81db1b1600dc4698a7114c63bcc53448d39d1228fc5218ef31491074652981f9040a066c0e8803520b507460fc8205033607440ec81d7145a06b446388d3118a113451d8a5d145e2a5c6aa86a1036e1d1c10a824f0da9294e0fc8205033607640eb8a5314fe2bac55a80291c0a136c39f8df70e26177c3b68ad503b600d451681ad167a188c46281e3056a0a0c5644a55804e2922516cf3d040a080c0fc820714aa061c51d42eb8a9215341754345a2960bea175caf10a32369c1758a71159a446c52442eb8936081410181f903a2081c5328a69145a298c51982cb064200f4799876d09b61c4c3888ef11b8a1af41f48d3302b210cc6c285c705d61ce42c183450e5d29965328e050e7e1c4c3b68e0f15b93ad62368eb4a2df284c31b8a14a2cb17945094c13910e304c44c44658aaa11942a94975a1d23f42491c2a70c5d15a62b483609077459441d8975130120ee1dd83b912e10ede1db916f07720ed441d43b79246) (ReplayFast.packedGroup 6 0x1f5c47e838711fd03de15386550446356c091812902361e148ab862d0e3e14643178f5507d60b24109812f1b4a0ad43688171035e141c2818ddd080205bc2c4829703aa169439c87b1012607dc35780f7017222041be88828f6320743dc881110360986321826116bd1ce63fa829703aa169404981f70d5e03dc05c886506fa219a2c4c16f0b4a1d8c39e8fa30126026c2c487f28e3f14240d745898ec61ce438f8433093e050c2c4845282e305c43d887c5093a1eec3d9838710791eee12a80b916be305c0e785490d9237ac5ad80731b8a1c641a1833d0c8642fa0b8c8350faa23d40b888dc8f631eec3d887c5908a01fc3f047b18f6220f43ed88e302e305c46d147bb84aa095c4238d95107d1ec65af8643039e1b246e284f716b6141c28189368da31b4445388a5070e1f02368c6d10f621eec3e7807f105d1eee3dd882b00fe1f223ddc7bb105a36544188f7117391eee12a8b5f0c860e1c3e58d950fa11ec645a88b11166209c6ca916d116d1b463b187390da21ec43e288b5070e22c23d8c5890286079412a882b105e0e1c3d8416d8c5a14b431783eb22ae1ffc0b688bf0f9a0e1c45d416d82da24ac49d83870fb905b63fb816d112e01fc40f416d82da204c3dd825516be109c039416d82da0e1c442416d9b4605b41c389988fef26444d888690fee05b46d147ff8ffe27241c389c28447088c13882c891b70c6c238851091a713842a4853c9193153c2f8850c8e1f095c42447038e1e1c0a461c425183a32923c6c3e721d21e32454c1a90a1d20e60d490e0906f0e742e883e68f47042409847a19c1a3ce23c7c32306711dee5088a130c8a274a21ec43d01aa2ca43c780d3165600bc3bd901d05d62cba3bdcb2b1662409c1918dfd06321dec597479f885e3f723c8cc630a9e1e423cec12f07c91e5e1918dcc8f2b14b433447939ab232a47c44791901e3c523c7c0d501c610f4596478d901e14323c5d02507c91dee2ef8cd88ef31d641f0472d86ba1d6482342f58b5a16ac17a4717a022409221ecf2b0e5a1c5c06a802f01c2034c01b803d151e2a440398c191d2630ac3bc877b063a181c21e477b95222a3c616805d0d220c6439a8ddf087a30bc2ef90648ef306cc8938a7918111dce1018ed906dd10f61988dd31f5204141f183e506ba0d7c89284030eb23e3417d843d05ae0092396c71701aa038c61347178e5a0354071802f204e0c8c38b8c328ed33c3c89a42f986320e6c1ce845705ba0d7c18883150eb21224220802105f11cc650c8a1b0c8a2762396c0d50e5a02bc017913b220a303402e868d1e0e367c6118053224e063c61e472d815e035401780e100ba3e2c346873f1e0e00dc6cf871300a644ec0c783370e5a305c5498a95167a307c7108731062a1d6422f8767891e41aa398ca9515260c64770835d1c1e3e0c61f472d8e6a2a2c5468c07006a388423580c11f121cae3ac835d18423d2a38bc0d501c602bc8828c370e2e423c01b8f8a8e2f06cc017805d1aaa3c1c61a8da718351c3e38789670c6e2592387c63f0c76262a381c98f12d219144c646f58c0e25d2203c3990852101c1ef46f391a60722373c20903f6066a201c4031f2d1b8e17e835d1f091b861cc8ff08d470e9406541eb806a11cc0f546658af201dc85d466386d20bea330c35d1f39056e4b6815b122d197e0dc8fb48cbb11ec0dc87028ca70cdc2c8464f88420d0c0c790048c9b1b0c2da46118b2a0d2c1b045ef884237322e4c0e11b95171626d86c08b230f5c1e783dd1c610f4e1af83d28b0f119c708458595ae01722bed0a10af115de029837f094d147611685bc8a37161c12e81e48a27163c5e744058b223a62114c591045207ca1dcd0dd1b42144a1d8c367060e0c0c20d83b10e5a0fd428d8f8107673bdc17443b18e2e3e021d7c38f082a0f0a1c0c5df1c310dd602c84dd06521c3a14cc029052b443c3468e2904a301bc2db41d983b2077486c42418cfe37ca10fc5c105e508760148df6842f0cd421581091c35080e198804303af3e3425a82fa83a33afc34440bb83a202ec10b820303ad085e25b856a840708140fc84cb0335075e0eb80bb02fe3bbc5668a491cfe29c20ebc205017607e40e8802709da154426184cb032a15942bb91212245071e21981178e721c7c22940bb83a2045c01384ed0aa202ec703912f038e00ac0c28fc314b9071e51d91031465045e05d8a49031e061408b8aea82430aec0e541179c0e2a8205dc8ed03a2048401384ed0aa2126c05d81c7049a080c0a081b103b2075c46388c5049e095c4648611022d080e10b80d3004e135c1018e0714b9080e013805f0d22377c6f584f311ce073a0e3c203038e085c0dc8e07152d085e7038aaa838f080c10b82c5038e009c27681d903ae050410f821d150d08f60d68282843f06e40a0802709da07640eb8a61043b06b401790d31bed085e56581b91559080e10b82031c0e2a62101c2170c6a081410182c5038207640eb88e11186237c46e821504fe0af447586f50b0e1b4c0f24217804e13b41028203028207040d688c2838f085c01340bb8936009c0e881c70176085e26d84d7156d071e0ec81d704a235ec3318117038e095c12c8834838f07640eb88ef04c220da05dc49b0c6a07640eb80bb038e23ec47788370caa198c32f8665120623fc48088fd0b8a160476d83b91a49))) (q (q (ReplayFast.packedGroup 6 0x2c8a228c32108420cec38882cb20da1bfa224c59d06c105666e287210bda1b04072904e817b02445d991171621024652d8091167a02f45f6844917ea37a41b1815888930d9c0acc8e3163d02f6190842106761c546cf8d3b163d024617380910632056422480bd08a237a410b83991ec610ac29d908f007e30946c3837088a332cc58e444989da009c2ad40bd8a320c844738a3514622c841b3841b067e1c4c3888d33017905661908b110eda42043888bad1a6641c46f44091866e0c8422484511056056427085490636118c2868ea70bbe0e344348b1b164a10841ad80911e5d21a619081851a761a1433e8deb1a660bb423b886882b30c84165815911b920ae41581090a9a06343b288e5196e121c186831507460e8401388dd114e115c2fc850c90570c845f5882b163911461f588bf08623b5c47288c90a921142473c36711c511461f582e708a22c6c1b3835b14123a1c50248bf8a9a239445f88c891cb0c84165815999662c6c51a8a3102b22c4a224c3211756108419d87151b3e1122471c3211a76365c28b48e186c6456246fc0291b9923766598b2091932fbc59088291a75056619e884502b122fe2708a570cb522de19b8653116e0bfa309c6130856040c7aa80a1192922ee1c784171f660d0245bce21018211ac39582e4833f067c0e448b580663c2a3d8c7b106791e462fe8d1f0f2122ce01e8d450cfe1ac449a488387460c5a08bc1170ed920c67538e3d2269045e38984db1b8a34c46c285eb0e2234cc38986bd022e379a1f8c1b907d20fc46fa480f8d2e1af445882e9800a37fa05ec2e9017a2c4a2adc337063a13842a48d411eee156a2e3ca591641156e418880f1105114601e805088933c6c588439589c239da1c8c3991d7901467dd805082b31c4c35e8dc5026a136c6988d8520aa0fa47af8885089211442f181b70722156a05ec32105960fa41ca86bd1b8a0c841658f271b0a136c1f48159089211442e380bc916306e476f48af8e261af444b408b83c6022a453c3331eee34fc18b48a583c617a413348979f8e2c4a442c0571dd5220e303850c910310848a741bb89b6415471b8d22833b0af40ce81ba90e706a47ca487188ee127c434ce650a81219e0d585109063152418e8d41101e20c2432c76d089a41f2423d15f111d1ec638987210f6113de226818709ed211688f85c4907f0fa47b24835871e105c1e1472d8ea6411237dc54f1cf1194e7108319066e0b8416f845f0ca60f4c396443388ae1bea08bc433022e0562418c1ab1e4920be15d81ce905b03841f9482ba01a34ea414c71b0681209e0738af289ef13dc0a3825d039d20762b183aa8ee7121c46946d584361b5222cc165003a04f42ce857888ab03fc58c84551ba62f441d2914917c1115658c83a517c20c340d9845517ca11645e886eb1b4e0bf45d48be71dde061419584d708ee41040e44459874a2f8419382cb08aa2f9458c838d20161c041f48bb888ab115422c881d17a111660218735073e0e945f08be917be106407f8dd308620ea41d38be70c56185c3b98a1488ab0e9c5388a75075236bc1d28be1062a0c3458c854f08aa14342fc85ff0af2116440fd14917a1116622c81aa903b0e945f0881ba2922c62409c2b10a7235e2048cc930779022e0488003011520461568a591b1d200e1ae83e08c97192c6bc48018d9a32b431744a5889a12943b647ff805e10f403047fd971a061c5a047958f2a19ba3fdcd9f1a751fe6162866e8fef0494142457f804e2a8224ec57f093a1682106c1ff041a066a022c20700891e7e27288c88dc303bc3cf442988521b821bac2cb06e91fd615a91528fe7036462347f1805e430a22cc4591d451bae23586ea846708cc6be4657854e195a32dc31b1e2d100e2c5865a80930d3c2014001800201223f7c02f21691f8601790c08fbb00bc855404583fe01123eac30f195d1f462638ca88f9f046c03447cd83fa35923e5c1f90aca16f23e4c59d03e91f1e00881448f8b0cd41d1915082bf0c6c75a415382a6057c01247bb973603645ef47b990e2093c12e88728f6f0e7c7b5460b8ac6182a3d8c39301b22f321c4c35b015e10841c4476381d21ce60818f548e531094873471f86de1afc1b8470583723552379c5ab0b4e43c2368c7290789196e32d851c8b7f26144c4863d12f9162617e8af48a63371439084250bca43143be451b86521c121c1c3dd1bc50a6e6bf8383070e25ca10ac3a5066a31d20a1c2150286146a111c4db0de505b6349805e81ef03dc161816d0caa175c08d9157044509862c7851c8447195415385a9017607dc2988fb082db0a9c07b811b058616a405d816d0a6614c40fbceb900d105b6153865520e618b42ea816c83ab43fc6b84171845a16fa07bc0f70bae17540b885310e3e0c5a0b8c65501ee175c2ea907302db154c2848ebc81ef0a9c32a82231ab6048c094811b0f0a04bc6d2816d054e19541118d5b024604a408d878522ae18b438f862f0592084c0978da501ee05c42818d951b3226fc4cf81d50ff61edc130880283ab0e1c4de417182e20754457882900fe1f1a0eac16f0b4a14640ea89c7134a20044ca876303a6024c0fb41d583aa26841c387f083ab05bc2d2851903a6075404983871382264c3b181f785361b620eac16f0b4a14643fe87ef0ec60a6c6ee873d08021b7c04d87f882e3) (ReplayFast.packedGroup 6 0x1f43b9857888a300bc02a80910596309c21e867087770edc19b8e170d1e352c07180710a92138489a8ea70bbe0e3471a43b781222f7c1dd83b701222ea458c8b9b030a01bc05785b71c8a014a1ddc07109c2024419b84551d4d0ede038854909c20cdc1dacea7226a07863088e6c80f70c6c2708df10a2214542a581e080e313b40488071076a0edc03d8b3d1e721a346cf8b7106a605aa1dbc3b509da01c404883b700f7138418d807b1a810ede1db8e8516d90ede27080911d0a2cdc79c86910d6e2cdc018835303320c6c5a38ef90886144428681ab04fe038c42143b58a9613b403884e1076a0cdc753809119f60edc67343b588a213b41da8070876f0e342118f6c876b024418d8d41071a0cdc1a981990a96015416583b50a06141c27780911d0a2ddc59b80311e7237ec07186230d1e06cc6a583b706ae3d9c32383c4876f223c00c8e691f520eda1dac091063635041c6835303321384465809106a6066418d83b50a2a177c02a809105960eec277cc5519062db4018875b026a00f433f80170e7e1ac455e83f2877702447428b37168e00c479c80e3026a1a4434788330d6e352c08f8145078a020c3e943b58122110c28082d511b223341da8c55190622cc5b643b587760ed4419812511a11396427812312b9112e2258de31cd9136613f90a4894b3cf40c38b1088fb061c072882f05761ba445244798ba22074306444f9da60c5a038c07101222f921e0c6a51a790d4e79e8b711e7a061c59b41e18ba21832087c35300f101f6756862f021e40fc00f80c880f711c473686110a1901c6270833701222f8c5ef831b1d4e0e342288ba916322ee43ad867d1a661a146f5867f0d621c8401e8033030e02445398a6f09c20b2c02c8135126a22d40a28447089e01b4038806f03c201ec03e8b9b1d5a2f8419382ed10e207242a5867317d21cbc20c85e1078111461739118889713840d488da876310c409841d388e2074a1cac73f0d7a1612190c0ef057e04c2178c43d1b9502463b687130e7e36ec04841d38c0e22a20c4c319006a22da08bc5eb089613ba060c31d0a960e52048cc151466062406082e701220c6401a8a37116d030660a81170312024419082cb0182074c58d40c18182009c590833709c215247368a371061045e17881171f5e2fb208bc2e701220bfc74e83b1031214640a08faf022d0ec67d78bfc85e30bc40c48b1b06420b2c0e9c33d03a61c4a178c09105ce44645904117822e2efa0e9cb131b8a016426d883f03a61df41c68765164906260c48321067a1c546cf8f1b1645074e58d86dd163906261d8818903a60244890846b1e6e2d442288091006a3e241738479163a0cd41cc8de9042e3d2c05082f10baa428427544799e6e1c4c35e86ff001a22c4589445186422c8401e91491be62fdc3bb867c876710b420441d383a60b2c190911707650fc6074824501990ece79b87130d7a371426b8b1b1e02419c5878b1501fe03a458990e303720e3443481a483a72fbc59083210eda1c4c38c871108ce34cc28b836307660cd408481d317810ece165908517ed0ec60c483b307622c7c190876d0e2234cc28b83631bd222fa1d8cf3507610ece19082cb07663cd45fe8bed0eda3c0438987190e222e842338d3301fe145c1b18bbf07e22fd419a81d287672c7c1d8cb210cba2c4a1d6c35d1cd90d9600d8f86831330540c4435989ca220a0e9c4dd03723aa4292838d0c2a10420c4c1d303110d1e26e904c8313062418e832105ce2c8c1ac8347163a407419a8399042e2c5418b8b130c26185426a8b0f0a4a1b0c848434781222c7c1ac82e708e20fac1b3841b07620d0c1a387190b0e2c921acc1b916250d1e217854f0d823a1c504418983120c8416582e716462c6c58e833502123cdc38987190e42119c58984dd03723aa44428525071a2c3c30a84111ca202842168cb90d460d6c59287291629074e0e9834706422c8c58e847b1bd23cdc1b183b2868f327c59141d383120c845918b1d08f63cdc6ed8719006e119c84781b30a4613745894189912e2c8a048c09114b606247d78b108313024477f81890122074c2108a5b06360b9c24d82ff146e0eb427680270332061c48a8917068e152c6a08b2508623b9c2d882dd195224621a3ca5b0122126c591855508a210b458e41d385ce024424d82ff14b6062458d831d146e13b401381d31a82171c1ce839b163a0db420d836713d20f2476882dc83a70b9c048849b05fe296c0c48b1b063a28dc2768027164611ec64f8b1d066a0e6475384e31e1e124c16e84f913f5067632f8b128313296c59080910eda1c6433b844d0312074c0488347089a1db43898dc51a621c646f586b10642061c46184f7094a07240e7847d051e06721a3c71d012106260c485b30951074e52d80911642061c3b6844d10ca129438987190b4a11e46e286b11bd619dc27b84f1028e12a418384d903a616042d88cb506ca0d6403883468c274074075861291930acc81f48bfa1022fd2457c06f01ae023a394c0d30e51229e1ce8316912f2c6c1a0838f0e263aa45894869846e0332433c427172520ae1cf86e08d83153c87640bd89c2219a048ca5b0d8202f4048882b196622bc79b482b9646238c1b183671bd22fe2360c0bd01221b046598b1a88a30ec422846c18642108419d87151b3e34ec38986bd112e)) (q (ReplayFast.packedGroup 6 0x2f7c021847d1736037c3068115094918365cd8073207e0bc45dc44a5835620ca23ec03b00e60c6c53a8bdf14e20cbc270844f035614442a5847d17d1067e0cc803b06a612945b88b6d033e2cac06e8043065e18342a58dfb16ee06cc6e98f79023a04542c08b6e8c1b37ec1fc8842833f00ec252819f16e1160620c883c894b00ec1a984a48a0306cc7d444a580624002247c0431d191156270832f207a0c6c2278d410a1a18142ff8e8b229a123c179419f80860cbc0cf43f9836639a2178c239035635d4463419f8b023a3201dc071033e0fe45d38a9d00760c7427680271a820db452c839d07363134768832301820bc462943f9a2c600ec0cf83f916223cf452f831d09da009c6a08a59073a0e6c5d68ed1018211545da43f980761edc0cf83f9094a28f418e84ed004e350452c839d07362cec76880c105e22d0a252c32314b22cea1fcc19f00762964252854b00523814813873f06461c4c1fc44a5863a35041cd839d207a13b40138ed1017b0c7427080bc87f3383c638419f80e2067c1fc8b1700763ce439f871314b23e045b243f9807613b4013855b0a02067c01d8199163e1294306901d163a1edc5878a37063a13b401384e1008635041ce839b1da20304592841f072e0c8c3c787190e2237ac33b870907f118360cf850100762c7c2528b1514b22c7451b831d09da009c6a0839d07363b440608b250576107c7014501807613b4013855b0a010bc620f82f08a0300ec0cf87b714b20c746a0838d0a022cbc5c18dfb088f06cc89c419f807613b4013855b088e01c40cf803b17ae062c536831d09da009c2708d4114b20e341ce839b17aa3b44191819901822f743c7841f0e321c440288deb0cee1c2401b83f8888f00ec27680270ab6111c79e85c78836401a22ac41f200d111e0cf803b063a13b4013903d1a8229641ce839b1e7a3b440608bfb05d736cc38d8e0e817b1434303831d0179067e01d84ed004e156c79e8e90807700ec0cf8b3916220bac7718b3a85d70c6c27087a5164e108406e83431ce61c4a0cfc03b033e2eac01482eb0076067c5d5807118960cbc6308f79036638146aa873f167a1c4c24588d30c42383c634419f80e200ec78f8ba7033e105c1c783410b8e18420cfc03b1e3e13845d6831b0f4a1fcc5ca403b88aa067c306803b088e14045bc4447888e184a32dc1b31ef1184e8b18b7a890b0c8c6d8833a807700ec280819e8077067c30680710a32184c01d819f08aa111e2c08f788077062c57f8b011e7237ec3d086811d2e1a44350800d007200ec33b821b051e349c36f84470e7a0e1c24284a68c2711540cf860d0cb63de40d98da70c25196e6d38d028c2726bc6ab460d9e3e067a2e3c32300860cbc24588d305f618541b18f3e8b670c6c286457781ba0e4c02d419f833e115419780430b660c8c2bb8bed1a6e122c0d988d305f6106c5dd833b0c2a0d8c38987110d7a1c24608830707e915de2d9841b033e2c6c0c5849b08aa0cbc270819906861c6438a85771d4d16ce0cf8455065e2fac2d985c717da122c46984270c422fca2e3c19f17d62c6c22a818b1ef206cc7db8bba8b67067c58d84550b662fb469b81b3030a16da2d9c19f17d62c6c22a818b0b8d067e2d9838f082e0c8c0cf845500860cbc1a087110e12184c245860d11a5184e1a086118e2a367c79e8db28b6711540cf85b3065e13848b18ea717ea0e943f98ba08c1b238417d45e186c60fd22d9c42109c21154197819f093606642d98ea68b8f3de40d985b79c020d0a2d9c18b065e0d0c38c87150aef37ac33b8d9f1cca010c6e98fa900920bec49384770aed067e22a819f0b4b369c58f419f88aa067c58e8f790366061c589813503921b246f586bd0e32068c1818f60833f126c22a8043065e0fac20b8199030e067c2a58b25086216c448a892f0fa20d6c48e419f86821c646f587130d7a105c3cc879b125a1b747d48b13033e06cc750458581ca43aa27cc5b1229a10c4508445589f21154038913b16c5115622a84f887033a9c89a838d070113e60388bd309f22f542108071162e06140288343006e1c646f58e65211d13e60388b17030a138418d84f917ae152489a85df071e105c1a087130e2a1c846cf83bd213220d227cc38f082e0c8c0388b17030a138424d85850686066401b87190e2237ac33b87090b4a152c5ee83f99cca0fac19b815d1f5203cc083811b07f2200448485470c7e13e22d2c3370b0f24b47328fa88b0b20a46a24581836637ea291c3231b85145e5f185b117d1140e1ad8bae8a030c8c88044f988ee129a27bc1ab0a1d0ede0f180e1076d13be7c08cd688ab2b1479c43bb894a2c7a019c03303c627bc87d808e86db0c741b643b78f8e023a1d7c3af16d901c61dd807109c228e41db43bb80e202441dd8be088a3037c5cd43bb80e2024440d436d873e3502133d00b168d0786740855a80e30eec0a08071063a024417384e103c2099c0cc835305fe3cec5b78d4106ce0e6c1b6891284cf00c4270854908c644d437d85df0c0e2ddc03980e10576078c0308fd304cd0eee04881e100e22cdc5248a4d05ce3a0470e41e1807a01c46f9867f0e7e0c746a0839f00fb10f41f9407181220eec64183bb012201c42a484e1226a0c6c6a081e118aa0cdc2e88b6d007a196c5728ae1076e04d40d5827f0bfe09bc3028451074e) (ReplayFast.packedGroup 6 0x112e274845088930c947e543fd9a3e39521e8c0f717890be617e82f8876343f465d43ab8862221a1c1c343005237221a5c027159909662248364840b277443c82591375036621e8bd301b22e6207bc01d05fe03da0cfcbd5083e2f4207bce9d007500768b1801c8183048c3ce401d81ee007418e80c109c21edc276834b03f2081405d802714e21f2c0cd850d15d610f41c183d1033d0e0e18e8d40869700ec00e903d1c4200ec00e831d158e1d646a042af9f1e1f9a05ed16f1421007601d801d03522b1c27080bd01ee0c6c2888515017618142fb82af07422bba157d03d0af102f618d80bd007600740d484e101ee14542fb82af1d4902f601d801d03522b1c2708ea5207a0e9c1d488911d1611bc05e42af87560d2c736425d910e2264324887882c3224c0b041dd81fe032a0b0c43d1745043e50a8a130c76274a07bc4710075033e4a580728173006c0b0401d807611c400e407b84be01ca00ec07b003a02e408f832f007613842bb8129025604640218dd30a5e14cc17d82331afa0c6c73682271aee35c43d28de304922e5c2bf847c81731604197801d00760c6c07b401d80f604a405c85f91bb202e42f885f9065e13842a58f7700762b1c448812b0232010c6e98579037a35a400e891b0a1619b45778539069e0bea05cc54b065e04ac08c80431ba619ac337853904660bea03dc32f007601ec05c80cf04ba14142e883831cd903de2e8844a819f02e403d85f90be20494091854b217a0454078803b158e138407b90b91122199205cc07b019e02e4282854b065e359c1fe8d410262042407f8478817301ec06780b9007613841068043021e1b9c3a88d67207603fc1d283b0817301ec19784e1019e00ec56386e7041a010c3a880b9021f236c285810f029d02e605c80ff03ba0322067c07b065e00ec12e854b0a0e141400e85d10eb902e62708f770bf217c474580b9019d097618d807b065e17442708aef00762b1c7bb844b0bf222446a48e6c848f0e9420840f7865e0abc82840c790f2210c0e1885e80f700ec563832f09c2010c81e85810176152c1fe831b1cda3a9c6548d71069615e42ce807b01e2048c7348ead018e14cc12e407b807639b42c080bb207a0cbc2708ea706962b1c6b885790b3a152c654803500f60ff4123811b1ace03dc1508dd306ca14bc0648b97108212946008d0f1e3e33ea087c10f1a81091e0988109020e03fc5cb82470afe2d7c45190f31002142442a43fd8a96010c19784e11f5214bc17d843107fa3a9a2c0c4e10b6515fe3dc886110da094c4314577823241422adc98112fe19144b04543865e0da41d082fb0a5a1042252c8891142223444f447d80e62d7c22ac427089d097612e8d09089e2d7a228c3a30bb9113e3988ecf142e18ec4ea4447884e1084687425d9a120e0c12bc2571272271212bc44704ba095c4dc44479342094c4d343cb86920bea1c0c9a3136a093c4e542b3870201ca157c2b3055e150a1c0d0d708a22f7a1b6c85b0e1e212a178c621085a19b20efca15142218fc4e9419f9086427c44c40bd8c0a145205cc7851fca0922054c60d121100ee01d80b9175201c462480a90f6e10f4054831d1a820e3401d80710172312405e8353167a2ea459b87b71812067c02d40a9807601c405c8c4922c62cf45d48c55065e2cdc05480dd181237b424740a9807601c405c8c4922c606641a98b3d1752315459b80a90a9637b462f8dd31ef2047408a858118ad02a601d80b917522cdc62a80711892458c0cc8353167a02a4276857f08aa30242bb819f81e637b46e9418b85661732054c03b01722ea462a807301ce00ec05c8ba9166e00a403086911bd601c4624916300e60d4c4178c5f0a96066418d832f154a13b42bf84e1015231040d58511089e0bc460440b9807601c427080b916c22f440c5854906da0c740ef86070a1a06140cf436d807602e40c581df066e01c45b08bd11976152401684e101c644d41c085ff084633121a2c2370ec5077e05c803b00e22f440398b6118f600b470286910d6e0614837418b807601c405c8b6117a20d1465d8071197e31ec038831d1a820e6c1ce838d06da30640c5802d159e2b3409a8ed10182331421e80610d221a246f586b71a5620bc0e781451bc201cc15a81df046e181c8674345807602e40388bd10636350463d8071197e2d84016805d0d1a1a3c6a58d9f0d221adc0c581351baa0514221913301c60e340388f67078a177c7be8cc50c8e1a820cfc4431baa31ea05cd1630171037e31a8430817b122c19780430ab629641a240b98076037c0cf8b1917c6062c0cc87b700762e6c53a8b1914e20c7419780431a8229641ce839b17c23b4406080bd17d2145c20e80af12520f2c7d48fe70a5e0bec23f80490fae1ecc05c87c0833f00c402e803b01be1edc0188353033e1a446f5831d1a820e3422381c8833f2cac21e8e6281bf00ec0cf835303322f8c06f847d173612943dd8bdf163218447bc81b303921b2434b82508c23152c5f4804317be0cbc5f08419086220f446881231cd2141c48485330c1b24c431d8932894b11f45cd8bdf16322ee43dd8be31086129413f88d4894b0c6c270850d088624d435a869b04a111f618d8d4100862f8c5ef8a71065e138475683a7091e11545f0854b0a5e2fa417d841908621c7c28b81ff0b8624ba06fc03b00e6))))) (q (q (q (ReplayFast.packedGroup 6 0xcc45bc8b4b08420d0c389873f0d7a017c23a80dd0366123c59744039d26100a1fecbd516ca0bfc0c780290706056c813809505c10cbe245808100122fd45c18e050e7e1c4c3488ddf005202446688b03160a00d41fe9069204e0d0c1978d030606104c71086530e660b54285c35d0a131cac251cc210ecd122e00481990946122c27cc1ad11a9128e5fa8b8322762cf2250c09117aa3e4c626448b831e061c59d4403a20a2e1a1fecd171f8a2e0a1dccfab129d029618c895b0dc20b1485e82f88013020400480910632029417e903d224e3e348a582f903de2fec638913b171102965ea8ad115a62d940528189227631320f7c6e1036225b2028c2fd09160cbc7b98588801302040048d0517ee024466982fd0662369c7c68d19064a2c2c24181ee80130ee404082fd0662369c7c6903d1ac6120c1fe8beb163a2fe40598bad20d201443d489f10e22002482f8125071a07745cf43fd88060ff2241d14b08d6103c23ec34908f30dbc0ff820b020a10ee76c81f688070c94201842122063182201d14f1b9a00a459d43fd9a0e0e045c343b9810202445ea8cc716ca0e065628e0483df220463640a599aa2f547e28b648103020467a8cf1014a2f841dc8c57006207bc67984d716de38143468df71b3e177c1c043b9a24e32f488d8b6e83df2f845b78e050d1a1fec6d38cbc814b33940408cf503de33cc67884d717c22dbc70280290d221a346fb8d431b3e177c1c08c57006a3c6c65e82fd1f1a3bbc05281330b6a32121c0cae7030a355c0d9816b197a0bf419880431dde1234130cdd31f52041408383fc83df2f840408da7197a382c5b7416f82fe418209ec6011c4200d418c82c50dc23e0c217839d07361d643378473027a3f5c6b781668127072472f86ca810333bc5f08e9316dd01c631a801d00e214940408617083a2852040c0710102007403f8af715f210740b786070c0601cc0498e6d17ce0f742c0409380e607d4049416f88c644d47879032810318d4684801d0c6a01c4292816f003a01fc0408cea82df185c50a409398ba078c4d64081803a43f45f34071803a01c430b808080e301c403f841d003a33e4130860700e60aec4e98403220d01c600e807f0126185c1958071083218d400e831b077218d400e816f00e60aec23c8c8282df06a42854093803a01fc1c08093003a0e0467c831b0c6a25f427f84f8812700742d94081883a01c203fc63503de01fc00e8da10126185c092812b113a208c06f83d50102281a049c09103de01fc0498323083e007421d83d51cda3ff40b7443b8c6a10c403fc41f003a18d40f78da1142a185c049832300fe181c04884ed004e0074284827317b6172464d427385f23ff41988e4a80ff007420f8a150c2e02442ef863500fe36ac1028bdb193611f466642059df63ff203fc63500fe3fd469a89d303fa07ec118892d038607044cd416f98a2453c5ed40938126007431a81ef1b4205bc30b812b104615dc218416f812604bc00e863503de3684218860307aa16ec7368199065a0ed2049c01d083e01c430b86190b46024431a81ef1b42081431a8fef012628440ef845b0252359c5068815125a128c0578b8c812718d47f78a1103be046c09487cd1ace22f440a8495125a024c1108a0f094205bc2418b0d0db1081631a86050b7601fe0ef827904e604a444389ad00fe20520f7c1ef226a007431a852508c613b401382050a9210c42d38f0f1cda43a407784f6840b024489a84d5083e18d400e87ab0f5a043c05e8a152046185c1169135062a0c6c0608ccd1f7a3ff20f7c01d083e10ec30b80710122149c18d8635003a037c2a585490c62399c86e90730c5608240fd850d0bae1cec0f78471024a13a41f38197040a0cc416a90f1192d10ee00e841f0a4e16cc048831b0c6a037c21d85490c62399c86e907303f614340f784e9024a08141988c9a8a4f17742de42618c6a284c03885270c6e098450845dd83a6107c18d8635003a16cc077843b0a9218c473390dd20e607ec2868d89050916f620f8635003a10c42d9c635142601c429386371a4228422c0c0e1110d147631a85ba84c3098428e846d206507be23881ee88770c6c31a801d195235648a685c30b761e4c01d82dd03fe07f42b1801905fe0dbc21d82fa80e318d450a90731b4201c22bbc60307aa16ec5038385144d152e654914d024a43a22a4c12f1ad9149e31a810f00e301c43bd4525a1ba368489a451583720e5471245118c2e277a284d03d15b513a686e862b0bae0c5a1fdc3310086185c191841f0e2213a42938709036611dc6e983fb05f511e60dc84791fda277c3e685088a17320c62a846f837211ba284c1b920f22672283d02b072e309a282cc871fc630aa274c3310086107c19586170e321c4429384670e1211dc70882fb060e1782270c43d113911f607388ba88f32674839899688df13742378fc687730ee44c4446f8d8614921dac90b127a2502157cd090862043a14dc29b055d095642b894f04aa25620efc1df076a19243208a26876b077c4ef863d13b5033607480cc870333ac20c8cf2824f0f7c09383e6840b0e04102434ba2d222620f0c9fd140218dc4ff40f79a1225f2038c6310c5607ec2af85bc80770c2c8b0401d807603dc2a484e1066e0074276807106963ddc0f083b488a30c446d4432d9e7a1ff2022c32d0089) (q (ReplayFast.packedGroup 6 0x4a404689d304b604ea121c243071e3e043898dc50122299c5358323025604740978bb71b0a34c441f88450b06178c16782cd0f4e1e0c3c486791d85090e1c78f810e26106c04883230f5a0fa45db4147807200240a382ff006a02442918b1717ae063c20d891713e204ac10684c5101a0dcc4fe816b86fe27b20a3c0390012051c217813d0836056e0d7897c828f00e40048323028e104c19f8c9902d62c6c5f6818f0e3237ac0ad81c882d7104c64c832308260cfc389838f02d62c4c1918413067e1c4c1c7816b0e2a367c076416b8d7a0fa400a8edf02b70474727414780720024191833d0e2a367c2918147163637445f6414786460cf438a8d9f082e0e3c3d6883f162603b66e88bbe81033cf41dd405ba0161c1c3438724807300e45b98039001233fc040805b19d203b46608be518b606148058d9702d503b62178be518b600c45b9818501da0bf4052807301c2078c03086910d1a1adc7148147076e110c88940ed96e62f9418c8cf7085e0564070843d01da2d6a040c03919fe00240408ce902b633048a48b7282b70c645f286eb19ee04f403980e116e605660c780dd9cc20fca040c0390012016e87e8be480730fdc040803900b603745f18b19031e0bfc0ad911c81bb02041fb803900b6037400482431c0a1a346cf8159198a1b3c67d4159885e056474382ff13da44744f8815b07da063c45c80ff21450566702868d1b3e1a446ef8e21063200d47c4844308be34c413386cf190d037606e813d198a33ec7428b76827b256c162842f217a04f202dc03907ee020402d815917c62c640c7840282b3002404083f70072016c0ac824380e603840d7885701d60ff4595415981020fdc01c805b005201cc0ac84f30366038403981af0a0a03ac42b415980860cc46aa81b3091e39a421e8e3e80b7037402d8b77149a292409e40dd94e22fa453a813c80b738143468d9f207a37441d840398102002419780dd00e600e458c8b6d0bda039c02f868f1a960eba01cc00901020cbc06e824300b601cc5ef838f031e10545ef85ed04be00e41e180af00560564391867f1945016e00480810486063c19780dd00e635540d985270662374c24780f30a0e0acc02d8c268a4f38143478d4b071e105441340dd8486093406e818f0a4e2f7c5718adf0d4200a47028d550d1a0a3c6cf8053009f1b54027452781ba090c20a80af09f2147e0d9809287830f041284093831e024a27cc04306623ea46e981191029037606e8b18865f002404083f7048600d417f832f031e245c10684c506e627b44fe891702b61d840ba8d6922b90cbe58c8b6116da01541978e1689e72f8c1988dd3091e03cc851448383c631521fbc08106a6066427c43b199f62bac09e4267998a2b345e88acf085e1d6479183df0bbe41743ff4261885e18043fc424384c22f8a080c10104860332130d0fd19cd033e14080ce815b0e3c20a85ed077902060568081010f0bf4375830b05ea11ac207805109063e32040c0ad05fa00240408a7117522fa453a8b19030a021c0f78bde810f0bf41c78415010e36b45f3408794e2135c1988f8d1dde010c1b18477091a021c3a286c709e607242ef81b304c1021e19587090e160fdc8298bc8810302b4004826701020c64702868d1c521a442338ddf00520bf481e8f8d1b4e452c6b182f921060ec46808c5d185e1b84057843d00de021c03943b1866240f417c8f4b05fa3bbc244847700863b345e4844303661b8c7348fa90fa9020670286890e121a442338ddf05fa3e347778da706c611dc040804306620cac26b90651792147c2ef81b30c2a374c24787cf1f5203cc283866b1a120fda133c0ad05fa00245bb8a4d1492099c5b681ef86320be40f74267966e3ce434487090d22119c20a82fd1f1a3bbc6d3836308ee2dd45e4832b0366410c80b40dda1fa2db2056c0ad0012099c40f8009015a099c23580351c0a1a346cf8e2907620c647c4835701ba331405785d9087a03841cf86e100e50ec600480ad04ce381434483b11a66402c0044267806a2ddc58c8a4d16c2292402a90fd16da0c642178dbb0d221a246ef8267116e0e5c5ba8b2b20ca14962ef9018815b00240568b7722923312056c009015a207c702868d1b3e0374624848b830a36ca056cb1916c22cdc02a8f3921fa1a24056831909160d7c133838d072e1b845958073036207d407580e11f21099e699832705961b6c26d8266891710bc18c8b191e463e0c595807307fb0e5c72b86a6865f1a24853900e81bb402470240ad997645245b64081a1fa33aa01cc35b17bd00260408009015a34545c2818f0122334c5848b0717ee00a41988c8f0c4601746aa8747204e0a3c344868d036606d40058039060234ac6cf8dd3091e014c0798c3b043602fc06d8d2e815b02040048091091600d419783fd207a076c06e8bfb163a2ef40c780ad027a100e0d788d5041a02bc3f4822f016902b60c78a7b14ee2fac05990691c061c4c38c87151b8a37ac6cf85c50392014c0db81b5015a22b206ec0810012122c1978091006a0ff40ed903d06620374749840317122d2c09e842f09b61f0c0d78dbb01c21a4442b8ddf0b221cca06ec0dd031e00a470283830d42355481386910826025415a81b3060638546ef86771ba6177c27881050886255c253866f1a11129e19880430b5e129c72e8ca081bb) (ReplayFast.packedGroup 6 0x3b41f680931a190fb6192916717762fb40c78aa681db03b478f809317fd03b601a804306620c9479b87130e321af423380ed208a11dc17d836904b23b1c01240ed9e6e1c546cf80ed1eb63cda1e1cf7903660074013850307da0f0c5f88a7918cd0f0e7bc81b320d21c6438a8deb0e1a0f0c79e81c887870bf41e18f8c848b0bf47778f8d02fa09148a181c087db140c7bc81b3064a0fb4293913d1cb62eaa281c01d207a09cc2814527977629e462143ed864a0cc402190b70e321c54233870d07da3de40d987191bd61c4c39f8e051f7e2e9211dc6bd00b208ec36e43ed87da411209dc1b30275105621084148a0f2fdc2a88507180514966e88d148a0f0fec00442b385760aca1aac42106a9121607984848a0b006c0bd443ba07a010c19b83191e763de483a85350cc5027e81e83310086388401a8e6d075a3c3c7418f4b214244940ff820b013e10ea281c04306623de41cc8f4b228e0bec1b4903d1e1e057c6488eb10c0640742aa84f68a030cc418c848f1ba6041408e811509be0f8227ccf7905fa3bbc24681c10562085a167c2cf059a19ea028c3190e6a162417e80190b5a0b7c635805089eb03bc80a41d183a21ffa260c09116cd0d5620d8b7882d727f40b5880c827b0e6418c87c5066e05746b0801f0032010463582df05ca381417f8d5d0982115c348853f06aa377c1ff813c83e707cc34644f3864a425226fc04306ba01e41b7802505ae3e3219dc41b17e901f603e833a898b2eb482a8bbc88b344fc22c8d730cc511be0819048862314946fb407f97ea01fc60042f586360bd43c5407d8e261cfc03e42f586360f941f183110e2e0b5417a44258836345220fc41b17ed105620d8d048167106c0594403984a27ca0bdced90662010c81e81c103fa05f40bd43a78dce38220bdc2fb1ac605ea0adc42d02b5032e19880431d1a03fc0748ed901963d5c68e817d0552032400d884681970cc402182fb1ac60dbc1d380ca87fb0e8420443f7864a1ec458743f588ce1c647cf43ed88ee0bec1e1c3630711091617e8ffd08c62f1c26940b98d463d5403b80b91d3e09142cd43b98c6a0ec62a68008875f3b9473740d7863220aa04dc0d721220e5c04d438b9e3e332a11cc1af0535069e7ba80db04721a44344816d1a8634ac0d343738c2e11ba197c557003a1552183c1871e050ae615c805e857b0f540ef42b3805e03846a8429d884a107c682428f8ec610f2133c0e30bca385c3ee868f060e433212dc4230fba0c1c7b642439dca1d146c2421b9136049450941f380161a620d8d0bd2255056e08190ae828f0b0c15f8210827b0c6427a8f8881eb0c6421440a585de14f204dc2390d5102061428287035207ca01cc039226d013e2ac907e807319bc15386668013013c04080090072026c0488ce101222f6418c83230836372c21e80e1073e1b845ad409b809e020400480390122332c5ec8b6700520c8c2f7404f809e026c893808101ea2c846028bb1085e02940c28b5b0362090a07ac04f013600e40408009224e0bf41918f8d1ac6420c20d914f067e302c7478712813700e4040800901ea106c1a187151b3e026a07ac0390102013c004832308363e048a787130e7e03d40cc832f028e31da07ac0f51c0a2e4207ac42f027a056a04bc2790191013e04b80390102096c0048323067e1c4c38c87110e7e37ac384804f16b6086c5ad82fd06463f2409d8b210366021c7df8bb0809f00e4004808104b6025c191804f17de021c8a78c64809f0bf47c68363049a0c8c19f87151b3e1c4438487191bd60e3c09d901707ea06cc2d1829f01ea2a0c5908087176200b40c28053009e073207ad14f11be021c59f4097810200e404b825b00122d6c191833f0e261c6439f8deb01ea086e5f7882d16f903d6021833116b63f245908bfd031e06bc0e4850112f9025e01c80090646096c19f87151b3e1c4c39f824d0102026c8a780f5006a097c04b837281eb3d74632409b964237445fe4097871e0c8c19f87110e121c642338deb0e261af4021833105660bec23b9045012e06cc0e5821904360fd4242809b05223d0437886ab01ea3fec281421b8526099c7a1409786460cfc38c846700860cc417d8477208a13e43e78fa91ba6274c504899b01e60a3c10d82bd012e06d4242829d0de10ace1c7804306c6358c80b83f5004a03cc0998dd30b6a06cc159437397de38145be432f9e7a3dfc5c542b3853e072c10c8f4104cf1bc46df861b0b96137a12fcbc11eba323212dc039083600220f7c55d0ad1051e217892c811b106c793408180720024040809103de02345928bb517ba00b40c28f81028e1c4c38a8c010d62367c0a4c44d029235120f7c03901020244004808d164a2f740438c01031e171a046c0090a4600e2040c0390012023404885230102096c5198a37162e106c7c082fd0e321c44233825f03de2c6a12fc70901222c5c17e83231b4e3bbc09d8b2308ee421a12dc09104b62e9c7c081852009096e0a38080848723540f183b8828f0bf420d8f810e3227c46f58467023a369c7778dd308ee06cc5e48fbf176504ee7c6908b1ba502060cc8081122e0bfc198804306460cf438c8deb0836161a046c14708d6126c01a81410072002404880870a462c5c20d8f810e261c5434b8d9f0e1a090c5e9842f1f120d5c71780af1be620542ec838b0016))) (q (ReplayFast.packedGroup 6 0x3f140408da705ea459a040ce050e7e1c4c7bc81b314f23f1404080cb9f4e1baa040cda720d213e4633407f838e120203ece050d1a367c53c81b3030a00a4721908e804f0c941fd8338800b001401384c101220074013800516d240dc58b8e5b1689009e065807d012200145ec808115b2009c03f818919bd01fe048807e819701f4048800517b244ec627409f8132459a040c091000a01f41c58bd880ff0c9472d8c8080fb01fc00e8091000a009c03e8bdb01023874628910114f23a5c5428740810300a400e809115b6118c89d80af18a20eb47108e6d10720d5c64d8e051f1603840f9407d80fe00140408e1d00f90206192807f01220014013846300fa0eb471080811072324437d916717862f745db842706860aec0dc8fcc81030c945368e5b155d01fe00e8091000a027c0028081012201fc5db8bd317aa06e426e834104761c4a040c01d01220014040809f999a3c7c5ed4081800a0c94048807f17a62edc83487190e2a119c3868347066a185434f838901b20d8c084824680ff0c940488e5b1e3e31f203ec0911f8a2edc89e8ba6806304d4553400580fa009c0028b210062148c5c24031804e01f40028b21169a3bb45c780311e3e07f45be403180fa009c0028b2100862cfc79c873f0e262d347768b8f0e6a2e2c6fd81b31ef23e045c24005800a0b5c1988043000a007418d86eb006a39b4238809f207a3de41ac83a70786457c0d48f5705f60da42bc8efb04b2167402382a920f2019443d8111172e03c41dd857f064a2d72002c0050a0600c4303903d04e60c6c021833101de02046e98fa907ca2a6c024807f05f5020600e804306623b6404082fb143e0dba018d03d000a09cc2818043066200c4247839f1e96451c17d8d63210500c60d58005207a09cc2818043066200c4777807f02f900c600e8031036639a47d484fd07a23c3c230403185e60f32002c005040a00c41aa801d019604440adce0d1b75044659183f7163500c6002801d040a3de40d982f300623de400e831b00860cc481e83a50d7e04448a38cb90ec60bec00d83510552057c64886fd111e18140ad858f0aaa0ab40bd8549081900c60188b1f1622061c82b403182da409c01890de800b081400e83310356087c1aa80051ba6123c08e8115172e2152122cec112c1087e102801d1ef200160d982f3065a087c0028b7f143a2a9c5a44205803a0bf4777848d1f1a3ff45e383490086116410283611ef216740e082a920f209146c1854f02f60f8c142812508a90f8e0d58702879b0eec58f8b11163a061c20d85b687772ca40b6432d843e409c58d42f3864a2c8c5a0832d1aad087e19e90570e262cd439f8fc9077505ee5928f1f170103b6831853a80fb01f4076804302f61cd410f818f05e6107c80342f3a2ce3814191868d1b3e149212fc0351c42010c198903d0a5e14ac17d8f4b1ac642843ac421f97fa345421280290f2d05ee03e80ed00860cc410f8551001218d412f831909d20a9401a879305b20e9c0bd42d99f521f3c0ef417b8aa2002401381b302f60bcc15182d9031e0ed2152c1ad1e7a0a760cc88d484bf154400484f3053a0cfc3898e7d0a0d087e03e8331207a009c17e8eef0912087c18c912105f20c5c0d684eb0bb6157c2e780c112a62d6c0fa86f6843f01f407682fd1dde11dc2798415067e1c4c38c825f0e7e119c7029045180507f6710843a81db03b47bc81fd042e14dc8a241fd80fa03b47bc80430e6a06cc0498bfd0702342a076cf79036601f4021833101da13e41cc8217074e15441798f4b1b06175416c9147038213ac0fe8561086e087a076c07d1ef206cc07682a505e60c9416c818f20ad0bce6018d551a350b667e28bfc854b00d402183310dd611ac17e830d05c63bbc7c6848d06d207040fd8d830546042c2a98fbd1df635b46888f1f180903b67bc807d035a03b41d385511e7a2352076c07d035a3de417e8eef091a07044b682fd1f1a0da477783310aa612cc255810b085a0a941868efb05b901f6076802700fa0b5e00e803506361bac7368471013e010c198903d22be0b5c23e82fa85af35cc3ab849502ce05940fe859d035207c203ec0ed004e11e429f801d00860cc481e82d905e60bd403e8f0f06ba01fc7a58eef05f6012416b836f00d2082c0bd42f5864643e489d8c6e85e740e48b38bf085b30c6c00e8043066240f419283ed00fa3c3c1af835d1e961d641e483cd079e116c17a850d03563e9403f82fb08fe0124098407f866240f47878f4b073e0d7c3ac81790102124426f8dd303fe379203ec1991e7a0c6c021833102fa3bbc17d8d63210601f46e98e691f5201241f0407d9ac60c6c00e8ed906de158c1cd8ea707c60b6421c8413085e01f42aa85bb05e601fa21cc3df09f613fc46a43e39f1210e4012417da07a0cc418d801d008605e42a5801b0102374c7348fa90a022d6441b83e315360e6c02485550c0606ac7688f2c810300748a38f571a3a05f42b083d103820aa40d581fb0546181c07780808a97010c198903d001e3e2427e8d1d1cd10fb6192916707da2eec09a8baa8a7f11e4293cf3d0842401a23cc0ed004e11667fe82fd1f1a0d2400e903d066211e21e1ce6d08e20cc418d8359008640f422c40ed86620c6c00e8043004e3de40d983c3006a027c2388e6d0dd60e9c8af8f5705f60da412c80250266) (q (ReplayFast.packedGroup 6 0x21c59140b380fa009c0028a331ef206cc0598b1303762c440fe807d004e3de40d9800501662c4c0dd8b1109b628cc58d842106861c4c38c8dc51bd636143be81cb0bbe2c9415a8148816701f40138b231626001479b871908ce1c4c6e283251a6206e4822849f20ad01f6013807d05fa2c7a03ec0270b4a3bbc23b802700fa2c7c5918b1d21f202cc58d9127033a2c42059ceef08ee00141a084170e321c4423387090276423203eceef08ee009c0028b1f16463de427c81b31636423421083f480930e8c2014027804e01f400282ff0092063c0598e0522ce0e0c6aa87470d220c0c18f8323012a06cc01b8ddf09e201a4221810905c200d425040b3804e01240c7809101662f4c1758db317ba367c38a8f371f022f6c7b18bd48167009c327804980fa02440028bd70052381439f90271f861c4c1918dfd19b63e9c707906919a2177c66e84071991009e02480cb000a13b409e8027016600d471081db01b2097c004818f05d5036618c903d0662010c6e9811d020a0454088880b0eb21cac1f040b3827a032c0c78005016606cc6aa81c920ae1b2419186bd098902ce00284ed009201f40d681990196063c152832f085e234409e83310086374c7348105023204443e9837d119d009e09e804906320cc402180cb031e01f400284ed0aa2002431a84e9004e00d43c982d9036602cc0e686c91bd61cfc38c8e0521f20cf2059c04306620b6415a83a70769009e00284ed00fa154400483310086063c0cc80b30366355400284ed00fa154400490f9067a03645d68027176502ce4a087cf1f52242c320892c80930cc402180cb031e01f400284ed016600a46aa8e050d42459c7c9838303661a4439f82b506060c8c6fe8413012a374c7bc8ddf0cee1c4c27885df0c8e04146848443001215440a28957094e1e5433482fb009237720a2d06918c102ce065818f027a02cc803413d8196147c7bc40cb80fa0014198903d01960c6409e80291c0a409c7e186910d1a1cfc1818dfd1bbe38a438985df09e20d0c22184132032051401a8e2112ae076c1ab835d0a1200a461e80af087a3aba0a2ce050d1a367c3448d2b0d221adc014902706460c0403e8f3d167a355c3a38053036600340058dd31ef205140798eab187104f603e8a7f01960c6481e8331000a04f4710815f08762efc5fa833b06463c9c221850b12ad057e09e814100fa02440028bff064a3cdc38987191b8a1af4233809f177d04f603e80cb000a13b40cc8f3d027a0a940d6832f1ec610bc19d88d0827b01f400284ed0aa20a92065c0cb027a00d40ed80051c0a1cfc38983430052409c6fe85df0d2237ac1918fc300fa111c0af81791a063de4719814882f30e04065415fa0d2343209ece050d1a367c3448d2b0052409c191833100fa3cf459e8d571bf206cc0058dd31ef2123c0798d031ed230e2065c07d177e01f45f6813d01962ffc00290690e2637140a08a7d150229fc02c84db1b0a1714698877d0bbe17ac2f18bcb18020b140a48bf5059e408a0a4d03d00863de40848c730c4210b43b28def0a8645ac20583a3178e27ca065d0690e32119c38986bd1b8a10840a0807d01962efa09ec07d0a4d044618c836f0092200a07bc02b1c8e014a06cc7151b3e1c4c358818f005a0522043c027001102062c4914b00a101f60028081012201f40438da717aa0c8c27680d9033e0cfc38a8d9f01ee29a4536818909162e9a07bc00509da024403e8081010e369c06c8bd517a60d043898dc520961df206cc3b117b9021e03e808121f20244002808717b62f5407b8ba7006a11ac0888bd31f120d5c7c080d9015e1c4c0bf880f176d044603e809101022f540888bb681ef061406cc09100fa02042e38bd4810f020404380f705fa3bbc0bc848d08ee3e3481e808100fa452c06c82f90a0103de002807d01020bf427681ad1dde123423b8f8d207a0cc4021914b01b2374c3e78fa9020a37941b7856f1e6203dc2dc866d212e02cc09bc245129103de2a980f6822300141c7834121c61c4a040c11101020bf477784771f1a0d8c7bc81b31b4e1bac893807d000a3e9c868871517e21c341c4411181020bf403e8f791b4e3bbc0d9847709f200148688bb317e20614700906881b306cc00284ed035a07048a18005119643440c28bb28103024403e808117b60c94002833d176e445438981b91fed027e6988d850b0622c404f904481970c9404880051e4e06e46c28edf208a17ac04fc13700fd0206040807d012200145368a69063231ac5db8189174e00b40c282230d7206cc221908f00320b92040c07d01222f4c00290690e3237ac210809100fa29a4536833309da02045ee854d0c421d940c6842d12fa0c541d08487035e17cc7294081800a41a4389835b0a6101f603e80050052017439f8713010213b41a184270012027c2a687370679027e04884ee80fb032c03e846b006a0204084809f085638846f491451f1242246128349040e308204fc0cb000a00a402e873f0e26020404884ed067a027c1a18dfd0826177c85884211c1e333a065c081000a00a402e873f0e263cdc065407d9f8a02040028109019601f418c8399042e37a479d853b09aa423c09e803f22a901f6702873f0e2601f404890691895032e702873f0e26024427690691c1e027c7d38ccd0852338a040c0811c0a1cfc38980ca8103) (ReplayFast.packedGroup 6 0x2bc1ad802b071213740dc813502da00f412086970d7a3b740444135871200d41d683e30296021c04840038006051403d8134800701cc0738003059e04d6702868d1b3e38a473683572005000e03980e7026a0d6c017806121fa1a4434682eb1bd6350c714810908e239b40db81b900063d342da81f3046e00441d2808f01a2093c0e28258826b04d470286911a860c142da800d0d150c16705819e826b00d40a580e71c0a1a446a181350b6a0034795413582b20632001c1b91f5a000c7f1402d80e600b416782cd01320f8c0c2915b0d221a3435b8e2906b60eda016c30501660eb40398389026a00b40c28fc703c61aca182c07307f2120c06580ed01ce00a402f86910d1a350c71485b5015e0c12241c07b1ce90fe61fc80d9036e3a6c0cf43f980e6010c19881a701b206dc0d580e722b60614348868d0d6e38a41fc8ffd06ae0eda1fcc1b701b206140c6819910660fe46aa401580520cac1c78c4500ba00546964481889a02ca23ec4191425070e0e1804a8207040c07e810102c602e2056c35b015911e62f385ed063d0a5614a823a88eb00a41028e05015e10f4037868d1b3e38a40258089030a0d5c80980ca88df0a640eb446186ae109a22cc0e306b6353470b40cf87160ccc20680ce88ab158c86543c787160ccc20683c688a3393412d813c8893136c6fb44478bca3922067c35b015e033a200c39f062d029620080a4888b09a4150443b89b606da1f4c3e9071110e608b8fc7033910de7148426878f0d6c1288ec9078d0396072842688530944111425f8176097a213c02b1e110ee600e83b8877b10bc1de407187d601c2212c31508a110861949058876f00bc1db441f86be1caa1f8c0590ce90ef62a78790869b00d43294259869a09621d4cca91ab2255a0b4c423089d05960b28e7102d108461ad84230bca0842132c3a907e108461c982511d920ef207bc35b01c601cc07b81e30d221a3487e86ed1c52022c457808f015e07cc035834305d60e942f681032222099207bc07b2211022e03d808b00e5001e00381b6819f01bc07b4045808a0842002c005019d106e002848280f7001403d4353800a0d4a20bc005205510560028516881b00143dd4407800a431a201c005148d0fee0028a4887ef001467e43f5800a33e21f6c005149901ce002807287cb001453843e3800a2f9a1e8c00517c90f360028ae68787001456643bb800a2bea1dac005153d0ec60028aa2875b001458c438b800a2e6a1c4c00517710e0e0028be88703001457e437d800a2be21aac00515d10d460028cf6868700145b94341800a316a19fc00519810cf60028c88867700146784339800a33fa199c00517bd0cb60028ce8864b00145704323800a339a18fc00519d90c0e0028ce485eb00145f042f3800a33d2175c00516dd0b5e0028cf2859f00145ba42cd800a33aa156c0051a010a960028c2a848f00145594245800a303a11dc005185908a60028c2e84470014604421f800a30a2102c005184d07f60028c3083e7001459541d7800a30620e6c00516e1071e0028cee837f001467d41bb800a2bb20dbc005168d069e0028c82833f001463d419d800a32120c6c005190d061e0028c8a82fb0014661417b800a32f20bcc00516c105de0028c4882db00145e8415f800a32ea0adc005159d05260028cc4828b00145b6413d800a2dda09dc0051495045e0028c56820b001462f40ed800a2cda06cc0051881032e0028c54816700145d44099800a317204ac005154102460028be2811b001453a40878372024a03ec2a901a10126114828280630d6c73d4027a2d60122003c18700610016013800509da024400380b300fa290c5228099206a04145b1831918d613d203ec0b306460c0c003807d004e00142768095010e02340408a51170634a459d8e2101b2109c12f8008811b025418c808d000d0256059831f0606001c03e8027000a032c2098355012a1f14021903d1b4e04247bc80ed042a10341d0813b149e2dec5a48b2d084e34a40d38b8116722d54162811682771084065411793e63bec0a440cb81660c8c03e8027019601f40138005020a3de40d98b4906861c4c39f86bd08e9041678f807c81973c7c5bc40b38d2636ec03e408d82120e646db853b1ef1001e0438027000a13b4003831f064a0c8c81b8b8710ce3de421081b316fe085c1cc80f509f2189430f8f4b035e070470484eb05e605dc21b8ac0800f021c03e8091004e001c20d8421084e2d945b18b6b1bd203d405080b2800f021c003807d004e00142768043066240f40468355084e002418c80bb0aa2154c0eb82f90dc2358c059d0830775023603e8331000a04247bc81b302da36ec21e873f074a1122003c087082601f40488027000a2da41988867083610845c38b7f0212386c07a8785169e11bc0038b32810f056c03e4049881a102c1d0804880fb01f40138091162d01f61988027000a13b403e849b016628cc58e8323010e032c58d8319162602345888e2101b20cf420d81b3037e097c38987191e4e00246e28deb088618d46c281cb12ae200465485df0fe902361918005089a0232065c07d093602cc0438519004e2c745188a35162600141a087130d7a37141c784170646136c6988d85107e1df408b84450bc600541668edf0e5e06cc0db877f1ba63d1c2424087804e2c7400284ed0aa2)))) (q (q (ReplayFast.packedGroup 6 0x68418281a6829b0cbc2dd8d6d037e0e0c0b08158829705241c18e9b020905161998e970195039e07386470c82251a0a1c02f03723f8a03fc73f1b8a018483280d31e39003603f800d0a35036608b80d902ee02641c7837482771d3c71587fe82730cc481e8e4a826b0ac44004103866a0d6207dcfe704960aac03440f79c124392073c9110c72243a072c41f0632139c200405f80be069a03ec54f00f9036e2cc866081a30d3419b8e2106ba107c16a84a30311033e0d78164818740f40ad407d827a02fc0db40139a560e5c849801300f9017e02f86911a863b7c0998ddf1a62354c221816e817f0cac1b940b981721f944bd838512dd02e605c87e306fe25ca05cc37906ee1faa058c3190bfa3e62044c089075902ae07681cd06a63c0a044c145011243f4175408981120002047c7271b0902260a2835b003a0d0c1f5813b08060eb4071802f017204f470b86910d1a1a3c6f58e291a9611443b281f3071a01bc353876f078a022404782970bd617b405880ab01f606dc35686d30dae07940da8181039102e600e825b068502b600e8000811b18dc410408b93ce05ac74383eb184a028c4fe880d117208841c389f107fe280414f808b0af615842cc859513f207844ff8fe90f021dac24e85a113f6126c24b8f6e81173a1c2158ed480ff1934210406d8326407a02cc64713ed01362b9856108ba20e200ac5510011004607186d0801710e416b4003833e39d40bb40018002000c1998145059a02bc005832d09ae3814348868d08ce350c6cf874d0646446c0af82fd1dde069c23b81b9034a16d45e48237001a0c0c3b18474801702bc014800b02be00f48a4804d060619fc39f86bd034e13740dc81a507e608dc147400b8636069c89e80cb0dd6021c19140038002000c00883d1075a0f8c26b80af00560054005816d007a0e2402c830905ea1d8c11b804d0d763d3202bd14905e9002e07f8331091e06cc005809301220bf43758eef061a123415480cc802b0d6c05783e509ae10341c580570726094434e86950d3638a42338d2b16ae1a0c3918d3d02da2ae422383c5077e03cc6e982f50706177c20981b3058a1d3404882fd1dde3e3423b848d09120dac1b48521036218547ac86688023000c000801106860b3c70b90fd0d220bac6a18109002a07cc3b18c59036d005670b868d1c521a2469586911bd643f426b80e30ee200bc3a1835b00aa0e4c03786a71a7a2d5c044808f052e05e40558dd301f606cc35681c903961b4c0a14011802238141ad80e321fa1a3416b8e2904a2109c8778228802300540a08029049a004405b806d09ae38146fb86910bd6178c2f28ddf1a863b3403f830503723b7c28a8f4d1aaa04e4146823f08a61bbc372407f9c0a1a446ef8ecd08ce37ac26b80291bee0b9c198848f036635540e481cb0432060c03f852117920a4c30e8dc11e8901b619e90fd1c2e0cec34887630063350c62c4011805a38143468e290d22350c14c835b01c6109c00888b1048900b60148294802b00a400a80991c0a0614057835b01c632aa00ac01501fe00b401881b30372374c18240319c0a1a446ef8ecd0d1a38a42338deb09ae00a46fb85e50bc617ac7058d55039608640e48183030a01fc1da83b10a422f241ad80e3084e0a4c30e806d1c2500b61a080e300590056705846f0532088c0c290fd1aae196c10f40038002000c00a83ad035239b48af8d711d3a00d404683e5006203fc074808b02da0bfc8a482f5074a040a045c0351cda11c40d480430662052c6e983a71eae0f2c65840318716033c128818f0d360244341814b1be600f40b64015875a0f8c005c0b3030a02bc1c48ee91f8d000e00182cf015e0d6c071902d1c2d000e0008003035211c4736803506ae07bc8af800b036e038c01784dd0372385c348868d1a8638a40d18011026639aa005ce9d205206a40148299001613740dc805d072a1a4433f8d43034600340998df902fe44fa005c305048a43f4198848f05fa03fc074819d074e02e2001c001001603b40018e1680173814348868d1a8638a40058fc7002a3d342148345022d002e702868d1c52367c06c8185015e0d6c071814d0016109a001c6911a863f1c0db400180060004018832d06660b3403984d7028a015470280290d221a243468df71bbe350c71484791d9a110c045815f00f6056419182fd081e0d5c21380111162069a045cd3316ae402c818838d06060d8c19a8109076501f606d80c3017e094c0798e4f057100c603e83e300fa0f441d6807320ce1d2c6a58e2d0e9238a46cf87450e16353c2f6808b01fe01ec057835b005600c405680e5078a104c17a806b00160c041c6821501a2185411b8df50386098a045c25106b6039412280110b6901f603980e701160b3c1fb85ed1c0a00d4346868f1c52352c1ad90fd1c16094407283c505ae05f4114806b071a042403e8f78811701cc073808b0686135c2f68f1881173814348868d1bbe38a4833803506b643f4705825101ca0cec19f823b00d604247bc83a500fb011c03e400180020ccc1f1807307a202cc1d69067015e0d6c3a48e2901150006039802f00f6000409a80f70131000601781450196106c0308185015e1a4434686b71b3e38a4000804a826b01ec017807300c21a446ef9067005e03dc1a0402d9cea0cf2001c02d00060f8c19983ad00f6) (q (ReplayFast.packedGroup 6 0x185c1ed886e800f007416780070399027621785fd203207cc0a181b6809f17446a3404982d63a1c4f3404581c20562013c47308ae06b407c4005809200140138335008a0e642158de91e960c642ea862d0416360c00c804306e2309416f82e507be13d417f84630c1501260138217000100160278073066a009c000842d0212386c02481ab0f0a00140948123058e194432a829b16a60952002c335004e00041cc810b0212013c039842d1c361e1402481ab000a1f2402780491faa06ac2168fb90535001600286f7023e192c1ee829a809f04240138001009203bc30082c51f0640740278fe080bb03dc0e04049809201741a48109085a422419a8035008a0e6407a8e1b1c423d2c30f809d03b615e409c8473087e033a04ec34901423094103803f0af90176084842d004e00d4736833500020e6470d8f891e96187c8964049885a042477a8045804e0002016cf112251009e02e80450086007c04e8089005a009c05c83a5024a0772016c05d013a022400e804500862aa40168324804f0424844809d00ba0224022803f0086007c19a8049004e189c31480fb01730074062802d805a02e41c58211070502e609980290172017c18240c5829a0cca024c0c50c520424022801f0c4e03ec6ce9089013a017401f8041008600dc00e8089035a0514099814b084621540788147009211540458efb06e225fc4b8837712f10126024855a81f70e9487a40f9865e0d4c14e40c58212011401f80431c4e394204ec045007e010c08485fb1c3e027205bc15b078d029600e80f8813b10b477e405f89b642a202ecde9085629641cc8045007e010c084831906e230942b184f50eea0f7a022c109211e01141cc8db7063214ea022c1090112017400e908f0366044c19a80b701f6011402f85fb085a1884186831508162f1c04e86590a7a029416e82df006a12b2052c3150972029417f409d808a042419a8113211e06cc02e8089016e03ec02f842d0c42102c5e382330bf60e8418685a70266007404e80f1024631cc05d854d13e63f5c11e409d885a1e8c1628073035e10141b6405f803a329c045809d035a06bc02f812f0fed017e00e80b9006a329c09980c5050a047c02f80af0846205c07cc5e5005b00b41e840c58252048c1168d211f7a404c26380af0f79027604e8123045a0a24164409d8dee0a0c039408b8b161822022c01d008a022c22a8efb013a04bc0948fa10535027619a80b70266022c022805d003a18242cb85610aca157422a8efb0c1e177c07d8089211e06f4089809d082604ac09283c7015e056c22c87bf0e6a0c7c2d88322813b042419a80c5035a09fc26c89f3061a45ac204881322ae02746c0825d08d222540df40c5818a0012045c045016e04cc02e8109003a17ec216830d0742422477d808b05e202ec2a689f303320d4c0d68833018b047c14d408b858a04a411c4045816e04cc084801d211e06f4089808b085a18846f790890cce0ad416382c5017614bc2a68045035e0bfc272408b816e022404580b9863e0e0c14c81fc811702dc099908f011604bc0918c130a661292045c0b70266042402e833501f6007484781b301160cbc2998703035a06bc01a846b01720a14092816900bf0cb402f8332817300d40ab815304b241dc172830d0821022e05b8133003a022c0d780f110ad022e02e8335016e03ec0458287024a156c4b186491309022e8478d6d0a72042465b80b70266017419a80fb003a06f40d98113035a00d46c5808b08d613440bf8157050a04943bd84231aa60cca045c109066a04fc092811f04f602e411a804505fe022a05cc14f041a41dc1fe8078816f017400e908f037a04240898aa9074a393487a807518fe006c01180771d8a031405b80d300f61ce405c81ad04da15142398167045e08c40b187a3065e03e40b08d6d07fe14ec168816a82c30c7c071838281f311cc172859f081e0bfc18787670af102e60898109211e06f402e8aa9074a43d403a8c7f018a02dc03d80d31d8a01dc0118e4d003a03e414586091df615842c581eb017206641a988c5010a233205cc109022601741d290f5066a369c0508409025602e207ccca7044e07a40f382250af230841b0843306a61f4c46b838511990316091814704921ce205bc3a518fe2aa484781090226017487a80751d8a3934044801d066a02dc092811f01d20314728840900e606bc307853b0a72028437b8eef194e0b4414d40b784260e9487a80770046006c03a80b707d61ce412480f9035a09b42a2847302ce08c40b1813f037e05641c1413f865e432444d40f9849a2134412829101f21abc37c8f41027e18242cb8efb0b1621244288859010619243da812b10a904fe426828b10b6329c322885880bb042400e85670ade15c42af83a30c4e41d43b28e51025e049402e873904ca174c03981af00f6216c42e884d08f218ec19c405d8746189c7288125025e04ac20981090ae2159c2b7855f20ea022419a84110eca1f1400e908f20ee0174012803505a606b44278133887a103202ed0770ae2159c2b7855f20ea15b400e81bd036604cc09f805d0bbe183c2e983c702b61cd41b585bb1d8a42740f3814f0501056e22c814da236057a02ec5710ace15bc2af90750c4e00742258237029a369c02e83d102da0e2c1c482cb007a00ac03783f080bb00a402e86911a86) (ReplayFast.packedGroup 6 0xcc0dd8091167a10bc07081e31ab221ac1eb8070806701140068e9d09ee116c2368463157e01cc00e800f07d600cc01c842f1ab243c4038856b09260cc406d40399d3a011427b8463033100ce100820f032e1bca006c01d00720134019824703760df400680c2809b003c026803900e600741f5804508e20b54236845b157e10bc038814b0b5606ec1be8a23018501c600e831d085e052c15d809503c626ac4d489b3136a01c409683850119025604a8b3d0eb216c409389da80e326a432b89b6809b00e42d38033085e3562019c045063a143427b803312ad00e6022831d009a44d423185a7099a13dc5208db8801f0114007804d0b4e44d423184f720663a7401a8f0f099a416a007c045063a0074039800f07c640641c5809b0711003e0388073003a051c1f58045063a040c68f80b1001e143427b803391223c3a007c3eb003a02c41ab831d088611c422d82d505b6003c21a8e8700720e740ea80d302b200cc4f582ce806705dc80c803300de075a01cc35f1a3e00e478640b19a3e0c741ef903301620e74236803983f2170401c4147808a0c7400e807307ea024480c82a502860632022c1470bfa01cc0a68ff5009a0014081807105ea03dc02281c68207040c039414d803a051c2fe85f5029a013469a82c10bfa00742fa8147029a013469a82311b2201cc0a78071057603dc0578804829f17f41c180e1018e0f74002814a829b01cc7f7814d0207040c09e414d83be001431541478bfa0f54002814716be052e179813d2292040c7fe8148828f17d42fe801d000a18ac1ed83d50c0601cc73681f50356051c1508254828f01cc15d814b01c22132081c1bf008a0e0a068c17303350136002804d01a2118c26940d1809a0c7474e846305ba13dc26783d502ea06540ff822f01a101360268073000a001c23182fd09a205fc02d80dd81c2037202dc2f500b605b2026c4af063a007402685fd0f3e00142178038809b00740a384bd063a0bf424c804d041218b40818630809b007423b8d1309321f340268d6d03be0f6c0638407029701cc15d83e3000a144417a404d80e60e0c09e8149055a0384194804c828f12bc23b831d09c6122424383911cf21d040398147070604f40a58148828f121c18e84e3072212bc2d585730aea122428682f700e61d0423b8007028e0bd40bd814b81c2013602682ec828f0c7403883d512ae06aa0a2c4bd09620b820a0c1b90056072436486cb0d7a367c56188b08277451c0754139897605d4118819a8223242c323893e817302e4000409f9f8e027a009c0050025028e051811082270cdc20f410da07a09ca085c1070641042681e82f8819b03fc06640a7807e029a080c3370a8103ee19b854681f30cdc29e40f7800a0baa07ac0ff04c903c619b8f7681db010c40540eb80860cc417d40e7805601843468d9f2036014c1ab8e6d06a5039618e8e5d06de3e6c1a7831681ab087400340a981ce02a2068ce5d1011033e3ed837b0fb102ae28784f7069609d46b640a1889e0284321863d0c922792050c0a10c82191c51540a193c218e44f1409d931a263c3218982805b00d40164097882e0c0c1cb8204811318cc2ea88a6809f35b40ef83d9009d02063bd80810c8e190c4ed408193ba1924512407f821a07da03ec5e90bca2d6a036c0af103101461358096809b3aec3804027887a0562009c11f08fe35dc1cd83e0800f0eb40178013059e022400383190686001417583fb009a06dc26d802712ae0b94055801b00a2420c0bc81d103e5009e0268089000e0c6400982cf066e01b4217813d075a0d0c0db84db0fc201cc077883707f60fb422180270ee210f403b908280db001c1a1843b009a022418c8f2303e60eb400282eb00da07440bc406d809a022418c8f2300260b3c1d680050102073409d800706860fec1f68089009a13c4399844d01d9004e044800706320eb41a1800505d6013426b806d1e4607cc3f780d50ffe0b2c34481791e32177c84d801300e501b603681f3000e1464044842f0aa60d0c26b83ad000a0bac3f780d5024a1e1a036c00505d60224003842f027a185c28c855306320eb41a1804d073e42b40758e6707ce1fc44c4826f00e501360028007009a02241d6806d05ce0b2c1a182eb059e135c7438367063200bc3f781f3215a399c188842f0aa6282c09e406d82f20eb4044804d000a001c1fd834305d60b3c198804309ae0c6403680090c6a185c20e87e109d2285403987af07923ea43f781f321060404282406d875a0224003802f06320014175804d059e0cac1a183fb07da15442a982fd05f210bc777807f036e11dc396404d875a001c00282eb07f60fb4044833701a203941e9835f06ba164418c81f3005e3084460843d062e03cc02682f91d0e06b4429404d81da001c1a181cd060e06da006c4dd037211ec0064007800e02241d6801d059e01cc18e809d027a06dc00e82cf000a0bac30b832b000e01cc04483470ea61af48488f4d221607ca003c00701120fb41fd80ed0c0e03bc0d4804d00da318c7c187590b324092036c089000e03b40e9800701da06a4002801d011203bc7ff813d063a181c197846500da409486d80c10e05001e00282eb003a0b3c1fd83ed075a0224003807d08c60014175831d0142181c07791351e1e1e32050c14100e613dc07081e30bfa36843aa813d00e2))) (q (q (ReplayFast.packedGroup 6 0x131c00581310152144c0c29013019606b441d400b824a002a018c6350aa600be443889b0c722272016c1111259002e01689cf00162742016c02d13ea1904501402d8c760162013c0030aba159c3044025800602b2011c3d105ea0e240478e3a801f000c06f40098006003c002831b00120c3401180250266226c32383aa804b000c00280092076363c15740238006003c002831b00120c340118857026640ec07a8d8f01164352011c00f000a0c6c186826f019a000c0998009004636842e6818b20a202e2011c003113a19041d5400f8006000400180050636258c0d68009061e0c34078800f01a604cc0ec81dd207603d403b8d8f04de09b423980f91ada04e41b2400f800a0c6c4b181ad001221e413f827b13ba003c0d980170052354200bc003066617941e8400f861e0c2c0808e69001e004e0928080801f010c09c875f1d650036006810f0c8e1904514400d821e277c31c89dc801718e44e64003801a00140018319006a3884009800f002e0c54005835d05823b641b780b5004600942359121004e154c26586e103e2261a013c2c10006002431a8fed1f7a017415182bd1ad9009600182ff0aa239040244023a24e04ea005c0170626003401a80231b16001c007800b00260c640028003005a0b94788845f1a3a154400a80eb0c6a358c7f68d59008e41e4789804e802f003401a80231b16001c0058e210632009401682e50662117c00b402580260c6401283cf004d00960098319004a0f24013c067062d00961ae8023000e003c0058013001a00d418c82c11db202d401280791ea645c40838130804b019c200402380c6004a007c00d000a001c0118043001e0092011c00d006a001c6c58023004b002c0c44023801a00d46c583370026388418c8005000e000c81e912704be0d340048635075204d40118d6305de428401280f902261354172815102aa26144c488d5082a18dc0c780d506a1008e81e833701d603b429a80178eb23d2a009c00d1c4200d418c801300860cc481e81db1cd2008c7d4801701da044c3bc40178026374c083800d224e0cc40218e21063200140018551002a022428e82d8802700340038005001e002c0c48741000e00ac0578013002e00f46e74017800e000c19f817d1c0a1a443468ddf08ce350c6cf8dd1013e067a005c0050015003e1e6914907850036002800d000e003c00b81851e7a02cc08b8e0522921a440bb846700860cc47778f8d1b5a11dc011809903662f2200bc007015e0014006801706620cdc02d911b02fa05040cf4017801e00140068007002e0bd402d80431dde3e3423b80230366024c0e480910d8e36b43858bc907c5008e00280691f5239a40514017801e001c057802b000a3814348868d1bd6367c0e4804b036600dc0348fa91d1a39a408c843d014620243d987bd09920662007c00d000e003c0598005030a016c17e8091089a06641988043015e014c0498685036619dc73480691f5212a408c80a3019d003e0578e050d02446c34681771b3e0bf479e8052801b000c003800506760f441a0818522920cfc06e8073001a003c17e832f06a2035c013400f8006001419d800707a2452419f8af106323e346b19083087a05641a88dad02121b842a9400d8006001c18c83d10682061406e807301de001419d9149067e0cc405780090c6a107400682fd1b5a3e341fb84e91ac6185c84184e0801b0664496812b0fbd000e006801d005e001c00780050052015418e80af0062002c0019083003601ac01182cb007a45246f982d70cfe118c34b86bd002e0b8417284cb06ae0ba421c4023801a007400290ad1cce420c011801b073e153c05d831d02f605f40a484630c2e0b8417284b51b6a3c342fa80f520320304039812b0576201a001c00f005210f401981d700de0184001868d06ae10da019c00f087a00f48a48df3043e19fc037869708c2000a005c0c322920d52001c00f003a39b401480610d221a246a18d330016402c001817c8063003401780bb021900be003800f001a0c7419785fd085e4064057843d01cd003e003800f000a004e02b816c801f0034007801d00860cc41018013000a04947d48ed901c9004e007800d04060cc42a78383003a0f8c18e800509d20bd430b8013083a01b2007c0910712007404383e2801b003c00e800d000a00bc0e98038805f00cc007801d005e00c409e402f803a0014007802f20e60034077860700660b0c2e1834b007601147e8403b863a0c540604033801a00bc161801d000a003c839860710e600cc01c803b08c63ef428780ab008b09a4856843c80730e0c17a83e3071202fc059402f805e00cc01d802f006600e4007800d0c0e35b41ae835f226a169c7de81f9192100ee0068607001e0e041dd876880670034077860721d244d2017c039001a03bc007801d0c0e0c7401990e90dea14340d48d59088635b4017813c807300340778005001e0074303831d10223ffc2748631050a06a401d81fb1b1100ce006800f003a181c6548d6d027a0e0c018c2ad030e1c140df402f87060ab40c381051e7a00bc64e400f803a0034303831d001e001413080ef1f061b844ad842f077a3f3c1ce866b021618ca007c2c5001b00740068073000a03dc17a82d7033a00a4070814300c2087c348803121590036039800f07d601140068e9d09ee2afc231846d08b6) (ReplayFast.packedGroup 6 0xcb419d80e32042385a006c003001209dc31a802508aa04bc0948ff51df60a6a005c0030066001c19b80090c6a001400e8027035a002c07480f52282007c07f8609011616542cb800d001e0b0c02882bf03ee01d4762400f801e25a44c689770c920e146b5812b0fd9003e007863f12e602144a8400f929a02144af400d90ba003442c812f0c7e2132005c003006600740038005035a002431a81330016003c7ef8dd30171003e31a800f000600cc0038005026600740d680090c6a003413c827d023e00446b5897f12fa0cbc263896a8023000c0d681330016025c00485df005a0fcc3488ddf1bd6004c4aa87ed010600441968d85034d004e3208fc111560fbc08b400d8006002c42e882510aa00b41f78641022e0c0c0c2803a8017002431a811b023a04540c5884d10aa190442e40098c6a002400582b504560014003811b001a0654020817302ba374c017400d8006002c08d8009045600340cd80d100820574000400d800600d40098001000600340058123025e005c252813301ea18d40028009003216fc22280cd061a05142124019804a002c15a800902fe132c01c8044802f000c005800d057e048c097811b000a002411586350b5241cc491801f066e15c409981f70a66304a009c0030c6a0014012846b0012064401a800d099a132425d8eef20260b841ab830b061e004c00f801902660ccc00b80228027000c2d3800b001a0afc0128123025e002411580f9006204cc83c914100fd00360018635004a002c091812f0236002411587cd20f638e403d819503360a9c01884a508d6057420281af1e9d002e00180ad0006006c31a800b065e00340048005003e00840998012803718d4005832f0012357c6b6400b8c6a00fc0068009006e154c26584c91b5a002c1ab8019001e028200cc003000e00a40028635008d002e01f8009006e130c26580070052001431a8553066e12dc006817f081e0b8c16e801b00320c34187800b00c21a446f5803d0a66363c73481ad050d00f673280fa806f18d4004803d0462163426684bb000a012420782e305ba065400d801906160c3418781731cd2002c08080371f5200c2024c009046218d47de4047803e025c023832d1e420cea023c0030266025c133815f06060b2c19383af034d00fe0048635008e00fc26684cb001e020201fc009008e18d4362803e808f002431a8047065e00fc2c68dbd0b1e005c1e88091081e1204510403f8c6a0cbc01f87f50102104c024403d807a0202024c003001a18d400b821b003e04ca023c635002e00b4022800f142501160018333000a0bd41c783d1002e18d42a98dad02da0b2c1938243071100fe004817f007a00e400b802d13ad00f631a800e8077073c55d86c88073164c6dd400f80060014218400d800a003c0064037841205cc0808630804308c46de819b0abe0824317400d801218d400280211b1e02847fc800c8043000c03d8073004200b400382bb001205fc2c983f2805b000c00282f508320cca010c00300e60aec03d800910ee095c0f684050ab5002600186350012001400380010862342400e802101420204299832f026e369c01681af003f03fc00280e9003d00b60018001018a029405b40218006001431a8d090862002408d8123005a0cbc01080bd00f604cc00fc0f5003d00b60018123023618d40038001003a369c01680c5006e09c413481ad017203242358364806f000c000801d000a18d4684843100f601f4445402d8006048c00286351a1210c4016807b10a900b600181230236001431a8d090862001c00480b912fe260407a8637013a007e6c7862b0c5e032400f88c8804318d4197800900420494097813e8043002404081231825004e009813e8017000c06981dd02650026004811b000600240328635023a045407f8133018e0cbc263887f10ea191c43e4009804a18d4005800500420ac4317855f02e2000c01980050c6a002c01082b10d9a06cc6c7800700120c0c0d38333065a36ec15984db1aaa1a240398323019a369c1028ebf02bd0026001800b006600842998337000a18d409a8007005a005c15b802301a60022016c033066e001431a800b004204d429981b3000e00a470286911bd60484039800901a600b419d805f033900b60028635001600cc0038337004204d4702868f1a9614cc0d986911bd6048403990f7001100860198635000a001c005815d004200b4020803f045a0a9c6c64021800605740108019003e374c6c785a701760cbc263852d0a5212fc22082e30b1e42ec05c402d8066057400f8635001600146c78039024a00dc01640398006032409980c6806f000c0028037002e0bd423e8332806f000c0038185031e00cc0ae802100320014702868f1a9600dc1a0832d06760d44071858508d6031c8308072806f000c0038dd30c6a00146849165018900ce001800080170014001800b000100be00180391c0a1a447158deb1f820364065400b800618d400582af0006002c00383370b4e08b40978123025200bc03d8133057e450407a81f71d8a03f403a80a701922f1c2228eb711aa20ec0c280ca805f048c097802f00170074003863501760cbc26384bf0016048c094822d0066213c0d68fbd202500ce001822d066e169c03d8133057e07dc76280fd00ea0c340538bc705b9002e0018635003a10c40018635065e)) (q (ReplayFast.packedGroup 3 0x360018333066e010c6e98e8d01e60f041c5400180060024002800107720e0a005c00300120014005800d00020ee487e82f2801b00240018005063e0ee4000400b8006002c191800d001e057c7428006801f374c0d98d55000d00360018005060603cc07f88c10409002e00590fd01ed002e0028e050d1a367c87e8dd1038d0026001800b001218d4012860e8017000c00485df0c6a002c0128027001a001400883e50666008c09980f5003e022c30485950b2e3adc007826f0199004600180070012177c01480110892069c00280110012177c003802908920674702868f1a96038c71d40118006009400280090bbe) (ReplayFast.packedGroup 1 0x58003000202b40048003000a005419982f507a202441c780070056147c006816d05960c9c72c83e90cfd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25589 : (runProg 6 (evenMask 217) (s25589,get4 s25589 0) p25589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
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
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h36 h38 h44 h56 h71 h72 h74 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z384 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z388 71) 72) 80)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s25589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4999,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1382 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,(R Z7033 u70 70),Z2420,Z2420⟩,Z3200⟩,⟨⟨(R u10 Z472 10),Z5166,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1547,(R Z6087 u70 70),Z1547,Z1547⟩,⟨Z2618,(R Z7602 u85 85),Z2618,Z2618⟩,Z3353⟩,⟨⟨(R u80 Z753 80),Z5361,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1879 37),Z6655,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,(R Z7817 u104 104),Z2790,Z2790⟩,Z3644⟩,⟨⟨(R u24 Z990 24),(R Z5492 u22 22),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z2235 44),(R Z6873 u68 68),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2950 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5051 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1404 27),(R Z5858 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2446 44),Z7367,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3245⟩,⟨⟨(R u91 Z554 91),Z5191,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1580 91),(R Z6370 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2656,(R Z7707 u104 104),Z2656,Z2656⟩,Z3441⟩,⟨⟨(R u80 Z815 80),Z5387,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1959 37),(R (R Z6728 u68 68) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2828 u56 56),Z3743⟩,⟨⟨(R Z1063 u22 22),Z5591,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z2313 101),(R Z6928 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4305⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5083,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1472,(R Z5986 u68 68),Z1472,Z1472⟩,⟨(R Z2537 u97 97),(R (R Z7493 u85 85) u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3274⟩,⟨⟨Z642,(R Z5309 u56 56),Z642,Z642⟩,⟨(R u80 Z1642 80),Z6510,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2685,(R Z7773 u104 104),Z2685,Z2685⟩,Z3524⟩,⟨⟨Z883,(R Z5414 u56 56),Z883,Z883⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6804 u68 68),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2855,Z3795⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5687,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2352,(R (R Z6968 u70 70) u85 85),Z2352,Z2352⟩,(R Z3102 u108 108),Z4921⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5115,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1519,(R (R Z6050 u70 70) u85 85),Z1519,Z1519⟩,⟨Z2578,Z7552,Z2578,Z2578⟩,Z3307⟩,⟨⟨(R u10 Z688 10),Z5329,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6606 u104 104),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u101 Z2729 101),Z7795,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨Z930,(R Z5457 u22 22),Z930,Z930⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6848 u68 68) u104 104),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2932 121),Z3835⟩,⟨⟨(R u10 Z1321 10),Z5750,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2377,(R (R Z7011 u70 70) u104 104),Z2377,Z2377⟩,Z3161,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5013 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1387 91),(R Z5819 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R Z7312 u104 104),Z2430,Z2430⟩,Z3205⟩,⟨⟨(R u10 Z481 10),Z5175,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1551,Z6250,Z1551,Z1551⟩,⟨Z2623,(R (R Z7609 u85 85) u104 104),Z2623,Z2623⟩,Z3372⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5366,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6679,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2795,Z7836,Z2795,Z2795⟩,Z3661⟩,⟨⟨Z1004,(R (R Z5505 u22 22) u56 56),Z1004,Z1004⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6877 u68 68),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2955 57),(R Z4239 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5061,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1424 91),(R Z5871 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,(R Z7372 u104 104),Z2464,Z2464⟩,Z3257⟩,⟨⟨Z565,Z5206,Z565,Z565⟩,⟨(R u91 Z1590 91),Z6390,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7711 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3447⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5394,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1970 37),(R Z6768 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2834,Z3749⟩,⟨⟨Z1139,(R Z5604 u56 56),Z1139,Z1139⟩,⟨(R u101 Z2322 101),(R (R Z6951 u70 70) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨Z149,(R Z5089 u22 22),Z149,Z149⟩,⟨(R Z1495 u85 85),(R (R Z5998 u68 68) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2548,(R Z7531 u104 104),Z2548,Z2548⟩,Z3283⟩,⟨⟨(R Z665 u69 69),(R Z5316 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1654 u88 88),Z6518,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2691,Z7783,Z2691,Z2691⟩,Z3546⟩,⟨⟨(R Z906 u22 22),(R Z5424 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u121 Z2093 121),(R (R Z6812 u68 68) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2886,Z3813⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5699,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2356,(R Z6987 u70 70),Z2356,Z2356⟩,(R u57 Z3112 57),Z4930⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z5122,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1528,(R Z6066 u70 70),Z1528,Z1528⟩,⟨Z2582,Z7556,Z2582,Z2582⟩,Z3313⟩,⟨⟨(R u80 Z700 80),Z5337,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1786 u36 36),(R Z6612 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2740 101),(R Z7805 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3599⟩,⟨⟨Z934,(R Z5463 u22 22),Z934,Z934⟩,⟨Z2207,(R Z6854 u68 68),Z2207,Z2207⟩,(R u121 Z2937 121),Z3859⟩,⟨⟨Z1346,(R Z5761 u36 36),Z1346,Z1346⟩,⟨Z2381,(R (R Z7015 u70 70) u104 104),Z2381,Z2381⟩,Z3174,(R (R Z4962 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5036,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1393 91),(R Z5847 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,(R Z7345 u104 104),Z2434,Z2434⟩,Z3209⟩,⟨⟨(R u10 Z485 10),(R Z5179 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1559 27),(R Z6264 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2636,(R Z7697 u104 104),Z2636,Z2636⟩,Z3378⟩,⟨⟨(R u71 Z765 71),Z5372,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u101 Z1895 101),(R (R Z6717 u68 68) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,Z7841,Z2802,Z2802⟩,Z3689⟩,⟨⟨Z1019,Z5516,Z1019,Z1019⟩,⟨(R u37 Z2281 37),(R Z6882 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2976 121),Z4267⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5071,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1429 91),(R (R Z5953 u68 68) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7376 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3262⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z5240,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨(R u91 Z1597 91),(R (R Z6418 u85 85) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2677,Z7725,Z2677,Z2677⟩,Z3489⟩,⟨⟨(R u80 Z826 80),Z5401,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6776 u68 68),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2840,Z3763⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5644,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2333,(R Z6956 u70 70),Z2333,Z2333⟩,(R u44 Z3069 44),Z4904⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5093 u22 22),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1503,(R Z6010 u68 68),Z1503,Z1503⟩,⟨Z2559,Z7537,Z2559,Z2559⟩,Z3297⟩,⟨⟨(R Z670 u69 69),(R Z5320 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 Z1749 98),Z6582,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2695,Z7787,Z2695,Z2695⟩,Z3564⟩,⟨⟨Z913,(R Z5440 u22 22),Z913,Z913⟩,⟨(R u121 Z2106 121),(R Z6830 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2908 u88 88) u104 104),Z3818⟩,⟨⟨Z1254,(R Z5716 u36 36),Z1254,Z1254⟩,⟨Z2365,(R (R Z7001 u70 70) u104 104),Z2365,Z2365⟩,(R u121 Z3137 121),Z4935⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z5127,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1537,(R (R Z6070 u70 70) u104 104),Z1537,Z1537⟩,⟨(R u98 Z2586 98),Z7560,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3317⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5341,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1800,(R Z6618 u104 104),Z1800,Z1800⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7809 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3614⟩,⟨⟨(R u27 Z954 27),(R Z5474 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2220 u108 108),(R (R Z6859 u68 68) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2941 121),Z3868⟩,⟨⟨(R Z1356 u74 74),(R (R Z5770 u36 36) u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2394,(R Z7025 u70 70),Z2394,Z2394⟩,Z3186,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5041,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1399 27),Z5851,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,(R Z7362 u104 104),Z2438,Z2438⟩,Z3221⟩,⟨⟨(R u27 Z524 27),(R Z5187 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1566 27),Z6358,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,Z7702,Z2646,Z2646⟩,Z3415⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5379 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2806,Z7846,Z2806,Z2806⟩,Z3694⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5567,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z2304 101),(R Z6923 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2980 121),(R Z4297 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5077,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1455,(R Z5966 u68 68),Z1455,Z1455⟩,⟨(R u121 Z2523 121),Z7388,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3267⟩,⟨⟨Z621,(R (R Z5273 u36 36) u56 56),Z621,Z621⟩,⟨(R u24 Z1617 24),(R Z6501 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2681,Z7732,Z2681,Z2681⟩,Z3496⟩,⟨⟨(R u1 Z849 1),(R Z5408 u56 56),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6800 u68 68),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2850,Z3786⟩,⟨⟨(R u24 Z1152 24),Z5656,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2345,(R (R (R Z6963 u70 70) u85 85) u104 104),Z2345,Z2345⟩,Z3096,Z4915⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5099 u22 22),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1510,(R Z6022 u68 68),Z1510,Z1510⟩,⟨Z2571,(R Z7542 u104 104),Z2571,Z2571⟩,Z3301⟩,⟨⟨(R u10 Z678 10),(R Z5325 u22 22),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u98 Z1754 98),Z6592,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u37 Z2708 37),Z7791,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩,⟨⟨Z921,(R (R Z5450 u22 22) u56 56),Z921,Z921⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z6835 u68 68),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u57 Z2925 57),Z3824⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z5737,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2369,(R Z7006 u70 70),Z2369,Z2369⟩,(R u121 Z3144 121),Z4944⟩⟩,⟨⟨⟨(R Z455 u74 74),(R Z5144 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1542,(R Z6082 u70 70),Z1542,Z1542⟩,⟨Z2597,(R (R Z7580 u85 85) u104 104),Z2597,Z2597⟩,Z3339⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z5351,(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨(R Z1814 u97 97),(R Z6624 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2780,(R Z7813 u104 104),Z2780,Z2780⟩,Z3618⟩,⟨⟨(R u91 Z977 91),(R Z5481 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2227 44),(R Z6869 u68 68),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2945 121),Z3879⟩,⟨⟨(R u91 Z1378 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R Z7029 u70 70),Z2406,Z2406⟩,Z3195,Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5000,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1383 91),(R Z5788 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,(R Z7034 u70 70),Z2421,Z2421⟩,Z3201⟩,⟨⟨(R u10 Z475 10),Z5172,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1548,(R Z6089 u70 70),Z1548,Z1548⟩,⟨Z2619,(R (R Z7606 u85 85) u104 104),Z2619,Z2619⟩,Z3355⟩,⟨⟨(R u80 Z754 80),Z5362,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1880 37),Z6674,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,Z7833,Z2792,Z2792⟩,Z3645⟩,⟨⟨(R u24 Z995 24),(R Z5493 u22 22),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z2236 44),(R Z6874 u68 68),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2951 57),(R Z4107 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5053 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1421 91),(R Z5863 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),Z7368,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3246⟩,⟨⟨(R u91 Z557 91),Z5192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1584 91),(R Z6371 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2662,(R Z7708 u104 104),Z2662,Z2662⟩,Z3443⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5388,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1960 37),(R (R Z6729 u68 68) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2829 u56 56),Z3745⟩,⟨⟨(R Z1065 u22 22),(R Z5594 u56 56),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z2316 101),(R Z6931 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5084 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1476,(R Z5994 u68 68),Z1476,Z1476⟩,⟨Z2541,(R Z7495 u85 85),Z2541,Z2541⟩,Z3276⟩,⟨⟨Z643,(R Z5313 u22 22),Z643,Z643⟩,⟨(R u80 Z1644 80),Z6512,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2686,(R Z7774 u104 104),Z2686,Z2686⟩,Z3525⟩,⟨⟨Z898,Z5415,Z898,Z898⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6805 u68 68),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2856,Z3799⟩,⟨⟨(R u24 Z1206 24),Z5688,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2353 u38 38),(R Z6983 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3103 u108 108),(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),Z5116,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R Z1524 u22 22),(R (R Z6052 u70 70) u85 85),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u98 Z2579 98),Z7553,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3308⟩,⟨⟨(R u10 Z689 10),Z5333,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6607 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u101 Z2732 101),Z7796,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩,⟨⟨Z931,(R (R Z5460 u22 22) u56 56),Z931,Z931⟩,⟨Z2170,(R Z6850 u68 68),Z2170,Z2170⟩,(R u121 Z2933 121),Z3841⟩,⟨⟨(R u10 Z1324 10),Z5751,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2378,(R (R Z7012 u70 70) u104 104),Z2378,Z2378⟩,Z3166,(R Z4957 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5014 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1388 91),(R Z5834 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,Z7317,Z2431,Z2431⟩,Z3206⟩,⟨⟨(R u10 Z482 10),Z5176,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1552,Z6258,Z1552,Z1552⟩,⟨Z2626,(R (R Z7611 u85 85) u104 104),Z2626,Z2626⟩,Z3373⟩,⟨⟨(R u80 Z760 80),(R Z5369 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1889 101),Z6680,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2799,Z7837,Z2799,Z2799⟩,Z3663⟩,⟨⟨Z1005,(R Z5506 u22 22),Z1005,Z1005⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6878 u68 68),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2973 121),Z4261⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5066,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z1425 91),Z5872,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u80 Z2465 80),(R Z7373 u104 104),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3258⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z5211 u22 22),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1591 91),Z6394,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2674,Z7720,Z2674,Z2674⟩,Z3460⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5398,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1972 37),(R (R Z6771 u68 68) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2836,Z3750⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z5621 u56 56),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2325,(R Z6953 u70 70),Z2325,Z2325⟩,(R u121 (R u91 Z3040 91) 121),(R Z4657 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5090 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1499 u85 85),(R (R Z5999 u68 68) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2552,Z7533,Z2552,Z2552⟩,Z3291⟩,⟨⟨(R Z666 u69 69),(R (R Z5317 u22 22) u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6526,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2692,Z7784,Z2692,Z2692⟩,Z3547⟩,⟨⟨(R Z908 u22 22),(R Z5431 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u121 Z2096 121),(R (R Z6813 u68 68) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2887,Z3814⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5703 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2359,(R Z6988 u70 70),Z2359,Z2359⟩,(R u57 Z3118 57),Z4931⟩⟩,⟨⟨⟨Z406,(R Z5123 u56 56),Z406,Z406⟩,⟨Z1530,(R Z6067 u70 70),Z1530,Z1530⟩,⟨(R u98 Z2583 98),Z7557,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3314⟩,⟨⟨(R u80 Z701 80),Z5338,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1787 u36 36),(R Z6614 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2748 u85 85),(R Z7806 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3602⟩,⟨⟨Z935,(R (R Z5466 u22 22) u36 36),Z935,Z935⟩,⟨Z2214,(R Z6855 u68 68),Z2214,Z2214⟩,(R u121 Z2938 121),Z3860⟩,⟨⟨Z1351,(R Z5763 u36 36),Z1351,Z1351⟩,⟨Z2382,(R Z7022 u70 70),Z2382,Z2382⟩,Z3175,(R Z4963 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5037,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1394,(R Z5848 u56 56),Z1394,Z1394⟩,⟨Z2435,Z7347,Z2435,Z2435⟩,Z3210⟩,⟨⟨(R u27 Z518 27),Z5180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1560 27),Z6278,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,Z7699,Z2641,Z2641⟩,Z3380⟩,⟨⟨(R u71 Z770 71),(R Z5374 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u101 Z1896 101),(R (R (R Z6718 u68 68) u70 70) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,Z7842,Z2803,Z2803⟩,Z3690⟩,⟨⟨Z1030,Z5525,Z1030,Z1030⟩,⟨(R u37 Z2285 37),(R Z6883 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2977 121),Z4269⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5073 u22 22),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z1430 91),(R (R Z5954 u68 68) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z7383,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3263⟩,⟨⟨(R u44 Z585 44),Z5241,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1598 91),(R (R Z6420 u85 85) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2678,Z7726,Z2678,Z2678⟩,Z3491⟩,⟨⟨Z830,Z5402,Z830,Z830⟩,⟨(R u101 Z1998 101),(R Z6777 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2841,Z3775⟩,⟨⟨Z1148,(R Z5647 u56 56),Z1148,Z1148⟩,⟨Z2339,(R Z6957 u70 70),Z2339,Z2339⟩,(R u44 Z3072 44),Z4905⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5094 u22 22),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1504,(R Z6014 u68 68),Z1504,Z1504⟩,⟨(R Z2565 u34 34),Z7538,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3298⟩,⟨⟨Z671,(R Z5321 u22 22),Z671,Z671⟩,⟨(R u98 Z1751 98),Z6584,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2699,Z7788,Z2699,Z2699⟩,Z3566⟩,⟨⟨Z914,(R Z5441 u22 22),Z914,Z914⟩,⟨(R u121 Z2109 121),(R (R Z6831 u68 68) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z2909 u88 88) u104 104),Z3820⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5734 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2366,(R Z7003 u70 70),Z2366,Z2366⟩,(R u121 Z3138 121),(R Z4937 u22 22)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z5136,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1539,(R (R Z6071 u70 70) u104 104),Z1539,Z1539⟩,⟨(R u98 Z2587 98),Z7562,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3319⟩,⟨⟨Z724,Z5345,Z724,Z724⟩,⟨Z1811,(R Z6619 u104 104),Z1811,Z1811⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7810 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3615⟩,⟨⟨(R u91 Z967 91),(R Z5478 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2221 u108 108),(R (R Z6860 u68 68) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2942 121),Z3873⟩,⟨⟨(R Z1357 u74 74),(R Z5771 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2395,(R Z7026 u70 70),Z2395,Z2395⟩,Z3188,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1400 27),Z5852,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2440 44),Z7364,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3233⟩,⟨⟨(R u27 Z531 27),(R Z5188 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1570 27),Z6366,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,Z7703,Z2647,Z2647⟩,Z3417⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5382,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z6725 u68 68) u70 70),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2817,Z7849,Z2817,Z2817⟩,Z3696⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5568 u56 56),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z6924 u70 70) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2981 121),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1461,(R Z5974 u68 68),Z1461,Z1461⟩,⟨(R u121 Z2525 121),Z7389,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩,⟨⟨Z628,Z5293,Z628,Z628⟩,⟨(R u24 Z1621 24),(R Z6502 u104 104),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2682,(R Z7770 u104 104),Z2682,Z2682⟩,Z3517⟩,⟨⟨(R u65 Z859 65),Z5409,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6801 u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2852,Z3789⟩,⟨⟨(R Z1174 u7 7),(R Z5659 u56 56),(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2348,(R (R Z6965 u70 70) u85 85),Z2348,Z2348⟩,(R Z3099 u108 108),Z4916⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5100 u22 22),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1512,(R Z6038 u70 70),Z1512,Z1512⟩,⟨(R u98 Z2573 98),(R Z7543 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩,⟨⟨Z679,(R Z5326 u22 22),Z679,Z679⟩,⟨(R u98 Z1758 98),Z6596,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u37 Z2710 37),Z7792,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3577⟩,⟨⟨Z922,(R Z5452 u22 22),Z922,Z922⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6836 u68 68),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2929 57),Z3825⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5747 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z7007 u70 70),Z2371,Z2371⟩,(R u121 Z3149 121),Z4945⟩⟩,⟨⟨⟨(R u10 Z465 10),Z5146,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1543,(R Z6083 u70 70),Z1543,Z1543⟩,⟨Z2600,(R (R Z7597 u85 85) u104 104),Z2600,Z2600⟩,Z3341⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z5352,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R Z1817 u97 97),(R Z6626 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2781,(R Z7814 u104 104),Z2781,Z2781⟩,Z3619⟩,⟨⟨(R u91 Z979 91),(R Z5485 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2229 44),(R Z6870 u68 68),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z2946,Z3880⟩,⟨⟨(R u91 Z1379 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,(R Z7030 u70 70),Z2407,Z2407⟩,Z3197,Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5008 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1384 91),(R Z5798 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R Z7035 u70 70),Z2427,Z2427⟩,Z3202⟩,⟨⟨(R u10 Z478 10),Z5173,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1549,(R Z6090 u70 70),Z1549,Z1549⟩,⟨Z2620,(R (R Z7607 u85 85) u104 104),Z2620,Z2620⟩,Z3357⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z5363 u36 36),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u37 Z1881 37),Z6676,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2793,Z7834,Z2793,Z2793⟩,Z3649⟩,⟨⟨(R u24 Z1001 24),(R (R Z5503 u22 22) u56 56),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z2239 44),(R Z6875 u68 68),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2952 57),(R Z4131 u22 22)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5058 u22 22),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1422 91),(R Z5869 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z7369,Z2449,Z2449⟩,Z3247⟩,⟨⟨(R u91 Z558 91),Z5201,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1585 91),(R Z6372 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7709 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3445⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5389,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1961 37),(R (R Z6730 u68 68) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2830 u56 56),Z3746⟩,⟨⟨(R Z1066 u22 22),Z5595,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z2317 101),(R (R Z6946 u70 70) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4499 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5085,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1483,(R Z5996 u68 68),Z1483,Z1483⟩,⟨Z2542,(R Z7514 u104 104),Z2542,Z2542⟩,Z3277⟩,⟨⟨Z650,(R Z5314 u22 22),Z650,Z650⟩,⟨(R u80 Z1648 80),Z6513,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2688,(R Z7775 u104 104),Z2688,Z2688⟩,Z3540⟩,⟨⟨(R Z904 u22 22),Z5416,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u57 Z2076 57),(R (R Z6809 u68 68) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2857,Z3810⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5691,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2354 u38 38),(R (R Z6984 u70 70) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3106 57),Z4924⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),Z5119,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R Z1525 u22 22),(R Z6058 u70 70),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2580,Z7554,Z2580,Z2580⟩,Z3310⟩,⟨⟨(R u10 Z690 10),Z5334,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6608 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u101 Z2734 101),(R Z7803 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3593⟩,⟨⟨Z932,(R Z5461 u22 22),Z932,Z932⟩,⟨(R u44 Z2172 44),(R Z6851 u68 68),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2934 121),Z3854⟩,⟨⟨Z1329,Z5752,Z1329,Z1329⟩,⟨Z2379,(R (R Z7013 u70 70) u104 104),Z2379,Z2379⟩,Z3172,(R Z4958 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5017 u36 36) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1390 91),(R Z5839 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,Z7318,Z2432,Z2432⟩,Z3207⟩,⟨⟨(R u10 Z483 10),Z5177,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u27 Z1554 27),Z6260,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,(R Z7620 u85 85),Z2630,Z2630⟩,Z3375⟩,⟨⟨(R u71 Z761 71),Z5370,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u101 Z1891 101),Z6693,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2800,Z7838,Z2800,Z2800⟩,Z3665⟩,⟨⟨(R u24 Z1006 24),(R Z5507 u22 22),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2276,(R Z6879 u68 68),Z2276,Z2276⟩,(R u121 Z2974 121),Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5067,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1427 91),(R Z5879 u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2471 80),(R Z7374 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3259⟩,⟨⟨(R u44 Z574 44),(R Z5215 u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1592 91),(R Z6406 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2675,Z7723,Z2675,Z2675⟩,Z3463⟩,⟨⟨(R u80 Z822 80),(R Z5399 u56 56),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1995 101),(R Z6773 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2837,Z3754⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5634 u56 56),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2329,(R Z6954 u70 70),Z2329,Z2329⟩,(R u121 (R u91 Z3041 91) 121),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5091 u22 22),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1500,(R (R Z6000 u68 68) u104 104),Z1500,Z1500⟩,⟨Z2554,Z7534,Z2554,Z2554⟩,Z3292⟩,⟨⟨(R Z668 u69 69),(R Z5318 u22 22),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6570 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2693,Z7785,Z2693,Z2693⟩,Z3550⟩,⟨⟨(R Z909 u22 22),(R Z5432 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u121 Z2100 121),(R (R Z6815 u68 68) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2890,Z3816⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z5710 u36 36),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2361,(R Z6989 u70 70),Z2361,Z2361⟩,(R u121 Z3132 121),Z4932⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z5125,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1531,(R Z6068 u70 70),Z1531,Z1531⟩,⟨(R u98 Z2584 98),Z7558,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3315⟩,⟨⟨Z707,Z5339,Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z6616 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z7807 u104 104),Z2753,Z2753⟩,Z3603⟩,⟨⟨(R u27 Z941 27),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2217 u108 108),(R (R Z6857 u68 68) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2939 121),Z3861⟩,⟨⟨(R Z1354 u74 74),(R (R Z5764 u36 36) u56 56),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2389,(R Z7023 u70 70),Z2389,Z2389⟩,Z3178,(R Z4965 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5038 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1395 27),(R Z5849 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2436 44),Z7348,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3211⟩,⟨⟨(R u27 Z520 27),(R Z5183 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1564 27),Z6280,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2642,Z7700,Z2642,Z2642⟩,Z3412⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5375 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1901 101),(R (R Z6720 u68 68) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,Z7843,Z2804,Z2804⟩,Z3691⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5529,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z2287 37),(R Z6918 u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2978 121),Z4271⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5075,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1446,(R (R Z5955 u68 68) u70 70),Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z7384,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3264⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z5244,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1606,(R Z6434 u85 85),Z1606,Z1606⟩,⟨Z2679,Z7729,Z2679,Z2679⟩,Z3493⟩,⟨⟨(R u1 Z836 1),(R Z5404 u56 56),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6795 u68 68),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2845,Z3776⟩,⟨⟨(R u24 Z1149 24),(R Z5648 u56 56),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2341,(R Z6958 u70 70),Z2341,Z2341⟩,Z3074,(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5095 u22 22),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1506,(R Z6016 u68 68),Z1506,Z1506⟩,⟨Z2568,(R Z7540 u104 104),Z2568,Z2568⟩,Z3299⟩,⟨⟨(R u10 Z676 10),(R (R Z5323 u22 22) u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u98 Z1752 98),Z6586,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2700,Z7789,Z2700,Z2700⟩,Z3572⟩,⟨⟨Z916,(R Z5442 u22 22),Z916,Z916⟩,⟨(R Z2112 u97 97),(R Z6833 u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z2910 u88 88) u104 104),Z3821⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5735,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,(R Z7004 u70 70),Z2367,Z2367⟩,(R u121 Z3142 121),Z4939⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5138 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1540,(R (R Z6072 u70 70) u104 104),Z1540,Z1540⟩,⟨Z2589,Z7563,Z2589,Z2589⟩,Z3325⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z5349,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨(R Z1812 u97 97),(R Z6620 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7811 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3616⟩,⟨⟨(R u91 Z971 91),(R Z5479 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2224 44),(R (R Z6861 u68 68) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2943 121),Z3874⟩,⟨⟨(R Z1358 u74 74),(R Z5772 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2403,(R Z7027 u70 70),Z2403,Z2403⟩,Z3192,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5045,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1401 27),(R Z5853 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),Z7365,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3234⟩,⟨⟨(R u91 Z548 91),(R Z5189 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1571 27),Z6368,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2649,Z7704,Z2649,Z2649⟩,Z3418⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5383,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1939 101),(R (R Z6726 u68 68) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2823,Z3699⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5583 u56 56),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z2310 101),(R Z6926 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2982 121),Z4301⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5081,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1469,(R Z5976 u68 68),Z1469,Z1469⟩,⟨(R u121 Z2529 121),Z7393,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3270⟩,⟨⟨Z634,(R Z5294 u56 56),Z634,Z634⟩,⟨(R Z1629 u16 16),(R Z6503 u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2683,(R Z7771 u104 104),Z2683,Z2683⟩,Z3519⟩,⟨⟨(R u65 Z866 65),(R Z5412 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6802 u68 68),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2853,Z3792⟩,⟨⟨(R u71 Z1193 71),(R Z5665 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2350 u38 38),(R (R Z6966 u70 70) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3100,(R Z4917 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z5101 u22 22),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1513,(R Z6046 u70 70),Z1513,Z1513⟩,⟨Z2574,(R Z7544 u104 104),Z2574,Z2574⟩,Z3304⟩,⟨⟨Z680,Z5327,Z680,Z680⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6598,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u37 Z2716 37),Z7793,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3578⟩,⟨⟨Z925,(R (R Z5454 u22 22) u36 36),Z925,Z925⟩,⟨(R u98 Z2148 98),(R Z6837 u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2930 121),Z3830⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5748 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R Z7008 u70 70),Z2374,Z2374⟩,Z3155,Z4947⟩⟩,⟨⟨⟨(R u10 Z469 10),(R Z5150 u36 36),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1545,(R Z6085 u70 70),Z1545,Z1545⟩,⟨Z2604,(R Z7599 u85 85),Z2604,Z2604⟩,Z3351⟩,⟨⟨(R u80 Z751 80),Z5356,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u98 Z1847 98),(R Z6628 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2784,(R Z7815 u104 104),Z2784,Z2784⟩,Z3620⟩,⟨⟨(R u91 Z980 91),(R (R Z5490 u22 22) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2230 44),(R Z6871 u68 68),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2947 57),Z3881⟩,⟨⟨(R u91 Z1380 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2409,(R Z7031 u70 70),Z2409,Z2409⟩,Z3198,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5011,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1385 91),(R Z5813 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,Z7311,Z2429,Z2429⟩,Z3204⟩,⟨⟨(R u10 Z480 10),(R Z5174 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1550,(R Z6094 u70 70),Z1550,Z1550⟩,⟨Z2621,(R (R Z7608 u85 85) u104 104),Z2621,Z2621⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5364,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u37 Z1885 37),Z6677,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z7835,Z2794,Z2794⟩,Z3651⟩,⟨⟨(R u24 Z1002 24),(R (R Z5504 u22 22) u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z2242 44),(R Z6876 u68 68),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2953 57),(R Z4175 u56 56)⟩⟩,⟨⟨⟨Z35,Z5060,Z35,Z35⟩,⟨(R u91 Z1423 91),(R Z5870 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2452 44),(R Z7371 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3251⟩,⟨⟨Z560,Z5205,Z560,Z560⟩,⟨(R u91 Z1586 91),Z6386,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7710 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3446⟩,⟨⟨(R u80 Z819 80),Z5390,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1969 37),(R Z6765 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2831 u56 56),Z3747⟩,⟨⟨(R Z1067 u22 22),Z5601,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z2320 101),(R Z6950 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4539 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5086,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1494 u85 85),(R (R Z5997 u68 68) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2545,Z7517,Z2545,Z2545⟩,Z3280⟩,⟨⟨Z654,(R Z5315 u22 22),Z654,Z654⟩,⟨(R u80 Z1651 80),Z6515,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2690,Z7782,Z2690,Z2690⟩,Z3545⟩,⟨⟨(R Z905 u22 22),Z5417,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z2086,(R (R (R Z6810 u68 68) u85 85) u104 104),Z2086,Z2086⟩,Z2858,Z3811⟩,⟨⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z5695,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R Z2355 u38 38),(R Z6986 u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3111 57),Z4925⟩⟩,⟨⟨⟨(R u72 (R u71 Z336 71) 72),Z5120,(R u72 (R u71 Z336 71) 72),(R u72 (R u71 Z336 71) 72)⟩,⟨(R Z1526 u22 22),(R Z6065 u70 70),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u98 Z2581 98),Z7555,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3311⟩,⟨⟨Z691,Z5335,Z691,Z691⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R Z7804 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3596⟩,⟨⟨Z933,(R Z5462 u22 22),Z933,Z933⟩,⟨(R u44 Z2175 44),(R Z6853 u68 68),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2935 121),Z3858⟩,⟨⟨Z1344,(R (R Z5757 u36 36) u56 56),Z1344,Z1344⟩,⟨Z2380,(R (R Z7014 u70 70) u104 104),Z2380,Z2380⟩,Z3173,(R Z4959 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5018 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1391 91),(R Z5843 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R (R Z7324 u85 85) u104 104),Z2433,Z2433⟩,Z3208⟩,⟨⟨(R u10 Z484 10),Z5178,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1558 27),(R Z6262 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,(R Z7624 u85 85),Z2632,Z2632⟩,Z3376⟩,⟨⟨(R u71 Z764 71),Z5371,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u101 Z1892 101),(R (R Z6715 u68 68) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2801,Z7839,Z2801,Z2801⟩,Z3670⟩,⟨⟨(R u24 Z1008 24),(R Z5508 u22 22),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z2278 37),(R Z6881 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2975 121),Z4265⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5070,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z1428 91),Z5899,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u80 Z2477 80),(R Z7375 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3260⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5235,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1596 91),(R Z6416 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2676,Z7724,Z2676,Z2676⟩,Z3465⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5400,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1996 101),(R Z6774 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2839,Z3756⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5636,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2332,(R Z6955 u70 70),Z2332,Z2332⟩,Z3052,(R Z4719 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5092 u22 22) u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1501,(R Z6006 u68 68),Z1501,Z1501⟩,⟨Z2556,Z7536,Z2556,Z2556⟩,Z3295⟩,⟨⟨(R Z669 u69 69),(R Z5319 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6572 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2694,Z7786,Z2694,Z2694⟩,Z3551⟩,⟨⟨Z910,(R (R Z5439 u22 22) u56 56),Z910,Z910⟩,⟨(R u121 Z2102 121),(R (R Z6816 u68 68) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2896,Z3817⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5715 u36 36),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2362,(R Z6991 u70 70),Z2362,Z2362⟩,(R u121 Z3136 121),Z4934⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5126,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1535,(R (R Z6069 u70 70) u104 104),Z1535,Z1535⟩,⟨Z2585,Z7559,Z2585,Z2585⟩,Z3316⟩,⟨⟨(R u80 Z713 80),Z5340,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1799,(R Z6617 u104 104),Z1799,Z1799⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7808 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3613⟩,⟨⟨(R u27 Z945 27),(R Z5473 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2219 u108 108),(R (R Z6858 u68 68) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2940 121),Z3866⟩,⟨⟨Z1355,(R Z5765 u36 36),Z1355,Z1355⟩,⟨Z2392,(R Z7024 u70 70),Z2392,Z2392⟩,Z3181,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5040,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1398 27),Z5850,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2437,Z7349,Z2437,Z2437⟩,Z3219⟩,⟨⟨(R u27 Z522 27),Z5184,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1565 27),(R Z6350 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,Z7701,Z2644,Z2644⟩,Z3413⟩,⟨⟨(R u80 Z806 80),(R (R Z5378 u36 36) u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6722 u68 68) u70 70),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2805,Z7844,Z2805,Z2805⟩,Z3692⟩,⟨⟨(R Z1037 u88 88),(R Z5538 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z2291 37),(R Z6921 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2979 121),Z4279⟩⟩,⟨⟨⟨Z88,Z5076,Z88,Z88⟩,⟨Z1447,(R (R Z5956 u68 68) u70 70),Z1447,Z1447⟩,⟨(R u121 Z2519 121),Z7386,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3265⟩,⟨⟨Z618,Z5245,Z618,Z618⟩,⟨(R u24 Z1608 24),(R Z6442 u85 85),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2680,Z7730,Z2680,Z2680⟩,Z3495⟩,⟨⟨(R u1 Z842 1),Z5406,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6798 u68 68) u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2847,Z3778⟩,⟨⟨(R u24 Z1150 24),(R Z5649 u56 56),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2342,(R (R Z6962 u70 70) u85 85),Z2342,Z2342⟩,Z3093,Z4909⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5098 u22 22) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1507,(R Z6018 u68 68),Z1507,Z1507⟩,⟨(R u98 Z2570 98),(R Z7541 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3300⟩,⟨⟨(R u10 Z677 10),(R Z5324 u22 22),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u98 Z1753 98),Z6590,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u37 Z2703 37),Z7790,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩,⟨⟨Z920,(R Z5443 u22 22),Z920,Z920⟩,⟨Z2117,(R Z6834 u68 68),Z2117,Z2117⟩,(R (R Z2911 u88 88) u104 104),Z3823⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z5736,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2368,(R Z7005 u70 70),Z2368,Z2368⟩,(R u121 Z3143 121),Z4940⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5141,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1541,(R Z6081 u70 70),Z1541,Z1541⟩,⟨Z2594,Z7565,Z2594,Z2594⟩,Z3326⟩,⟨⟨(R Z747 u16 16),Z5350,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1813 u97 97),(R Z6622 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7812 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3617⟩,⟨⟨(R u91 Z973 91),(R Z5480 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 Z2226 44),(R (R Z6862 u68 68) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2944 121),Z3875⟩,⟨⟨(R u27 Z1377 27),(R Z5773 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,(R Z7028 u70 70),Z2404,Z2404⟩,Z3193,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5048,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1403 27),(R Z5857 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,Z7366,Z2443,Z2443⟩,Z3240⟩,⟨⟨(R u91 Z550 91),Z5190,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1572 27),(R Z6369 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2651,(R Z7706 u104 104),Z2651,Z2651⟩,Z3420⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5385,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1958,(R (R Z6727 u68 68) u70 70),Z1958,Z1958⟩,(R Z2827 u56 56),Z3727⟩,⟨⟨Z1057,(R Z5588 u36 36),Z1057,Z1057⟩,⟨(R u101 Z2311 101),(R Z6927 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z2998,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1470,(R (R Z5978 u68 68) u85 85),Z1470,Z1470⟩,⟨(R u121 Z2532 121),Z7394,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3271⟩,⟨⟨Z640,Z5304,Z640,Z640⟩,⟨(R u80 Z1635 80),(R Z6504 u104 104),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2684,(R Z7772 u104 104),Z2684,Z2684⟩,Z3521⟩,⟨⟨(R Z878 u85 85),(R Z5413 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6803 u68 68),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2854,Z3794⟩,⟨⟨(R u71 Z1194 71),(R Z5669 u36 36),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2351 u38 38),(R (R Z6967 u70 70) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3101 u108 108),Z4918⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z5111 u56 56),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1516,(R Z6048 u70 70),Z1516,Z1516⟩,⟨(R u98 Z2577 98),(R Z7545 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3305⟩,⟨⟨Z681,Z5328,Z681,Z681⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6605 u104 104),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u37 Z2720 37),Z7794,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3579⟩,⟨⟨Z926,(R Z5455 u22 22),Z926,Z926⟩,⟨(R u98 Z2160 98),(R Z6838 u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2931 121),Z3833⟩,⟨⟨Z1307,(R Z5749 u56 56),Z1307,Z1307⟩,⟨Z2376,(R (R Z7010 u70 70) u104 104),Z2376,Z2376⟩,Z3158,(R Z4948 u56 56)⟩⟩,⟨⟨⟨(R u10 Z471 10),(R Z5155 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1546,(R Z6086 u70 70),Z1546,Z1546⟩,⟨Z2616,(R Z7600 u85 85),Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5360,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6653,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2788,(R Z7816 u104 104),Z2788,Z2788⟩,Z3642⟩,⟨⟨Z989,(R Z5491 u22 22),Z989,Z989⟩,⟨(R u44 Z2233 44),(R Z6872 u68 68),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2948 57),Z3882⟩,⟨⟨(R u91 Z1381 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R Z7032 u70 70),Z2414,Z2414⟩,Z3199,Z4997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25589 ok25589)
