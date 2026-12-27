import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s19437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307492130979886) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 8707709964190497603610) (lf 6912548903) (lf 6912548903)) (lf 14430150867) (lf 16980353213)) (node (node (lf 17985282052) (lf 1035951072684589152) (lf 17985282052) (lf 17985282052)) (node (lf 3825639449) (lf 130857722298476) (lf 3825639449) (lf 3825639449)) (lf 68725718556701) (lf 3293467)) (node (node (lf 14429642887) (lf 9371972895929856196636) (lf 14429642887) (lf 14429642887)) (lf 8523341871) (lf 131956832239784) (lf 3195229)) (node (node (lf 121506840682645) (lf 87970325725196) (lf 121506840682645) (lf 121506840682645)) (lf 13490512009) (lf 1007733) (lf 878288799225069596))) (node (node (node (lf 1597603) (lf 1080971125033140276) (lf 1597603) (lf 1597603)) (node (lf 101166412513416) (lf 108862389141536) (lf 101166412513416) (lf 101166412513416)) (lf 14832804037) (lf 17114734817)) (node (node (lf 14026924169) (lf 1135033563021803622) (lf 14026924169) (lf 14026924169)) (lf 11585104751533025091610) (lf 53332555735073) (lf 3424565)) (node (node (lf 10268876937) (lf 1135017068803883080) (lf 10268876937) (lf 10268876937)) (lf 1441187619047669792) (lf 1941613) (lf 3309933)) (node (node (lf 10551816850933027127318) (lf 84671925010446) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1794253) (lf 8389566565) (lf 1135014318951071772))) (node (node (node (lf 10000375941) (lf 954870336271843392) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 120960238452816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15101255893) (lf 3293443)) (node (node (lf 10134659219) (lf 783720903631814684) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 8634112179769926238370) (lf 3522881)) (node (node (lf 8043618171440365453450) (lf 8117233999950018412552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 55531042054213) (lf 9298240007368015970476) (lf 3506553)) (node (node (lf 53328528793625) (lf 5903651739295679725588) (lf 53328528793625) (lf 53328528793625)) (lf 14027432077) (lf 8523849851) (lf 1135014319085289502))) (node (node (node (lf 1122313) (lf 1135017070347386952) (lf 1122313) (lf 1122313)) (node (lf 134152768102548) (lf 129755526299716) (lf 134152768102548) (lf 134152768102548)) (lf 6241869907) (lf 3162383)) (node (node (lf 117110136348821) (lf 8264979100320919928860) (lf 117110136348821) (lf 117110136348821)) (lf 139100905971885) (lf 15504007367) (lf 3178833)) (node (node (lf 33537319477261) (lf 8707800026287440527368) (lf 33537319477261) (lf 33537319477261)) (lf 8486466157489772093634) (lf 8855513644349823500462) (lf 878288798956634136)) (node (node (lf 106113677893785) (lf 8117504222524730900500) (lf 106113677893785) (lf 106113677893785)) (lf 16040714439) (lf 68726792364093) (lf 107214464712756)))) (node (node (node (node (lf 1161964988953313284) (lf 1026916381881040942) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 11342766215) (lf 8117504225823265783834) (lf 11342766215) (lf 11342766215)) (lf 8043744303020015894674) (lf 2089087)) (node (node (lf 7527046286980775231620) (lf 1144037463741677664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8120705081) (lf 12839492374438441811996) (lf 3211553)) (node (node (lf 18143619751945) (lf 1134992876326813724) (lf 18143619751945) (lf 18143619751945)) (lf 12953575583) (lf 1925227) (lf 3318163)) (node (node (lf 121506572181645) (lf 114358605185036) (lf 121506572181645) (lf 121506572181645)) (lf 13490495625) (lf 1666398940121808978) (lf 878300893853155356))) (node (node (node (lf 1409359877) (lf 878307492936286266) (lf 1409359877) (lf 1409359877)) (node (lf 12617883788) (lf 129753110380576) (lf 12617883788) (lf 12617883788)) (lf 14295802005) (lf 16980517057)) (node (node (lf 14027071629) (lf 1144046259834699888) (lf 14027071629) (lf 14027071629)) (lf 1126004373065261210) (lf 1843421) (lf 3408183)) (node (node (lf 12416393353) (lf 1135030262943416416) (lf 12416393353) (lf 12416393353)) (lf 12953559225) (lf 1639371844329750628) (lf 3342703)) (node (node (lf 87421577519247) (lf 114358739402766) (lf 87421577519247) (lf 87421577519247)) (lf 1794255) (lf 7852564533) (lf 878297595452440606))) (node (node (node (lf 1006706695) (lf 1026927930309902400) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823270) (lf 1802332) (lf 130854635823270) (lf 130854635823270)) (lf 15101255833) (lf 3547567)) (node (node (lf 1220629) (lf 1026915283510263836) (lf 1220629) (lf 1220629)) (lf 139101174472891) (lf 7315693637) (lf 3227973)) (node (node (lf 18143888236557) (lf 107761266884616) (lf 18143888236557) (lf 18143888236557)) (lf 11953940565910645915652) (lf 69826572574823) (lf 3375485)) (node (node (lf 53330676293661) (lf 7231844334202947633172) (lf 53330676293661) (lf 53330676293661)) (lf 15906611405) (lf 17114833147) (lf 878300894658461736))) (node (node (node (lf 9740205152083657170950) (lf 1035944475614822484) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516135) (lf 8707800060372300988486) (lf 516135) (lf 516135)) (lf 14832853203) (lf 3326223)) (node (node (lf 7822230218758660702340) (lf 9298059818845317169180) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9298023808194401697948) (lf 131407143526599) (lf 3342673)) (node (node (lf 51129237020685) (lf 78074720927756) (lf 51129237020685) (lf 51129237020685)) (lf 8486466157489704943750) (lf 62129856946257) (lf 878304192119652376)) (node (node (lf 15100813465) (lf 87971265249306) (lf 15100813465) (lf 15100813465)) (lf 1712209) (lf 14020088513050138345532) (lf 116561320181844)))) (node (node (node (node (lf 1335429) (lf 107214061633582) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 130852219371546) (lf 15503581351) (lf 15503581351)) (lf 51132995510293) (lf 210015244632126)) (node (node (lf 1216014783430770703) (lf 125353654681700) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12953526453) (lf 139103053717661) (lf 3424553)) (node (node (lf 10330428900450345598984) (lf 1026915284315570216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17114325179) (lf 893035) (lf 3359079)) (node (node (lf 8117414157133615939732) (lf 130851279847436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1646729) (lf 2056419) (lf 900827138327379996))) (node (node (node (lf 106501) (lf 1008913531397734458) (lf 106501) (lf 106501)) (node (lf 129754989961356) (lf 1605700) (lf 129754989961356) (lf 129754989961356)) (lf 9003002017000365523092) (lf 139654890127552)) (node (node (lf 114359947870348) (lf 9297870667660967264284) (lf 114359947870348) (lf 114359947870348)) (lf 35738222026805) (lf 1843409) (lf 3391803)) (node (node (lf 50031738740763) (lf 139649520484472) (lf 50031738740763) (lf 50031738740763)) (lf 565315) (lf 130307900350637) (lf 3539313)) (node (node (lf 855771900802187414) (lf 130851414065166) (lf 855771900802187414) (lf 855771900802187414)) (lf 1925315) (lf 16980549813) (lf 900827138461597726))) (node (node (node (lf 9597689991) (lf 1135014321366990912) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1949806) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14295834777) (lf 3227913)) (node (node (lf 46732801187861) (lf 1144008873822109724) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021021) (lf 15906676933) (lf 3162439)) (node (node (lf 33537051025429) (lf 1114120) (lf 33537051025429) (lf 33537051025429)) (lf 8412670170696942895236) (lf 69826438291503) (lf 3539325)) (node (node (lf 106113677910173) (lf 120956211920916) (lf 106113677910173) (lf 106113677910173)) (lf 7449747535) (lf 17114816747) (lf 954870334661230632))) (node (node (node (lf 13490135177) (lf 1144030866671910996) (lf 13490135177) (lf 13490135177)) (node (lf 1515687) (lf 8781713137456840015942) (lf 1515687) (lf 1515687)) (lf 16846119067) (lf 3408153)) (node (node (lf 1677910035) (lf 9298122869240100470812) (lf 1677910035) (lf 1677910035)) (lf 4362592315) (lf 15504023721) (lf 3359063)) (node (node (lf 88521223397517) (lf 81373255860236) (lf 88521223397517) (lf 88521223397517)) (lf 44535120453641) (lf 202317723697232) (lf 1008913529116033048)) (node (node (lf 15235080355) (lf 8707583863400931000346) (lf 15235080355) (lf 15235080355)) (lf 1513271053890756686) (lf 16980598973) (lf 125357413204068)))) (node (node (node (node (lf 1597575) (lf 900827139937992756) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 7231970441589584003104) (lf 3825541129) (lf 3825541129)) (lf 14295916741) (lf 140204511707326)) (node (node (lf 9597722761) (lf 1144039659006836836) (lf 9597722761) (lf 9597722761)) (lf 12953526425) (lf 9298167940976811278492) (lf 3244331)) (node (node (lf 10805780631) (lf 1026922981165400122) (lf 10805780631) (lf 10805780631)) (lf 1581121) (lf 15906726115) (lf 3539303)) (node (node (lf 18144022454287) (lf 120955675049996) (lf 18144022454287) (lf 18144022454287)) (lf 876635) (lf 8389599349) (lf 1026906486276390940))) (node (node (node (lf 565253) (lf 107214866939962) (lf 565253) (lf 565253)) (node (lf 7449600047) (lf 120959567364166) (lf 7449600047) (lf 7449600047)) (lf 188022327394326) (lf 3162371)) (node (node (lf 1543675923) (lf 8264898035527627112476) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 7181492323) (lf 3408193)) (node (node (lf 102815008792731) (lf 78074452492296) (lf 102815008792731) (lf 102815008792731)) (lf 1630403) (lf 130307497500845) (lf 3408249)) (node (node (lf 1318945) (lf 120955809267726) (lf 1318945) (lf 1318945)) (lf 8634058124478226382986) (lf 25233924212) (lf 1026927928028200990))) (node (node (node (lf 11208351879) (lf 1026930679290298440) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 114361826410556) (lf 134702859460757) (lf 134702859460757)) (lf 117661972889752) (lf 3244301)) (node (node (lf 99516339658901) (lf 783712105122873372) (lf 99516339658901) (lf 99516339658901)) (lf 106115557073053) (lf 1612349146651181094) (lf 3195211)) (node (node (lf 51131384569883) (lf 107761266884616) (lf 51131384569883) (lf 51131384569883)) (lf 98531217821735768226848834) (lf 140203907735727) (lf 3441023)) (node (node (lf 123705863954585) (lf 8117414150532183326740) (lf 123705863954585) (lf 123705863954585)) (lf 7449731087) (lf 9372081034554964132026) (lf 1026927928699289640))) (node (node (node (lf 1171595) (lf 117660831383638) (lf 1171595) (lf 1171595)) (node (lf 1368215) (lf 130855843250256) (lf 1368215) (lf 1368215)) (lf 68725987057755) (lf 3162395)) (node (node (lf 10671562903) (lf 9371954881531346681884) (lf 10671562903) (lf 10671562903)) (lf 4228341807) (lf 16175112361) (lf 3490135)) (node (node (lf 103914386186381) (lf 84671790792716) (lf 103914386186381) (lf 103914386186381)) (lf 110514274869385) (lf 1974511) (lf 1080971123154092056)) (node (node (lf 160535408869380) (lf 129752707727386) (lf 160535408869380) (lf 160535408869380)) (lf 8855446076609906966728) (lf 16980549853) (lf 138551552737404))))) (node (node (node (node (node (lf 155653) (lf 900827139535339566) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 8117450182627737239578) (lf 6912598055) (lf 6912598055)) (lf 14698586323) (lf 139104664527037)) (node (node (lf 17985404941) (lf 1080987068958376032) (lf 17985404941) (lf 17985404941)) (lf 8120639541) (lf 12839366271999406669852) (lf 3326235)) (node (node (lf 7895918115861830975622) (lf 1080949680529866780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523341855) (lf 126459139653800) (lf 3277149)) (node (node (lf 103914654638221) (lf 8117288045344570212364) (lf 103914654638221) (lf 103914654638221)) (lf 13490512009) (lf 958547) (lf 878294296783290396))) (node (node (node (lf 7158066364012550996100) (lf 107214464286772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 19999309870) (lf 8117504229121800667168) (lf 19999309870) (lf 19999309870)) (lf 16443482325) (lf 17114734785)) (node (node (lf 14027071631) (lf 1144040762276560998) (lf 14027071631) (lf 14027071631)) (lf 138001394393243) (lf 193520556802128) (lf 3506485)) (node (node (lf 12416393365) (lf 1008922876307046484) (lf 12416393365) (lf 12416393365)) (lf 1441187618913452064) (lf 62129722712165) (lf 3342701)) (node (node (lf 88521357615255) (lf 6936669404126758780942) (lf 88521357615255) (lf 88521357615255)) (lf 1925325) (lf 8389566549) (lf 1144021518205829148))) (node (node (node (lf 13221601413) (lf 963877535526600768) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1704016) (lf 131403384938639) (lf 131403384938639)) (lf 14430150857) (lf 3318163)) (node (node (lf 10403094675) (lf 837764099160358940) (lf 10403094675) (lf 10403094675)) (lf 106115557187765) (lf 1876069) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 84671522357256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 46734143692805) (lf 9298226494919463764140) (lf 3539321)) (node (node (lf 53330676293663) (lf 84672327663636) (lf 53330676293663) (lf 53330676293663)) (lf 14832738501) (lf 8389615675) (lf 1144021518340046878))) (node (node (node (lf 40134926082057) (lf 1144024269602144328) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036538004) (lf 130855037943876) (lf 134153036538004) (lf 134153036538004)) (lf 8255152219) (lf 3211535)) (node (node (lf 6641530511650192507012) (lf 9297996768450533867548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100905971869) (lf 16040911047) (lf 3211601)) (node (node (lf 51129505521677) (lf 120955406614536) (lf 51129505521677) (lf 51129505521677)) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 107213927677976)) (node (node (lf 12953329821) (lf 120956211920916) (lf 12953329821) (lf 12953329821)) (lf 13893165199) (lf 14020088513050675347548) (lf 107214867365946)))) (node (node (node (node (lf 1106053) (lf 1026927929101942830) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 120956614574106) (lf 15503532199) (lf 15503532199)) (lf 1744981) (lf 210015244730478)) (node (node (lf 1171471) (lf 1035953267949748324) (lf 1171471) (lf 1171471)) (lf 3825541145) (lf 139103322218709) (lf 3227941)) (node (node (lf 10330320810210796666888) (lf 1144000075715772444) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17114341567) (lf 7449976939) (lf 3440993)) (node (node (lf 121508719730829) (lf 120955675049996) (lf 121508719730829) (lf 121508719730829)) (lf 13490495625) (lf 2056437) (lf 878304192388087836))) (node (node (node (lf 73733) (lf 900827140340645946) (lf 73733) (lf 73733)) (node (lf 15839232173) (lf 1540156) (lf 15839232173) (lf 15839232173)) (lf 16443416725) (lf 16980385985)) (node (node (lf 14027071625) (lf 138551552344184) (lf 14027071625) (lf 14027071625)) (lf 137451571470490) (lf 15101304993) (lf 3424567)) (node (node (lf 6789122479188201341064) (lf 125355869274212) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953559201) (lf 1639378441600868458) (lf 3441009)) (node (node (lf 105014032031887) (lf 120955809267726) (lf 105014032031887) (lf 105014032031887)) (lf 1925327) (lf 7852433461) (lf 878300893987373086))) (node (node (node (lf 4764803079) (lf 1035935129564659776) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 129757136912476) (lf 130853629116558) (lf 130853629116558)) (lf 14430052505) (lf 3383707)) (node (node (lf 29139004497941) (lf 1080958479038808092) (lf 29139004497941) (lf 29139004497941)) (lf 103916399665325) (lf 15906676963) (lf 3260741)) (node (node (lf 33537319477275) (lf 108860778528776) (lf 33537319477275) (lf 33537319477275)) (lf 8412670172896167502018) (lf 62129856897071) (lf 3391869)) (node (node (lf 53330676293657) (lf 8117288049742616723476) (lf 53330676293657) (lf 53330676293657)) (lf 14832738445) (lf 16980599019) (lf 878304193193394216))) (node (node (node (lf 9740205152083657170948) (lf 1080980471888609364) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516119) (lf 120959567364166) (lf 516119) (lf 516119)) (lf 16846135515) (lf 3391763)) (node (node (lf 7822230220957683957892) (lf 8265096193911231774748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9298010295745849426076) (lf 1071983720075411622) (lf 3391829)) (node (node (lf 51131384569877) (lf 8117206980551277395980) (lf 51131384569877) (lf 51131384569877)) (lf 1646665) (lf 1657386792662171728) (lf 878307490654584856)) (node (node (lf 123708011454617) (lf 7231844337501482516506) (lf 123708011454617) (lf 123708011454617)) (lf 62128917192777) (lf 14020088509751603462204) (lf 117660831809622)))) (node (node (node (node (lf 1597573) (lf 1135014320159031342) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 107762877497376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 64327135043605) (lf 17114816751)) (node (node (lf 11745353871) (lf 125357412778084) (lf 11745353871) (lf 11745353871)) (lf 12416622761) (lf 9298167940976811344076) (lf 3457321)) (node (node (lf 10330428900450345582600) (lf 7084360464600666636328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819226783) (lf 8255299691) (lf 3424615)) (node (node (lf 8117414157133615939724) (lf 7305757406889440149516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 745551) (lf 2056403) (lf 954870333855924252))) (node (node (node (lf 4630618117) (lf 1026922978950807610) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 129755526299716) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 139654889996480)) (node (node (lf 114359947870344) (lf 9371657643955939688476) (lf 114359947870344) (lf 114359947870344)) (lf 35738222026781) (lf 15101206689) (lf 3506491)) (node (node (lf 50031738707987) (lf 1144052855360962684) (lf 50031738707987) (lf 50031738707987)) (lf 581699) (lf 139104396091621) (lf 3391859)) (node (node (lf 855771900802187406) (lf 8117450176030667472910) (lf 855771900802187406) (lf 855771900802187406)) (lf 1925339) (lf 16443547861) (lf 954870333990141982))) (node (node (node (lf 10134560903) (lf 954873085252239432) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 130857722298476) (lf 1482805) (lf 1482805)) (lf 15101141145) (lf 3326217)) (node (node (lf 83417800140907063963435012) (lf 7822203199355556839452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115557138605) (lf 16443547845) (lf 3211591)) (node (node (lf 51129237069845) (lf 129751499767816) (lf 51129237069845) (lf 51129237069845)) (lf 8412670172895966150788) (lf 110621361578709332567834702) (lf 3359103)) (node (node (lf 123705863954589) (lf 1212436) (lf 123705863954589) (lf 123705863954589)) (lf 5436465167) (lf 17114816731) (lf 963877533915988008))) (node (node (node (lf 13490266249) (lf 1008923977362178134) (lf 13490266249) (lf 13490266249)) (node (lf 1515671) (lf 120960238452816) (lf 1515671) (lf 1515671)) (lf 1126020867820241050) (lf 3424537)) (node (node (lf 2080579607) (lf 9371909845535072895004) (lf 2080579607) (lf 2080579607)) (lf 4362592303) (lf 16175128777) (lf 3408215)) (node (node (lf 103914654638235) (lf 8117234002149041668108) (lf 103914654638235) (lf 103914654638235)) (lf 44535120437257) (lf 16175194349) (lf 1026904287253135384)) (node (node (lf 15167963299) (lf 107762474844186) (lf 15167963299) (lf 15167963299)) (lf 15101206729) (lf 139105067180253) (lf 126456924831846)))) (node (node (node (node (lf 1204363) (lf 954870335466537012) (lf 1204363) (lf 1204363)) (node (lf 1333096278779019272) (lf 8117450185926272122912) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 14295916693) (lf 17114833137)) (node (node (lf 10805698701) (lf 1144039662764933220) (lf 10805698701) (lf 10805698701)) (lf 12416524441) (lf 9298154428528259072156) (lf 3309867)) (node (node (lf 10268893321) (lf 102266125090874) (lf 10268893321) (lf 10268893321)) (lf 1441187619047702584) (lf 16846266603) (lf 3178861)) (node (node (lf 18144022421519) (lf 8707854071681992327180) (lf 18144022421519) (lf 18144022421519)) (lf 1486246157188972610) (lf 8121131109) (lf 1026927927893983260))) (node (node (node (lf 9463472261) (lf 1135014320964337722) (lf 9463472261) (lf 9463472261)) (node (lf 7449468943) (lf 1622086) (lf 7449468943) (lf 7449468943)) (lf 14430134471) (lf 3195139)) (node (node (lf 1812111379) (lf 8855193845887406506012) (lf 1812111379) (lf 1812111379)) (lf 35738221977629) (lf 15504023779) (lf 3440961)) (node (node (lf 6862900449933387776138) (lf 8117206978352254140424) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1728707) (lf 9298240007368016167116) (lf 3424633)) (node (node (lf 35736342749213) (lf 8707854072781503954958) (lf 35736342749213) (lf 35736342749213)) (lf 14027432133) (lf 206716307144760) (lf 1035935127282958366))) (node (node (node (lf 13355835527) (lf 1035937878545055816) (lf 13355835527) (lf 13355835527)) (node (lf 103366442524820) (lf 8707854098070271393852) (lf 103366442524820) (lf 103366442524820)) (lf 123159665246360) (lf 3260685)) (node (node (lf 117108525703317) (lf 9297942725255005323292) (lf 117108525703317) (lf 117108525703317)) (lf 139101174472877) (lf 1612345298024710182) (lf 3244363)) (node (node (lf 18143888187405) (lf 8707745983091911983112) (lf 18143888187405) (lf 18143888187405)) (lf 98530627489893313900199942) (lf 140203773452463) (lf 3473791)) (node (node (lf 12953329823) (lf 8117450179329202356244) (lf 12953329823) (lf 12953329823)) (lf 14027448519) (lf 2072701) (lf 107213658980392))) (node (node (node (lf 1269899) (lf 1135024766928781398) (lf 1269899) (lf 1269899)) (node (lf 104465954029718) (lf 8781713142954398154832) (lf 104465954029718) (lf 104465954029718)) (lf 68725987057749) (lf 3195163)) (node (node (lf 14429659287) (lf 8855464061865049227292) (lf 14429659287) (lf 14429659287)) (lf 4228341791) (lf 15369576617) (lf 3539287)) (node (node (lf 121506572230797) (lf 7305604284502109274124) (lf 121506572230797) (lf 121506572230797)) (lf 14027399367) (lf 16175194321) (lf 107212585238552)) (node (node (lf 160535408967684) (lf 130852219371546) (lf 160535408967684) (lf 160535408967684)) (lf 5839167571) (lf 16980549821) (lf 139651064365182))))) (node (node (node (node (node (lf 155655) (lf 954870335063883822) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 107762474844186) (lf 11342766243) (lf 11342766243)) (lf 14698602707) (lf 139104127525053)) (node (node (lf 147336437276676) (lf 123158389522528) (lf 147336437276676) (lf 147336437276676)) (lf 4362543145) (lf 12839492374438441861148) (lf 3440927)) (node (node (lf 1253401) (lf 9298239962830412316700) (lf 1253401) (lf 1253401)) (lf 12953575611) (lf 131956832010408) (lf 3293533)) (node (node (lf 121506840682637) (lf 87970325725196) (lf 121506840682637) (lf 121506840682637)) (lf 14027399365) (lf 1007699) (lf 107213927710748))) (node (node (node (lf 1089541) (lf 1135014320561684532) (lf 1089541) (lf 1089541)) (node (lf 19999309882) (lf 120957017227296) (lf 19999309882) (lf 19999309882)) (lf 14832803989) (lf 17114603713)) (node (node (lf 10805682313) (lf 131954482544752) (lf 10805682313) (lf 10805682313)) (lf 104466222637210) (lf 193520556802080) (lf 3522869)) (node (node (lf 10805780617) (lf 1026937274816561236) (lf 10805780617) (lf 10805780617)) (lf 12953575613) (lf 68727060930667) (lf 3285391)) (node (node (lf 88521357615247) (lf 84671925010446) (lf 88521357615247) (lf 88521357615247)) (lf 1679499) (lf 8389566517) (lf 878294296917508126))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 129756331606096) (lf 131404458745999) (lf 131404458745999)) (lf 14430150809) (lf 3326211)) (node (node (lf 14161191059) (lf 954857689472204828) (lf 14161191059) (lf 14161191059)) (lf 106115557187757) (lf 7315693667) (lf 3178821)) (node (node (lf 1286173) (lf 7305631303900850290696) (lf 1286173) (lf 1286173)) (lf 11953868501719538221060) (lf 9298240007367613317292) (lf 3187075)) (node (node (lf 35736342732825) (lf 7231817312605183361044) (lf 35736342732825) (lf 35736342732825)) (lf 15906480325) (lf 8523833403) (lf 107213927809064))) (node (node (node (lf 9740205143286557491204) (lf 1008922877850550356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 516153) (lf 8117504250012521594950) (lf 516153) (lf 516153)) (lf 6241869851) (lf 3244303)) (node (node (lf 7822122132367603810436) (lf 7822320292945868685340) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100905906333) (lf 16040911015) (lf 3244369)) (node (node (lf 51131384602653) (lf 8707854069482969071624) (lf 51131384602653) (lf 51131384602653)) (lf 8486430125394151096454) (lf 9372026984762097385646) (lf 878297595049787416)) (node (node (lf 15100813469) (lf 129752305074196) (lf 15100813469) (lf 15100813469)) (lf 16040714383) (lf 14020088513050675347516) (lf 107215270019136)))) (node (node (node (node (lf 1138821) (lf 1035935128356700206) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 8707854079378573721626) (lf 15503515811) (lf 15503515811)) (lf 51132995625029) (lf 1720444884832075838)) (node (node (lf 1216014782356905990) (lf 1035953271707844708) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 8120639529) (lf 123709890928797) (lf 3309861)) (node (node (lf 10330428900450345598996) (lf 9372080982320913285148) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819325103) (lf 7315742819) (lf 3490145)) (node (node (lf 6936696433977169445004) (lf 1146892) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1712329) (lf 2007267) (lf 878307490923020316))) (node (node (node (lf 4630585349) (lf 954870335869190202) (lf 4630585349) (lf 4630585349)) (node (lf 15839109260) (lf 114362363281476) (lf 15839109260) (lf 15839109260)) (lf 134705007206597) (lf 16175079617)) (node (node (lf 87970460827784) (lf 1144052856904466556) (lf 87970460827784) (lf 87970460827784)) (lf 137451705688218) (lf 15101305041) (lf 3522871)) (node (node (lf 1269787) (lf 1135032461966671972) (lf 1269787) (lf 1269787)) (lf 12953526433) (lf 1639378441399517284) (lf 3457393)) (node (node (lf 7010483411371519295630) (lf 1163278) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1695883) (lf 16980549861) (lf 878304192522305566))) (node (node (node (lf 1543626759) (lf 1080971125838446656) (lf 1543626759) (lf 1543626759)) (node (lf 130854635823246) (lf 130856648556636) (lf 130854635823246) (lf 130854635823246)) (lf 15101239497) (lf 3178761)) (node (node (lf 46731190542357) (lf 94568469954588) (lf 46731190542357) (lf 46731190542357)) (lf 103916399599773) (lf 15369789637) (lf 3293509)) (node (node (lf 51129505521691) (lf 114358336749576) (lf 51129505521691) (lf 51129505521691)) (lf 7822338331541218279556) (lf 69826572574767) (lf 3416479)) (node (node (lf 10625756950164884652056) (lf 87970862596116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15906480269) (lf 16980599003) (lf 878307491728326696))) (node (node (node (lf 10268778631) (lf 116561319755860) (lf 10268778631) (lf 10268778631)) (node (lf 1396149973103722518) (lf 129755660517446) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14832853147) (lf 3227925)) (node (node (lf 7822230220957885309060) (lf 8412670146501176623132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9298023808193998979228) (lf 16175128805) (lf 3490133)) (node (node (lf 51131384569869) (lf 5682263784414951669772) (lf 51131384569869) (lf 51131384569869)) (lf 44535120453701) (lf 202317723713644) (lf 900827138058944536)) (node (node (lf 15101075617) (lf 8117288053041151606810) (lf 15101075617) (lf 15101075617)) (lf 1513262256791076936) (lf 16980599021) (lf 123158389948512)))) (node (node (node (node (lf 1204359) (lf 878304193998700596) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 120957017227296) (lf 1384489) (lf 1384489)) (lf 12544308438262509879316) (lf 17114816703)) (node (node (lf 13892837519) (lf 1135032459752079460) (lf 13892837519) (lf 13892837519)) (lf 12416622745) (lf 8265136760400524181660) (lf 3162411)) (node (node (lf 84122774184073) (lf 1080962878159061044) (lf 84122774184073) (lf 84122774184073)) (lf 17114325167) (lf 909419) (lf 3457383)) (node (node (lf 8117414157133615890572) (lf 8117450174931155845132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 745539) (lf 137455329886418) (lf 963877533110681628))) (node (node (node (lf 172037) (lf 1026927929907249210) (lf 172037) (lf 172037)) (node (lf 3154436111) (lf 130855037943876) (lf 3154436111) (lf 3154436111)) (lf 188022327492630) (lf 139654084690112)) (node (node (lf 114359947853960) (lf 774711505353768988) (lf 114359947853960) (lf 114359947853960)) (lf 68723839311931) (lf 1843361) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 76974940848136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 680003) (lf 132507057823917) (lf 3252619)) (node (node (lf 855771900802154638) (lf 107761669537806) (lf 855771900802154638) (lf 855771900802154638)) (lf 1794187) (lf 16443547829) (lf 1008913529518686238))) (node (node (node (lf 11208302727) (lf 963880284506996808) (lf 11208302727) (lf 11208302727)) (node (lf 4094074901) (lf 8117450201319434911804) (lf 4094074901) (lf 4094074901)) (lf 123159665344712) (lf 3178765)) (node (node (lf 83418980840616371454885892) (lf 8264925057125391384604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115557138589) (lf 1099008066820260036) (lf 3227975)) (node (node (lf 33537051025421) (lf 130851011411976) (lf 33537051025421) (lf 33537051025421)) (lf 1630279) (lf 110620845065368920025317422) (lf 3383707)) (node (node (lf 10805829785) (lf 129752305074196) (lf 10805829785) (lf 10805829785)) (lf 7449731143) (lf 17114816699) (lf 1008913530189774888))) (node (node (node (lf 7379454317793297612932) (lf 1026938375871692886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564839) (lf 8707854109065387671632) (lf 1564839) (lf 1564839)) (lf 1810525) (lf 3490073)) (node (node (lf 5838675991) (lf 8855446047466539712540) (lf 5838675991) (lf 5838675991)) (lf 4362592287) (lf 16175128745) (lf 3424599)) (node (node (lf 86322065875085) (lf 81373255860236) (lf 86322065875085) (lf 86322065875085)) (lf 13490512069) (lf 16175194349) (lf 1026927927625547800)) (node (node (lf 6778429481) (lf 120956614574106) (lf 6778429481) (lf 6778429481)) (lf 16174948553) (lf 139105067180221) (lf 131954482970736)))) (node (node (node (node (lf 1335443) (lf 1008913530995081268) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 107762877497376) (lf 11342766217) (lf 11342766217)) (lf 121510330785989) (lf 17114833121)) (node (node (lf 14026924173) (lf 1080990367493259366) (lf 14026924173) (lf 14026924173)) (lf 1531963) (lf 9298167940976408625308) (lf 3440943)) (node (node (lf 10805780629) (lf 1135009372222488634) (lf 10805780629) (lf 10805780629)) (lf 11806208975238779568160) (lf 16040943843) (lf 3195245)) (node (node (lf 17044242358287) (lf 129751768203276) (lf 17044242358287) (lf 17044242358287)) (lf 1695949) (lf 8121131093) (lf 1080971123422527516))) (node (node (node (lf 10000343173) (lf 1144021520219095098) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 129755660517446) (lf 61026049777679) (lf 61026049777679)) (lf 14430036119) (lf 3227907)) (node (node (lf 5570207763) (lf 9297915703657241051164) (lf 5570207763) (lf 5570207763)) (lf 68723839311925) (lf 15369789603) (lf 3473729)) (node (node (lf 8043492070650799079562) (lf 78074452492296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1859779) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 53328528793629) (lf 129751902421006) (lf 53328528793629) (lf 53328528793629)) (lf 14832771277) (lf 25233924152) (lf 1080971123556745246))) (node (node (node (lf 13355901063) (lf 1080973874818842696) (lf 13355901063) (lf 13355901063)) (node (lf 134153036562613) (lf 108864805060676) (lf 134153036562613) (lf 134153036562613)) (lf 123159531028632) (lf 3293453)) (node (node (lf 99516071190661) (lf 9371729701549977747484) (lf 99516071190661) (lf 99516071190661)) (lf 139101174472861) (lf 1612349146650951718) (lf 3293515)) (node (node (lf 33537319477269) (lf 8707754990291166740488) (lf 33537319477269) (lf 33537319477269)) (lf 98531217785703672605851654) (lf 9372026984762366017742) (lf 3506559)) (node (node (lf 15100813471) (lf 8117459186528457113620) (lf 15100813471) (lf 15100813471)) (lf 16040730831) (lf 68727732019293) (lf 1135014319756378152))) (node (node (node (lf 1155085) (lf 1026943869671735392) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 129757136912476) (lf 4362543157) (lf 4362543157)) (lf 53332555767837) (lf 3244315)) (node (node (lf 14429642899) (lf 1026906485001322524) (lf 14429642899) (lf 14429642899)) (lf 8523341883) (lf 16174882985) (lf 3539291)) (node (node (lf 88521223348365) (lf 8117261023746805940236) (lf 88521223348365) (lf 88521223348365)) (lf 14027399367) (lf 1974509) (lf 1135014318682636312)) (node (node (lf 1368103) (lf 7231970438291049119770) (lf 1368103) (lf 1368103)) (lf 5839151123) (lf 16980484317) (lf 878300895061114926))))) (node (node (node (node (node (lf 548883) (lf 1008913530592428078) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 108861986488346) (lf 11745435815) (lf 11745435815)) (lf 14430134419) (lf 9335178535360133824700)) (node (node (lf 11611119757) (lf 1135030264486920288) (lf 11611119757) (lf 11611119757)) (lf 4362543129) (lf 12839492372788973043740) (lf 3490079)) (node (node (lf 18143619768329) (lf 9372026939125384740892) (lf 18143619768329) (lf 18143619768329)) (lf 12953575599) (lf 131956697792680) (lf 3342685)) (node (node (lf 103914386137229) (lf 108861046964236) (lf 103914386137229) (lf 103914386137229)) (lf 1646789) (lf 811091) (lf 878297595318222876))) (node (node (node (lf 872488965) (lf 1144021519816441908) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 8707854082677108604960) (lf 130304812884109) (lf 130304812884109)) (lf 16443416773) (lf 16980517089)) (node (node (lf 14026907785) (lf 1135039060579942512) (lf 14026907785) (lf 14026907785)) (lf 137451705696443) (lf 1585320401323032608) (lf 3359031)) (node (node (lf 12416458905) (lf 1135023665873649748) (lf 12416458905) (lf 12416458905)) (lf 12953575585) (lf 68727060930661) (lf 3309935)) (node (node (lf 105014166282395) (lf 107761669537806) (lf 105014166282395) (lf 105014166282395)) (lf 1695939) (lf 7852564565) (lf 107213927727134))) (node (node (node (lf 1105927) (lf 1026926277485690944) (lf 1105927) (lf 1105927)) (node (lf 104465350049934) (lf 130855843250256) (lf 104465350049934) (lf 104465350049934)) (lf 15101255881) (lf 3514795)) (node (node (lf 10403111059) (lf 1008900885000749084) (lf 10403111059) (lf 10403111059)) (lf 106115557187741) (lf 6778806341) (lf 3195205)) (node (node (lf 18143888236565) (lf 7674566185375712411656) (lf 18143888236565) (lf 18143888236565)) (lf 11953940559313576148996) (lf 1957999) (lf 3219847)) (node (node (lf 53328528777241) (lf 8117261028144852451348) (lf 53328528777241) (lf 53328528777241)) (lf 13758931085) (lf 8255135803) (lf 878297596123529256))) (node (node (node (lf 9740205152082650513412) (lf 1026937276360065108) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 466967) (lf 114362497499206) (lf 466967) (lf 466967)) (lf 12765696388745191374874) (lf 3260687)) (node (node (lf 7822230220957885309074) (lf 8265042150715703230492) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 9298023808194401697964) (lf 15503777959) (lf 3293521)) (node (node (lf 33537050976269) (lf 129751499767816) (lf 33537050976269) (lf 33537050976269)) (lf 8486466154191170060422) (lf 1974385) (lf 878300893584719896)) (node (node (lf 12953329817) (lf 130851816718356) (lf 12953329817) (lf 12953329817)) (lf 1071971074416623758) (lf 14020088513050675216444) (lf 109964250415176)))) (node (node (node (node (lf 1204357) (lf 1080971124630487086) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 129752707727386) (lf 11745419399) (lf 11745419399)) (lf 64327672045637) (lf 210015244730430)) (node (node (lf 1216014783430647814) (lf 1080989267981631588) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8120639513) (lf 139103322218653) (lf 3326245)) (node (node (lf 10330428896601853558792) (lf 1026915283644481566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819325087) (lf 8255283307) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 129751768203276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14027399305) (lf 2007251) (lf 900805696709787676))) (node (node (node (lf 1409392645) (lf 963877535123947578) (lf 1409392645) (lf 1409392645)) (node (lf 129754989961356) (lf 120959433146436) (lf 129754989961356) (lf 129754989961356)) (lf 121510330671253) (lf 139654890127584)) (node (node (lf 114358739894408) (lf 810731503863889944) (lf 114358739894408) (lf 114358739894408)) (lf 1548349) (lf 15101304993) (lf 3359035)) (node (node (lf 32437673631771) (lf 138550008840312) (lf 32437673631771) (lf 32437673631771)) (lf 869299194305118368) (lf 139104396091627) (lf 3482023)) (node (node (lf 720663361889681550) (lf 129751902421006) (lf 720663361889681550) (lf 720663361889681550)) (lf 1794243) (lf 16980549845) (lf 878307491057238046))) (node (node (node (lf 4764852231) (lf 107215269593152) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1933420) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101239449) (lf 3211529)) (node (node (lf 46732801155093) (lf 1135001674567352348) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021037) (lf 16443613413) (lf 3342661)) (node (node (lf 15944730714125) (lf 120955406614536) (lf 15944730714125) (lf 15944730714125)) (lf 8412634141899923931268) (lf 61030076833839) (lf 3441021)) (node (node (lf 10805829789) (lf 107762072190996) (lf 10805829789) (lf 10805829789)) (lf 5436465223) (lf 16980598971) (lf 900827139132686376))) (node (node (node (lf 11342651529) (lf 1135023667417153620) (lf 11342651529) (lf 11342651529)) (node (lf 1564857) (lf 130855172161606) (lf 1564857) (lf 1564857)) (lf 14698569883) (lf 3375385)) (node (node (lf 1237015) (lf 9298113862040845713436) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 15504023753) (lf 3539285)) (node (node (lf 88521223397525) (lf 5903624713299868942348) (lf 88521223397525) (lf 88521223397525)) (lf 40136939708425) (lf 202317723713616) (lf 954870333587488792)) (node (node (lf 8265006124671624773784) (lf 87971265249306) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1513271052884099144) (lf 16980599005) (lf 125355869429860)))) (node (node (node (node (lf 1335431) (lf 878307492533633076) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 1310752) (lf 2751782921) (lf 2751782921)) (lf 14832804051) (lf 17114718399)) (node (node (lf 7600842271574514024582) (lf 1135032463510175844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12953526441) (lf 9298167940976811344028) (lf 3195179)) (node (node (lf 10268893333) (lf 954865387127341114) (lf 10268893333) (lf 10268893333)) (lf 17114325151) (lf 16040960235) (lf 3506535)) (node (node (lf 1302559) (lf 108861046964236) (lf 1302559) (lf 1302559)) (lf 876611) (lf 2007157) (lf 1008913529384468508))) (node (node (node (lf 4630683653) (lf 1080971125435793466) (lf 4630683653) (lf 4630683653)) (node (lf 4228243471) (lf 114362497499206) (lf 4228243471) (lf 4228243471)) (lf 1540278906820018198) (lf 138554573062336)) (node (node (lf 1204243) (lf 6420223628153316507676) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 6913040483) (lf 3375425)) (node (node (lf 10404369013426366930962) (lf 76974940848136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 139104127590573) (lf 3375481)) (node (node (lf 855771350710796430) (lf 8117459183229922230286) (lf 855771350710796430) (lf 855771350710796430)) (lf 1925259) (lf 16443416757) (lf 1026907585788018718))) (node (node (node (lf 13355786375) (lf 1008916280780783688) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950966136852) (lf 8117459208518689669180) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 123159665344664) (lf 3195149)) (node (node (lf 99516071190675) (lf 8412499009715336232988) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472885) (lf 1892455) (lf 3162443)) (node (node (lf 51129237069837) (lf 8117450172732132589576) (lf 51129237069837) (lf 51129237069837)) (lf 56630687899719) (lf 132507192058031) (lf 3408255)) (node (node (lf 106113677910169) (lf 130851816718356) (lf 106113677910169) (lf 106113677910169)) (lf 5302181903) (lf 16846119099) (lf 1026913083346157608))) (node (node (node (lf 1155211) (lf 1080981571400237142) (lf 1155211) (lf 1155211)) (node (lf 1564823) (lf 129756331606096) (lf 1564823) (lf 1564823)) (lf 53332555817045) (lf 3522841)) (node (node (lf 5838725143) (lf 1008892086491807772) (lf 5838725143) (lf 5838725143)) (lf 8523358271) (lf 16175112393) (lf 3473751)) (node (node (lf 103914386186389) (lf 5903651734897633214476) (lf 103914386186389) (lf 103914386186389)) (lf 13490512069) (lf 132507192107217) (lf 1035935126880305176)) (node (node (lf 160535408967720) (lf 1261594) (lf 160535408967720) (lf 160535408967720)) (lf 16175079633) (lf 16980549869) (lf 13087637624)))) (node (node (node (node (lf 1597587) (lf 1026927929504596020) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 7674737335355692335136) (lf 12416524425) (lf 12416524425)) (lf 121510330785941) (lf 17114833089)) (node (node (lf 10805698697) (lf 126456924405862) (lf 10805698697) (lf 10805698697)) (lf 4094124059) (lf 1843297) (lf 3391797)) (node (node (lf 101715094446217) (lf 1144016571477246010) (lf 101715094446217) (lf 101715094446217)) (lf 1441187619047702560) (lf 16846282987) (lf 3244397)) (node (node (lf 34636696870927) (lf 81373390077966) (lf 34636696870927) (lf 34636696870927)) (lf 1679555) (lf 8121131061) (lf 107212853674012))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 130855172161606) (lf 61027123585039) (lf 61027123585039)) (lf 118211594469526) (lf 3252619)) (node (node (lf 10109185061857406386195) (lf 9371702679952213475356) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 68723839311901) (lf 15504007331) (lf 3506497)) (node (node (lf 8043618172539944263818) (lf 81372987424776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1613893) (lf 8855504637150434525356) (lf 3473785)) (node (node (lf 35736342749209) (lf 130851414065166) (lf 35736342749209) (lf 35736342749209)) (lf 15906513101) (lf 2056315) (lf 107212987891742))) (node (node (node (lf 13356032135) (lf 109964249989192) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675520925844) (lf 120959433146436) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1794139) (lf 3326221)) (node (node (lf 117110136316053) (lf 8855247889082935050268) (lf 117110136316053) (lf 117110136316053)) (lf 103915996946589) (lf 16040911075) (lf 3342667)) (node (node (lf 51129505521685) (lf 8117504215927661133832) (lf 51129505521685) (lf 51129505521685)) (lf 98531217821735768159698950) (lf 9372026984762366017710) (lf 878287699444989976)) (node (node (lf 10805813401) (lf 108861583835156) (lf 10805813401) (lf 10805813401)) (lf 14027448463) (lf 68727329235005) (lf 1144021519011135528))) (node (node (node (lf 147336437276676) (lf 1026943873429831776) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825639465) (lf 130856648556636) (lf 3825639465) (lf 3825639465)) (lf 68725987057693) (lf 3277083)) (node (node (lf 14429708439) (lf 9298185919634883772444) (lf 14429708439) (lf 14429708439)) (lf 4228243487) (lf 131956832239816) (lf 3178845)) (node (node (lf 103914654638229) (lf 84671790792716) (lf 103914654638229) (lf 103914654638229)) (lf 1646791) (lf 1974481) (lf 1144021517937393688)) (node (node (lf 3154452519) (lf 7305757414586021543962) (lf 3154452519) (lf 3154452519)) (lf 6107586579) (lf 16980484285) (lf 878304193596047406))))))
set_option maxRecDepth 524288 in
private def p19437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa004c74700111b6e38786f88db31c3c37645898e9a162205fc74d017d1b5e3a6874a8d631d34358463d8e6a18f236ac7350da919ae3a2866a8c731d1431c44678dfa119a1cdc6db07351aae36c839a8d531b741cd466b8dae0e6a136c6ab04d918ee354826c817f19ac05f40098c760022322c6450011190632080088c7b18f400446398c720022551c3d715452e2e01f834e963f0cdc58f4b2180ee2c8258ec3011639244e1468912827f01ec09f413b80f604ea0a0c07b0281050e03d814286d30ce41b4436186720d82549c0791525025e03c8096915f0a24457413d80f604f2204c33b0811022603b8088869b0cdc1a6436786720d9a1b1c33906c5130619e84c086970cdc1a54353866e0d4a1a8c33706a10d3e19b834e885f0cdc217469d866e1a7257cc14f01762be40424b898d8e193a5c3c3e107712d3e2358b4e968b0f0c5a247278d0a0682384c7090e4d2e1626684d30b2901563a380548caf00cc264863e80ab195c040405380a6015413d4b838e3e14a25c0c0271701194e35a865297032dfc3718b6300fd2dfe1b883ee96fb012c59f4b7b871a116a5bcc5ad0c0d2dde148829901c52dd60d4827a96e729cc2f08a76969f11a42ca4a79969e0f5453c47058e0a14b25b8c21f04f51ab613686c30d5919ee3a3867a96df0a5c1974b6d8eb22dae39d85b896d3141c28284bb09d52bf619b83c3071600fc57e4b67866e0eec1a64b658c9e2d8e3a386568e4b12b41fc470383b618d2365c7030e4a1b2a4bfcb63133205644bf4b6382aa05b45054b5b8bc214aa34acb5b0d29091630b82450ac51cce184873303692d8618782a88e6709cc19747138e7a1c4a38ec4010b29162639985888d0f01040ba80c301d501ae387868680d31c743a386e2800301ac000806896bf09dc1974ae78afe2b9a06ac0d50cdb1cd43364b5d817604da385c73b0e152d6e3a286c48deb1cf437a4b59840e09225abc5790c5d034e12a80d28a3b147c28e859496ab0a441974b53866e00fc1c4834e8e431974384872116a313242944b4f94ce29be1e88a6e969b041407247818f02076c3c64b4b8b9e0a9a5a4c33d0b292d1e14c832e8cbf1ad432f4b4588421252380c7470e012d0e02880b49683009c0404b3f804e019a59ec32b0c652cee07282d501d12ce60a48b2701762be233fc7250cfd2cde01f80748bf717c42fd8594966b015c1bc836496672cbc040470596461c12598c327065a09ea597ca9d0a552cb6271837706c92cae2ed852a965318dc2ac863295ef00cc57b411f843e047c03a442f808a0f0c217834c964f00bc0ad807e964b08045414b238e121c82590c3c701110b2e165825c963f00fc1c48350963b17042a6860c9637036458cc29504bd2c5e25a8636836f09cc13781b68dbf1b7c1cd4b158d8e1b8a589c03301020fb4588c65f0d6a1ba2587c4ab09312c3603c8aea8ca31cd43284b0b8afa14ea1d6c07900ee0eb40584adb852e01d23a9cadb0ea52c1e3a3871c8d4f1a9c12b4b03960e06e4581857f075b0e9403b83ad00f20fe41c780ac961304bc1504b0789622c0a582c06f01591d563aa8752960706e4580c07700f202c257fcaf501011b1e3a386c695fb10841a64afb8af60fe257cc1350cf2195257bc07f068a2bd632f86b50d9d199636a87350cc91a8639e86a095e7033c12b46af8eaa1aba578c313048d2bbe07b8ade95d70c1c5754aed89961652565cacb04ad2b1e563825695d7081c1234ae9875a0e94573c38d07f12b9620b859495c7006c006811d01c5094618a8559040e0942570c3150ac12b7e2ce8a990b761bc656d86f095af07fc56c46a586222b5a324c6490d491bae3a686ea95bb054c4f546758b62097a323c6750c8e1d042dd4adb8eaa1cda56cc28d0e5d1a4e349821a95af01ec2ea82ac95ab034423e812f138d2b4e35d873b8e7a1cea568c111159f2b0c3a0472f843616ec349c6930e5e1cfa566c29104bd2b2e34f8738836703e418b81ac835f06bc13b81b292ef054c4bb46c18c921b02339c73d0ce52b2637b87158e5e1c52563c10d0ce31a7c33846a78d721a7e3a6869e8c97192c353826c954f1aec348c73d0d211c463aa87108cdf04341368aa70cdd1cb6397872c9383058c4e04ac58b6a09824e5c12500e913760ab814913950d5e2a5835709b92b0e3238674958317542ca424d896e093255fc12100e92af63aa86f0849b0d5c26d424b849609d412642ab8b9e0aaa489c2890506244a548c26d154e1ada38fc71f0d931cd4364469d80862a42120c24104da1a7439e86aa86cb0ce41b24abb8e8a1a5231fc0810cb218fc36483469573196c55bc7250e052ad619884c9068d1a6e19884c900720d1a321c6430d352ace28b83b8956300e4198834703f62abe366868d8e121a3234bc7470d2d2ab60478a9f953e1a5a345c0310d160202555c5e10a591bce21a85890de61d3439946d18e8a1b42554c5110a512a9e3aa86a6954b1a543a286549547013c0474aa18caa19863a286608cf31d1433c4a9f8e8e198a54ec7210e121972345c1f90cb21cd43454a9b88f6168c2f3470d8e1e1c3254cc3fb08692a5e105827a952b0c442ea82a895270f9404b4a91878e0d3a547c2f503860c82546c55b151708442754a89887e03ec22e4a87810e08c2542c27d05620c6a541c4b709b122be13e8287115d) (ReplayFast.packedGroup 6 0x328e1e1834a994316742dd4c9f8796062c0444c9d8bf218da64dc02d17123262648c0df192132661b9802d00c9325e0198080992b0f4c0474c5596c61b8c1f745758aea3152323c28f019e191a649c4cb169d2f760198bdc81fb03f40114c918b6e0982647c5c118c6179c646c6d70ead173617981ff0b99322e01b83449913167c6094c878e761caa642c6af0e91320e1c8845a990300cc57f834498ff0f3c1f74c7d8092019a31fc3310c7d31ee0258c5698f3054452c4c778caa020257dc3dd15f531d628583d10cd52ae60b4802f1572120a597c50f06da1b8c3638bb6893b013c1ae4497892e0e8424e4729806630d232fc65f0e51021659780849733013c1ad470788ca2e62365c6cb090d1a0e341870698e72c441f8450f86da1c8a286c5110449067e025835a833b00b419884650dc61b8437286c70d56198432883450a1a143c046806500ce103c2068589033a067c14581ff0c7531c658a8344954f00cc03f45cd850a17322a2c59b0b7114f629e83a30a89173610d8aa70641044607981c10221172e2e585cd077131be0ea8093036931b6180860c98d70db41f64c69866e0f0c1dc4c678b8a0a82632c5a30902179a631c5c10c1931862d18287057a2bca323c59d0c8e043262fc2f506392c6e1718b1a98bb033c0864b6182722d8262dc2890b762b4c18e4c59896a115a62bc3d307de19a40474c558a2e1502629c3bf07f131460188080989f085c07a8c4a989b1b5437c4c29895230a2617c45f185d312e2b6872b0b0f1c4c37a84d90b0e10d25dcc04b17713126219849f08ad311e6068af888ef11dc1a24c458986310e26b82150a0131062368494987f16ec569831a987b01040c4808897cb00a45f24c3b882e108c5ed4c3982ea2be261bcc3716221c8a61bc027186b058c03f4c3398560fb2618c127023209ea617c5db093119fe33f864c8dd317f42578499076614ea20ec51b0a3210b420e85948cd319a43744c2d8176119436f472389420fb2347c68f0e4530ae32986e8817f02fc31d4bc38096009c5e14c298bfa124a36ac6d50dc9309e5888080984b11943554c2384e609bc0da40958752025457c4c218b6a0972557caaf068d307e2e782a897e301041c38bf0955f2abc0fc424185f209025e8c3d517a1088e34b82228ccf01041e38666983b1ab43a14c1b807213241a44c19809e0f5c0464c17887a0d8a5a6c02d068a2d340324bb988c61184016836f06b6019407a8bb8969b102c5a64bb9868a0d1c1ad835d081e12dc3794a8587162ee2333c3870ccd10be1c3842e8dff2a1437f4c158a22088a5f4c14117d204f2600c0571801304e14185ba982308ec55146958d2a0d1a607c37f0e8930361878140955b2ab45bf4bb7806e2eda605c6d70bc930263348706980f2dfc54f8aa2980b10841ba834c9807010c1e38421070e0d3225fc023041b083425f81f298030e0c3a24b71843a2dc25ffc129023609ea5fec34110912fee219835897f3030c0a04bf7869a0d3c266842697eb08542834bf38952124a5e1c15b17862f925bac515044506ae0d58b7497e30f14333c4290699048e23281990cce04d208bc123022e09ea552c511044a2a940414091953e02425c3c339170d2afe01e8abe97df017c13d4aa1809e0f5c0cc8149011a2a8403f4bed89ae140a5f5c49b02822fa61878b4a97cf01240324bdd97ba01fa5f2c10900c91d161f0874497c7134434e4b878a2e2e1a5f0caf516592ee61e28bb880ab01545514bdf81c616dc0724bdd95ea0d1a02ac0550cc52f6e28d85190b292f6607180e517af16dc12e4bd586ba08cc26b856096ff14545bf4bd3969e165428d83b897a314543554a798a2e0f842b98a78979f165427084fe81db0d743328aa281cf03b400780e6979b2d045b28b3e9797069404b4bc988de16525c0c1a517012f1e21f84568be70f2426784cb169e126424a85f315c92f161868b4a97872d9403f4bc182d2104457b4bbf8bee16525dec3c9177717f429d4bb989a22e2a5dbc41106892ec631c8bb0976b13445d9c3870d392c2e2ed8b0a976319540424baf8c6e18d42e48618975b0c442ea861895db133c5764ba9808a13445d44bab954a088a5d4c42906a51916198804b06de19143678344974f145c2b9853e974b146c28c84278832109c2ca4ba38d9e197c03f4b93807e10a45c94ba18da219325cfc6450d9d2e7608e8b9b896a11725ccc0bb02a604d233fc6610119199e33f866701192e5e2d984d486c3138c1b04b958d8a11943354b9387120d3236fc5110c8a1b7a5c8c5110d552e265c48346971f16d414a825c971b12d422d4b8182de2be25bfc23b044500be0b4802f01092cb620883488cf3135c27f46098cf2119409b80070cd5154e304855295f3030c09e4ae7804e01fa542c5110cd529e6271856094df0124047474d87c6016c04b474b8baa0c441534747800a02323a2c4e306c91cf602d86b48e6b0f0c5c5463f806618fa387c02f15f11bf61e78b808df30f3c5bf46578662195a122c3e504891bb62588ae6823f00f408f44dd829e13721a2c33106890d261988348868f0cc41a3435f86660d7a1acc33306b10d76199835c86b70ccc1ad46dd85e22a12361ca79079e29ba35ac3e1165919de361867684db1cf413646458d6a1912347c6b50d1d1a0e35a86828cd31ad433446ab8e8e)) (q (ReplayFast.packedGroup 6 0x1a6c264804b0d8a326c36881050212067c4e98433084a12a422b4b2b96560f2c0c4849a97f305d45fc4d319a3e0fba63ac46518e934be18482d9065d2e0e2648b829a5b15a45284d2b879e28ea694c4a11491045614982df04b5030601e811501820392693c43308b12fee22c84d717f534961198c149a470e4455f4d2182ee050268fc6e30d8e1a6a58cc39116312e0e2858b82861b0c341244d1d9a361d3418483170c65346e18a83070c6534661b78a6699b7119468c468f8a2207e4347852c91171a1c0ba83cb08da30f466d888a9a3305342414cd38796334a68bc70d094534565ff845c9a2708742728504818f031c0a149ed93da290a358c2a10d6218ea647c0c302ea03924f6c9c106e625424e3c411191d270604c898c89bb13744e0815b02d227b24e0c4dd1382271a2a1c3a107661502297c3c90a7a14bc2a14d11984e0fba5e9c3c917a5343e1e4853b0766124a686c3d5033d000608282150001342e242848907260d041f64d0986da31fa682c4b107f133de2388bc899df31cc03f4ce985ce04e41764aaf80722aba304c1590c112ec60188bb097ef0e1c5fb4645805a1912091c14d024510e62cf8438875b16ac1d6409184760242287c3cf0a1d326e1b98c9a8dd30f24374413788ca04da66ec59b0b7531be1898c6e97830cc45e04b2d806e2cb21abc20306ad336617b8cec893b0f5c24e4c6785fa319a5c1cb83068d30f61e58c3c99a30b5466c4cbd85ae33da65bc043196d0d4e1e3835299230a546484b1b8b622c6a650c515044931061f78b15962a0d1a61cc3910a0d2fae5f58b7e98270f6c3924c05860e093a0d3c16f034e1a9418281ee95c32b842ae44bf807a0ce403d80c3097d2f860198be1005d2bde1988af69643010c5904b8b86f22e2a5f5c6431a092f160258c9896d70f3c1b88cb896332ffc03a4b1199a22c4466a4b0186da1a6a44cc0d70045225602d8c0e91230cec5a4488b87960624061846d17d630e243ec175108f030c5a64833997a1be2404c3d10ad20fba3f7c4d119450dd61e283750faf13441a547b7878630123ccc3cb18811dce5db810c8de3010c2108cb68acb0f4c391455f80820222167c2cf178910e607a8c130de210e21d5c5650756157a3abc3cd01111a96061813a87f7170c2f343b78b52095a1d6c0d108fa0fea06fc5b701be2c6218ec28d0b750b261478ca085570a342de41b3901206ca114c6bb0e7616f20d9c2290366211c352883305560c72114c2290fdd0aae35d873b11220a242de41b38366225430f8899055620cc17e862b0c520edc3ab86b118ce0eb40ed81e319de1eda155c07b05920aaa18ec2f1160221f43b9888b06391dce0d9889503921e6417287ee8d4b06cc44a8ce90fdd0ede0d988950c3e2264117c2fd19b906ce448859903661a945b5874e83670edc2ed83a50fae06cc42386230a7601dc157822f0fdd1a963eb81b3108e22442cc83b70bb60e94311853b0c4a21f435288330b8601dc2f3847f0f321fbc16c822e83671f5c3528833056a0bc4580887d03661dcc0e58c5b112106ce580887d0fae1a9441982f1056a01ec03c889118b606e40e181b30f6d2c363aa8cec960312d42588b008faf01dc03c87d7096212d4058488b85122242404c8090fdd1f5e3eb85db0c65202615782288faf1f5c44588088faf22642e08079161a1f5c448824b0b320a342a385bb0e6e1d54305488b9132176c1db83a500ee222c29d822d0fdd222e18085c11122166444587d7051a16ec683cce70e6d222e448888b16da31b2445c55109ea222a682c65d0101340e07a810c9a03270c0ab897099ff0a1461fc59f187d33f6031821a99f716642dd4cf98b4a095a67bc29119eb16c412e47318d821cc2679c0d9031933c607c81ac99df04bc3cc4ced8b82183a675c30d055933a603d82cf055530b601a8c2c99cf1d543074ce58b76179c671c6d70e7102461ec809116fd2bd6019808115ea306a62dc59918b53386300849899bf0a4c5624cdd8b8a183a3a2c37d0e892f561eb8bd499b70b8424d422980ee08a266cc5b701c22b3266bc42508b933560b1808299a705ec0444cd189420fc2667c29b04410e5602583710729333613c8220872b0e5437c4ccb852a096a304c29f0a2a1822664c00f01110136026819b011919fe33f80648d03015c1b2439787a601241f783959856019a003c395000e0e5c09b829f0d02190c1124137853e056409b41a3818e068c09e4cc798e600ba662c03f06a102162f0850b0109330e10084b689b70c0c30844b7896e136a660c3d10ad20fc25eac04f0cc21b445ea808e997f190c2864ab580722ad43668643164613242888ab10a1a14b4129829d0bb60baa09ac465029a04d265ec0690a5132ee01683730689328e1c3842119451c961de87248a5f0f241d9852f093532e6025835c98bb12c422e4c29879230a2120c2410449099e1408c5c822703dc54c410b8226099c0854bef8b82182a02ec05d17dd32de1e3834c988305ec6204cb580de0a6c0954c558ace3152659c37300920f4c32a86590cc21944047808d00ce326407982ff03fe0a2c337435380860d4a619cc3300c932c61c7812108b932be5448454995b012c1b7806487f70fec20a4cab80b60f8c1b1436187c20d82654c3f70a0d329e1b983ec994b0f0c1a94c1d85e230725ccc3d71731) (ReplayFast.packedGroup 6 0xdac6c04c3387be1bb233bc3c10dd910361e7802d06de012c6358c330dc61b8437286c70da219441a2819f00ce103407a828b0cee10d2076c04f07ae03b2102c20500450ede06583b68c2316ec3a98610987315f461c4b6789922d9a629c411157115de2bb8c529bcf15f45ed4ab380f20f945594de58bfa125a6f1ca9d010537865b880749abb167c6448c0b98161ce25edcd5d17b617dc267853c9abb14fc2a084cf099635726efc4bd03e514b601c852c9bbb162c2c884d48adf15bc2dd4ddb83e6083425e84fe9bb31714306455f830e157a6ebc27504de08826eac3d3026a15920cec04907a60fbc0ce8c569ba730643348c6a982715ec609488b884a222a6e8c0691981373e0258c329b2b13246ca4c2d809e30b228fc3a30a3d321e238846f1709157e1e682270abd04de01a81368adf321c2b74c858b86179464282a09b9b0a4c67a45e98bd216042f5431f8646099418f4dcb83da0cba6e4c59f15972b2c6444b0f87922c3a6cdc2b71b3536ce1438db2967b109459e4d2f83a234ba5e8c33317a1311e04e84be96fb030c6234575879a15d20c0c18116f933ee1468cfa98df03e46374dc789622bea6e2c6130ab9370e0cf8da79b4e01926e0c6610da21c5a076c5630aba08cc26b80ec8aab15a42aa43d586660f526cbc03306da270209ac6e3026a1b82615c4cb1b2d2f9e1f78c2b17cd36fe1c385048a3f147c5fb4dbd86e60f4c69844798dc611e46604c33879e0dc46194dbb95c2091a6c6cd8d0cc536e61b78bd4870b0f743764045808a0e126dbc37d15f5348621f845a8ccb19945cc4ba389922f82189c313049d2d9e0198ba306910e161c2842916cd327e2388d20961f17f45874c69897e02ba33dc227193d04d633d86610269107620e8c689b6300cc19884650cd619546d84575844e17fc2ba4db5833230626d9c1bf18bd146628c84c0955f0dcc5574db182ae01fa6d7c371079e30da670c4a919c131366268b6a9b5b016c1f183649b57060408e8daa826f02ec31e867d026d2a7e54f8b7494df0f4c5374dab884a039a58acb15194d34fe1bf8d3e97770f242618bba9b5310fc5c64da7886604145c64b438c3218ba549cb43152531160168c449b4b0f14268853a965f0f3c5974da38a6e13526d0ca9f182936161b88d849ad700d46b54d71836a04ea59fc35d1ae22cfa6cfc7590dea10da6cec27d05621a9c36e4d9b8b4a0fea0c7c5a50b861aec35b86a10d5e095c15080c9025a063a3abc2270ead3666072829501d5365e2678bd29b2b314454eca9d1a89364e2618d449a43030c1518d209adf05946b74d918b6a165263acc750dc1363e40486e31b1b2d8c62844678d5a119a639cc3b18e6324e2678c929b1700c468848338a2a15a44194d89808a10a41c38350829305245014ba9878a2ea25d9c4c31765361e1b68b829b0b012c37c8c2b17c9360e1b689589b03102c65b4d35852a34d2687c5db09113116025836d0dc61b8437286c70da219441a38b6b188a019a61dc4a90bfa0f246878c3b0a7535fe64080811626102c32c849f0d9217f41a384c31a1d35f639d85449af717ec31b4d798cba2c8c6a28d778986328a3ebc3c5070e1f5a5e1c3711785310e6218cb89aeb030c6904d73853e32826b8c4d7042a14126b7c5e1091135b63f081f50fe1034e01a815d01a535ae12a81fa80d301a46a24b8380722e0a6b4c3910a091a5601c869516e92616250898498e710946144a5b81f206c220fcc730101031620f80c501c908961cc8224940328040aa816d14192806500815714b51d1e16f80e8826b06643a381348a5f0d1c1a284c3081614ba635c3cf18d5359e231866a9acb0f6c3764c5d871a31726b1c3b3093535861e889be9a8714546a14d5f87060d8a6aec5ed0b291c5e24e8b9918322a8c379c20315061bcc38b4d5b8616158a6acc0571a452be60bb8af89a8700cc6a14d579546152c24e4c1386fa304a6aac38d1a711c961c687249aa71b4432a4d5188be050a6a7c37b06c914b6264852c9a9b09d4275436780ae0d9a5cacb95176d19fe024867e9a3f04740c084251a3e2df26a5c3d31a2135262618be09a8f142c2b4852a9a8b142c2b485289a8708ec5d5808098e331c41f7408582da02126a0cd3d0b5a141a69fc4e30a0934f6283850509761352572c42315c934ee1de84ad15f534e62bf8506897f12fc5214d37896a18d20b9c32b02e607ba5bec4ab084a125a59ec11d0956060424b81ef197a039a593c36f16f906ae0d5874c8ee710fc22c472188da050a25fcb3d06e6254404f8773167a34e469b8a4f07c60dac0288a1714a215a4285872106ca00cc593807f13a6052425f89f69a73225469bcb3d06da28ea66bc5ad09a931fe3a9860c8aab0f442aa4c278242335a000c45d0002141a59ecb3d0ee52fb6148827a967b195c52749c1984e31fa383c40b1835156e25a8b3c8ab315642ad85008d07120c34187068aab142c2aa47739382026c4c646fb842a2fb2241c4650822054c24146778df619dc3b94d3581be097c2d884969a57164c30c4d1f99ea039a4e0c9c1148514b61a3871f0a590f5628583d50cd527b628583d50d551bce36d8112881f103c20686f2938327044f68d2b1a3e34ce1e88a509a3f293c6958d1e970715a45c14d1f9a3e34b41f74d2b92a2293c44a8a171a56347c3918a3b1492))) (q (q (ReplayFast.packedGroup 6 0xb541698053052a22cc3a98325116d014e0a4812100a5035e05084be80a70d44029864b094a035c623898a81af079c1d280150292035c029864b05a60b5416181d70d4a16344c1896b12fa0664487458d83ce00540a480dd05a60b5404483c101650d46459814901ba0d443258a2e874b22cc0a480dd06a20054029864b094a0b4c16a82c3074a02241d08d7514be02241e081e7020a311c2648a2714ea28344dd80390332163409089648b1b0f4c1b9867e874b266c264899486a70d4c4bb896e86a7057c0a6896c84c3054c4bc4149852a079c3908cb51166192c00a85070c5a141c31182d305aa0b0c16b82af0ea609842cb8149119a230c0f588d0829305241a9891b125e24c42e181e105fa16321a9c59b0b721ce436b859b06a6249c0f0891686a71cdc357859b06a6248448e89330682319c4ed814714350d4e39c86d703c231942e0891e829324b44928919125624442d184810b860a3467240539166192c252801505a60b5416b829503ce014c65a812b0e4201842818507163e052446688c9116a23042cd8ad6829301f40a4875302c605a41fb88bd1391052650a807d02b60d4c4ed405383ce01f445984a5052a037406b83510292014c03e850714c20d4e2bf88bc8293079c03783a5044202d41ef83530dd9014e45980dd06a2005406b81e70c96129416982d505860b5c14a88b9117634e412c807d05aa0b0c05a80b1117a01e40a486a50eb20c2402948bb8ea6055c0b181e700fa22ec65488bd897e02c245dc9eb116e0c2435248b9919a232446788c3116a166c29385c3051a232c2dd86230e6e23443aa82fd0c1d22de316870a9167005416b845306d6192c25282d305aa1d4c5258387156a28ba458c4bf072202ca3c8c3c101111e3e1e98be68eb712fc5194753918e1d6c3a989288eb7120423f89228eb335d464f8bc88ea711f4493470b8e16141a029c33d17da014c0f880228c9712a4325470b952e13fa325c01505aa0b5c64884968b1b323430741498292286a252c01505ae0b4c2c643a583ce2c121a9c3a5073e081200ac295002a09d4197811d199508c617d8b0883e70c0c67641e185720fea0d9c5b90e1612920aec78b0f261e8c3cf859d03d503663cd81b3004501b63c787910045005614a8cf51ae203640f080150c5e15f41184015852a308403680d902ba00545f6830905de37dc6b88ded01be18b41a981f311a6237446c88d70b4e1d643a988b683e70a5406f82ef18420d4c325890111da23ec47e8b1d03e62db2325c29505de30841a985a10c96240c48387530eb222ea3a9c31d161a1cda325c29505de30841a985a105de1d4c48588b30eb222fc0ff828d063a1cdc32580f7089223ca3acc06f1bad1d4e293854d163a1d6c2efc72d0ad90d4e471890d11b623fc48289090b8a15342ef860c83c30d4c06f801500da03640ae8d71118a169c5f682ef03c1177e6be87588b1b15f429e435380da03640ae8015171e23220f9c59d0b4624220f0c8cf11a223345b68cec82bb078467940d99ac6036406f815d0c5223a20aec0d91bee00540f980df17da0bbc6b88ded0952125c47088f91b9a17140ae41f381b2037c14a849f19ea125a06cc29519ea03620aec8f911aa23ac47b88f5117216742a68c7f063903666658121052a08845f68b3100da00541848d711bda2e3c2c6829501be03641a98a250c5e15e46aa8567145607cc3a985df1212238c48688ff02ba15123a9cdff14bd177e47285e112ce29841b98a7683e704141b5844b06fe1b0c3a988b10bc2177c53b8a29094207ca458c96314be29cc01684bf17ce26e23a9c909116222f44788adf11dd16363168dee81b303640c8406d9ac601b20f9c8f711c223e40f5c5b902bb1d4c117406d9bda2fb418486a5199500565f683091bee35c46f68295028a0574316806d0d4a04ec09f825f089200541d483b30b1a16d4229856306c6052e27584fe80db05740f581f307620a540a5807717da30846fa862d08a601b46eb850683e70a540ae81eb0c5a18ac0a581f31842260425489f093030f3429d41f382ba07ac0a5852102c212a414a80df028a0d4c50c8077052a332c12e80dd0b1a02240f9839f0782311c104806d01650586290822a82bb05145f683091bda37e40ae86a51bf6052e515814b12f205844f4414b829605544c049f19bfa28ac0b2815913e137f65158a27029628321a9cc2106a537ee0ae81211bf6051406f8d351bda2fb4184815d0d4a37e46b882951bf937fe25f80b29bfb051424b80b318420d4c50c84bf144b15f43174a199432289450d814b1405286652a89fd029a28626fdcd351ae215fc3174d35852a33d2512c16502b227aa0aecdf9028a34d4512815d14552896515816b02ca27320aeca2502ba278a6fcc32717d931e663c8a0882cf059c4e8497f92fe28aa6fbc30717d937d614a8ccb04ba08246f9c58d03e5075e0eb8df29ac703646654495873e0ebc24a49a3829a268a474c62d092d239e1d18d6291cb2394474847b11cd37ce18481ac9ae30c2c5f64b1f860e08445f641ad9ae206b2390cb1f025506360ca8721031937b614a83051bda09726f8c48108fe21926f7c4530a0d37b62c582a695bf03dc1468ade918f231c467847b118922662258365087d082606e8898840b08241024deb840e024c1894de9853632d40378ccc9b03) (ReplayFast.packedGroup 6 0x148429d84cf12c617a252dc5211ab927f62b8856f0a42151c4fe4a4586da253236dc7770db5272644b881f057a212206cc0210026006400f80d90a4e1e7248ec33d066e247247fc33d0676364247dc74b0eef272447d456b87d615aa0e8c33d067223fa0a1c3af003e050c0e8814086271ddc3bf83130ef528b614785ba850f0a3c143884e8c1716942cc8822862716645b685c103e61d8451287650626151c3054a258aa231b250dc20718090c4e1038312943328b42648a44942b0a2419086bb0e7616ec2cc859b112d283619d83390dd1245e3fc89170fe9282e0308ad893fb377430c49f1867a0cdc2cb85a10b32135444949ed90be20ac40c82b7117d160e07c85829147152c45149eb8b3227a618e85c10606341a4edc7430d8226ea4e4c2bd056a20524e2c8391b3a208a4ddc28513730bc415a831a8b1b0c2c2c648c7805a32b228dc51b118d230614d88c0918b16ac462469b839e1a6a4cdc28115e50eb606883ac932b0a3c681498380660d1a1edc3db1a9d08c615c82308aef0f742bb497d8082323a4bbc3931771063e15b818e92e700b4659496f8afa31ca4b6c33313d925ae6b687c4925724ac432480d83fe08044064925866e0cec070848d12491e163c282b90fc525960f681e30f2d258e23a84308b1b0ec41d783050b1924ce4378341112d21c6431889b068221c2405c80b06822012498c7b906821eca497c85b09ea1f3a0ecc31703b2296a496c9270882208c22788790ef6071407a88e092570d0443f4929911e0d044354927866e0cec492c5b70861248e40e80d110c906f60de881b01961dba490c86b01a220820a6c01f028a0ebc0a0883b110e05343e0490f921e10c248fc7ab01a21eca48ec5b509a9246e3a588f292330ec41d383071ab5245e29387f09223004c00c81e700e9242e1cf80131215243e009801f01c6113c075490d87620ebc19d830b060a1764576490b83c602222abc33d0672155c54549098e9620e2448c5c91121241e23d8796920b055c4fe490380720d1a2f1c3af0bc5240633086d11aad23fe10584ea91fb0e4405a48fb902e0adc41448f997fa210247bc7e5056a1fe247ac7e505621f82479c7e3056e1fe236dc851104a0ac441d46cb8f1a20a415c88508bd7015c6af45e3803e04f416681428b03184c2ec44098d962cb21b1c00b001e10ec20483a906c509862c0860e84b71ce436b86eb0ace149c31b85eb0bc60a4415786db0192096a0a7c14f04c2262a06ec5990b820372127c26f04e2024c12788f18a8e2fba0e8c30903a20cba477c0cf0ce123b62e08c6491d72b4c46a48e9860e2392465c28f119523960f38b468c0f173c303426b8b32316c2dd826b15a11a9e353831e91c70a2c66e48e18502032c2d282c1158d237609c82ac8ddf120437748db8a6e2de2116c0870459236609c830f05a1235e1708dcc91ab0bcc18d48d385220b4c19748d18402086a36fc5c30dbd1e0614788ce80d704bc0354671850233e2133c75f0f021e243d087930502099c067867119f106f606880cd0ecd053609781bd13dd05260a68227188e05244ed8a1b028e280a36fc47f0dbd233e56885ba919b00e463848cb8b3e032c56548c98a2e15cc2ae48c78afa17b429d4295823a10a414a441f87a6107a234cb0f0afa11a2374c0ff087d11a664986e886a3102c1a8442d865617fc58b414f829e05a4505434b878611a42358b85069610b41d483b3169e1384260801706c923160688256918711ec6cd48c181f20c5c54b41d384de09cc0e9813903611d1e3a380e4876b11a41da83a9185517d61d8839f044e17d42a048bf85063722301c5ed0bee22422fac5f50c062242391c3cf06e21c8a44cc2030aa22a0a359c0f5051e07fc356874319110bee07d889880d70bec15081a100d61aca2c1c309036910de21b87370b7616042c18d9f0c1910de3aa8abd0c1a161421b456585e6316a098c3d3011a19a42b24035806a04c245dc23b180d22e602b838300e922de11d8a9f192911ce20284728463170c11848b5852e081c110479180661e42459c02d171231f23c8cbd518ed1d761dd83848eb314445ad47539af231423a8c0cb021a2b3c64446ef8582034432546df851e16646724649851206ee0dd8c5e875b09f42d583ad05761bbc32482568db716042c284148db307940cac08703291a8e181811319da1b6c3ae469b8272040604981ae81fb040407e426781e6070413342d185a2307a325c5a304ae1a8c32486d90ea210542c285e6897b17846a3435189860d2216bc4c90a221a6c2968ab10d9a0adc65f4295870e2e6a104c44d0c6d075e3db800b181d04c605d80538dbe014c31e86630d320234098850c82670efc6e3412b804e02045b28b2681bb11fc2f3405986660f5c61640538d2e2e4400481330a1901161b9878e802b0a5400a82d705aa0b4c02985b50c96079c09580dd03ae01e4192869317da016410484bd06a202d402283df09aa0efc3764721929e24d40b4893e8d270cdc19e83b109aa15f426e434980662bfc1a4467f86760cdc1cf84990861192e029829502422b122c6c5d91121137619b839f0a821352252cce303c10e9667d828d0d250d4e2ce85b886a3157c59084d483af02cc3c880ac829b13741a9897d12e6051c4c140539922014a0a4c14915ba27220a4c14d02be2712029c01505ae)) (q (ReplayFast.packedGroup 6 0xcf419b83390362227c27a8a8d0fb615f42bf88110b9a0dcc50c41b184520dbc66181b0845323440d8c7db066e15f42bf84bf04a2204410184b706da2862065c61b0d761cec2de88ab0d7e1c34348833909da227c06580fb11a213e43ed40fb86e60dbc2bf8a1e819713e43ed820119fa086c3bd837303be129c23f879e80db032c42b80fb107e06c442f828904c2186c430826f045200840098019003e26e418f8a8f10560abc15f87b10baa2d84036426f90c220fc42f82890042004c00c801f0392070c03687b1062e16f43a186c1137220ac2ea88dc84c320fc42b885f051200840098019003e18cc13081c90386072c03687b10eda2c6c46c8819107a20ac56986dc84c3218c17b885f05120c8435b87550d761cec42f82610b7506c607d80cb0c6a06c407d80cb0c6d06c607d883f067a0cec44885fb0b622064451826e81f703ec30f80fb0c5206c2127c39f00260b7416d85ff065606ee04488bc836303ec43180cb10ba0e9c1cf83f9067a004c19d801903620a6c12786030bf612fc47481bb00ea0cb4059429b867a0ce42a385491516216a127c297067a0cec2fd81bb860e217c474832f0eda076c14785bd0f621cdc3aa84da836303ec1d383b1067a0cdc2b186030362074466b84fe83630cdc6a040fb837606c40658623067a0cec19c80fb10062a341278613151216542d984fe849f06c431180fb10060ce419e8a8d06160924103850481f706ec43081b110be166418580fb11ca1db451687370d5e093c0ff832e849f0ebc01080130032007c0ed81e30f6201b409e8231152a20aa0ffc33b067209cc21f40fb8362217c185832b01f61db412787e681f706ec43081b110be188c1d380cb073e0fe41858857075e0ce4082844501f6074c4298493002a1f3c23d881903fe28e452081f5074a012c64d41bb90c206c442f8623074e032c1cf83f906160cf419c81bb10b62a34401845b03ce074c3e781ff074a018405a80b3168e17d425f426f8e9620aa0ddc1b10196188c1d3839f07f20c2c0dd81d308b5093e15780210026006400f88d305b22064465806c83a70ec41cf806f03ce2d1c05980b5097e089c2a041bb89ae06c431185048363032c0d887cf10c2218c2e081bb10b6217c317828d0aae16f440187370602339a0ddc86110c6170442b80210026006400f885f0b3216e439b87390eaa1b5c51281f310061ec468d81db049e0cbc157822f01ba20ac163806c83632184431821503622174497885f0b322db42e08a2503e62fbc40187b10a8e37aa0d8c0cb0ace18ba065cac5158e217c065886303620a241478283107e1db440c862b089e0054430885301f603e442a86a30f6106c642f885d10c600840098019003e06c441f81ed0c560a5c43085990b8216ec39b87390d5e1d5436b8b1d10060c1c19782af0bce1f9c46982c505b220ac4f6806d05fa054c15041b190be218c19e833b063218c42de87370e861c4436081b1037620ac2e781d3156220620e9c1bb1056173c1578863076200840098019074e007c15d806d0fce123c16788db0ac6200c42c81d11132216a0ddc2b11032235c3f341b185ee0c6a065cac710be00840098019003e18743128861107e166414485bb0e6e1ce43a186af0d3e1b040dd82c904e609bc149829b10321db415e86711b66032c3d8806d03a606c4415812d0b860bc415041bb8042004c00c801f03ca077403687b1057e06ea164cac70592217c5628625107e0a2430e88610b320cf419d85bb0e861b043498747099e2b044dc882a8e8f2b14563885f0c3a2184312883f0b320a242dd87390d3e1a4c48e8de91032032415e82568d27217c2cc82890b761cfc396874710b90b2642f8ac510ba2b1c312883f0512187443085990eda0b2442985bb0e7e1cb43a3885f0c3a21842cc8625107e0a242dd87430d821ce436b87370d5e127c19e833b0b662b0441585c3056a0fec17882a10bca36cc3418521123a27b2164c76d107e218442f885d08160b2439f87390e5a1a7c63088190d261d1e42c852710ba13fc0e885470ad91a4e009801f0b6a337c61087470d252b1e42f8ac50a0e2b1442e87cf158e20fc315862510c2218c2cc8cfb0b821cdc39c87550dae2c7440184b1060e21845628acb0bca148425f8505048e13941254acb90c207b456283b1073e00840098019003e0abc4728dcb00ea0a4405980b5103212fc1608541010e01b2563c7cf051a2b1419e833b158e21842d6861d10c60bdc2de87430d820c6c30185950bde2b2c48e881895970abc2d682b110561f9c29b8606958f0c64146833d0042004c19d8019003e176c67d86310e721d0c34f86c1137620ac2ea8ac111fe16cc40c8853057a33fc46282f50fce01b43d882cd16c12b1642f862d0c4e188441f886110c62a5e1448599152d14d629a891c928f2b144364945928a0db44a34ac590be0d044494ab58eda0d043ba4ab18b62165254fc89b1bb220d2451c2b1145520f64518c890b76167440d47eb85ee0bc441e47a78fee1fa43d387eb05122bba299c33d066e14cc26a49238026007c5bb48a381b612462d78490913b16bc4484491866e0cec24884308aa3248c3cb454d8a9a228c454454d8a9a154444e41ad861203e40d6472f851a08043974a978b761cdc3aa8cd8948b0dbc5224a758a4e036415c883492c70ec41cf83370676) (q (ReplayFast.packedGroup 6 0x246c1298013003e23940b081bb81c6070c22e416191ca004c00c822c828f018c31b830b074e0e7c1fc812f00da004c00c8147110a0a0c64487390d3e06ec3f688e50ee20584160879712ca08a20b0c5a504a6130c19c8a5904ae23bc1b681610692021c4c941bb99121ce434f82830b4a094c157825702c20b643f641618192070c2a84147825e16940318637074e0e7c1fc8253028e229414185bd0e721a7c36b8161055e0cac12b80c903760b643ce81c3124106ee1d8839f067a004c2a084dd117a16cc044886b058e230c41b416180c6051c452812f050616f43a08ac30c6e0584036837300c60c2c472877902221ef40ed832f03fe116a0a3c063074e0e7c1fc812f00da0fac0dd814714b20adc484414787d618dc1d7839f003e0ce419587f705b20b1424c81410f3e11fc5328a2314120dbc0e3814712be1dec09089e0837701b41f580630c6e0e9c1cf83f90762004c0b0832b039e0b1416381ba839f04bc2d2806300da322439c869f05060fac0b082af04ae032436b8637039e0b640e1828d105a1e4c23f8d9a851b0a0c46288c30f15073e1d8833d09ba16cc3f488c30fc507260648253038606f43c9899b0ebd070e1d781c282c3018c31b830b074e0e7c1fc812f0026006452c82c1056e246c4728161045a1e2a0b0c33d06762b042d9845c825f018c036839f074e073c097830b0c4a0fe40b088210c16207441183eb0b721ce43a086d70e1a07243f08013003223943b3821b0f1208b60f18229810e2dbc03a80b4843711fc0e384a683931f8416c82c50f12205423f81e082c30e9c031839f025e18941fc83b1002607241488c20825f018c09781610452205a0b0c12f0436208c09781610437018c1144161839e04bc3f088fb0e9620542e18161050d04be03181cf0c6e04bc40b80631046182c14485bb0e721b5c37582af067a0cec10d822d0b86205456085b310360a342f484810f120b343f0428d9036170c40a85850bba1f8420a82cd01921e240de81e983d237a2116c2af067a0cdc14385210fc213542d9881b18ca08b43c4421b90460cf419c8505151a09bc3fe412f855e130c031806d002623fc2df85d50c2a184c10d826105be24743ab85210a0a08545ac812f10020a1c408412f851a213c426882910961e342cc82f90bca32143a7812f0e261ebc1ab8a0d10850a3614388a5113e152c3458990850f16641448c0b0b75086e19e8339151a086c42688a504de203a10dc8ff0c26074419c833d151a175410d880110221ffc3e389db19f5086e19c833d11fe184c27581fd03a218542ea83370436213c3e6859919f60a341d2873f06e61cb44fe421b84de20e43ed828513761aec35e86910e5a247410d852106e615c2137c599051223ac2dd41cf80c60cf419c88ab104a23fc0e788510c2a184c1448229055e09bc54681d110261f7446a8ad3055509be15788ab0512229c450891d0a4214145ac88130a962354398856c845308a461082930a0909862da824d87620cf426e422991fe184c19e833909d609c461041cf8b6a0a440e782af04b9073e03188a700da0ec41cf8013074e189444383f907d629640e4c32b05a60b540ddc5410375018e311862100c5070e2d9867e822b306c38f8b5081c315f46ee40df905a0d0441a40cb8f260d043cd406380da0ebc1cf833d06760ce40658845109e018c276884b04a221442cc85b90e721b5c06f8ac10b662104249847b09f21f3451c836f0e5d037e42885991052037c070853511ed03862e18a9b07f6210423a847f124e03843c640df9052170c40b877714b6205c414833d066e230c5cb884080c7032c422806d109e0cf419d88490682166c420889d10a215e42a287390e821b5c56181c30b6e072456088290fca08a415786cb01be073c07081150ed61ebc3e68063050e04420e1c341108222740e141c9913a2144427859b108a0cf419d85b7158220a43f281c904530fec515847f05be1e320e4c01f055e1b2c06f80e1010e0634506845a838721445d6881710521ddc2e184c91ab9032e036833d0676032c0dc861b0386221444382890b3207242bc887f0b760d043a188650d8226e44188ac10b6e207415e81f511aa1f54403820706190726442861b110e166414482290b76219439c87430d3e1b044dc88310baa0c4447f881d057a33e4630831b11aa15443b882f5100e1ed4049813919e1070e0e180cb03921e7c0dc857d0afe22f404387f68387032c0e581c303720a242de87430d8206c4126826f04c10a6e00980190afa15fc27c84bf016606d407c807484df0c5c2be857f097e06d407c845a84c30a2430d87c113721eb42bc8bac849b2834222876083630cec19c8cae819701b40658885051206c411488650b3a16ec3a186c1049909462d68890849b0c7c19082af05e21d2c4184229910a0a2419e833b113a16cc4438ac10b3220c42dd8ad3137106c6442828910fe0d042cd8865113a28542dd826905ea0bcc39b87b5100e1c44506855710e6093444040cb8c36032c144828704fa22ac3bd8823036220e42e182b5063e1ae436b8a9b192221b20d8c33d0676175456088ff0b6e251a065c61b01960c7c5478321055e0bcc17881b110261ea43ff82bf0baa2d843c341b18c36032c19082f1151e2ca45d687ad141a31bc22d40cb80da1aec389873b0d2216f4065806d1126) (ReplayFast.packedGroup 6 0x9e400f813d055e037405280cb12fe1e7a06ec32d067a0ce42bc84eb0442140a065c4b500c2027c48884f50b320ce419d806303ce116c21f80ef03721e041894097812e12d40d8409780da018c4388097022224cc4a380130032037c2bf857d097e22f40598a9711f218b449585450e6e1ce43aa86d703e624c418480cb055e2d1c56d832e81970d0406e87e9010e032a06fc94700da04444998599012e219c06f83e907ee24ac23d85b91a2e1d0206fc0970afa018c088894700da24cc2cc809710e2037c2dc84bf0e6e1d5409c85c109ea2234512824b101504e60318111128e01b449985990b721cdc3aa88710b82025c281855710160c043074111812e189c0d840df8272251c036811110ce16742a3809700c621c431480df11f104e64a3811110ce16745b6806300da21c447889328223151c04b806310e2251c0368341022224cc2e085450e6e1c443aa860d18da09a44028a830aae21a2088c06d012e018c4388947022218a447c41118b36151c06fc28905ee184204bc06310e2251c03683b1074e025c08888f905120bdc08085470ac604e41a08cdd0e6e1d5430685c501be0b3c3f4413985ee219c1a987370eaa2a7c16787f08223025c031862b074e0e7c1fc83b10202158c12788e908b9040628381d109fd025e27f894700da24cc2cc806310e21704494862f0c62141c14b81d10a8e24646e582af012e219c29385e50e9e1d2439d875519ba09946314097926616642e083530e6e1ce43aa86d718c617944768303122e032c697893080c704e40808111128e01b40318929028e0cf419d8019074e0ce428384ff151a07442a3814b012e24c4312861311f20a2417a8a150b2a06e40df8597038a15bc03783e90165071655a876e82972834080806309fe141c08888c108b104e60888063028e0e7c1d383f9029618dc18581d308b9044608083b100c60e7c0a3853b00da0cf419d83a7067204e41fc86370616052c14b81d309fe1c2c0e885470c2616542cb85b703b2071422d806101fe044444288830b72177c39f41118436229441187bf0ef615ac14081110ce61caa10dc5b90e7e1d043968ac30ad61de43de8207851e04420f4c8930eea21fc3dc828f0382233a0ecc139028e018c19e833b0296040427f81d10c2616542cb863706160e9c1cf83f903a601b448b81d90992223c449877510fe28b41f587410e1a086c3cd82d902c1076608081470992225a0a5c10100c6141a09cc06302020cf419c813904ea185c0a541c5838a0dbc1b68960838b25741b98a688273018c080814707620e7c29d81c5027107265b88506838b09cc00980190962113c25a84bf1bc202ca09cc62500c604040a383b1073e14ec19e80130676006419c8139096212a42278441096a12fc059806100ea07340ec81c909fe087454684eb0c2616542db842b038a213c496879e838b16842dc87430d8207143c687890f0e22bc15e88d4838b16842dc87390dae1a7c0e288170ed60a0c16083b6838b0afc45785e903d207140af88bf0ecd07a62b2826b0ec9076645588510f4221ec3be8545051203d40e28ad08393036429388a5109a07243bc41cd912e212444987750f36072614482bf038a09aa09cc44f124a079431280630202051c1d8839f0a76006400f84b1088212fc45e80870e16040c0d78ce9027228ac3bb88f31049063e19b833b0952243a0a3c61d028e0404031806d073e0cf419d83a707f2063c44e85fb125224ac1f58a5905621d2c06f418f8b920534080806d103e0d0444e881a829b0cf419d8ab0828f0404036889d0c3e23e2080c251020104be2ff84d482030ebc19e8337067604bc12981470c4a053415781c9039a213c455886d04fa16cc560883905ce0ba4178808703ca113c246877b031e10c46d988d51aea1efc0808810839b07240a682af025e051c19b833b117e0734064886f0b6612a421841cd80c604bc0a38625029a0abc0e481cd050632243a186c111aa32243a186c10e721b5c45f80c9067a0cdc19c81d909aa16cc4028a8d0a0a081c0f4876f1b661ecc0ffc09315e1076619e833b0a42133c4b182871582170c41641cd867a0cdc42888410b66322445f873901921b5c4b184d483930534157812f028e18942d581c9039a213c64488bf0e72104406886d707f61e3441482cd0fc90736031812f028e18940a681c90b560abc13e81cd114a322439c869f0dae095c46284110f3a0fec41b82cd0fe90736097827d028e18940a681c9055e127c0ec8c3f04de322445f82f50e721d0c20880cf01a21b5c36085e9064614940e682230d11076613e85ab055e07643bd81ff0d761ae435086d704ae2314208879f07f620e416687f683ff235418d881105ea31bc3df41d984fa16ac1298c61019e1a7c32586a7138a1ae424081bf11aa1e7c3df869b1021073e2d582af191222fc39c80c90822033c06886d707f6073c0f487630ebe0b343b441cf8f8a1e0c16687ca83930abc4558353117e1d0c06780d10d821df43d0828310a20abc1298c3f0dba0bd441d87c1059a33a40ec414d825e051c312814d10a228ac158874b10750536312825311f628aa0a3c12f00c601b41d7839f066e0e9c00f83f90c6e051c45388ab110e0fac2cf828319121ce434f81cf055e0cac12b80c90ff20b6416287a1093207240a0814d029206b20e7c30b14b2))))) (q (q (q (ReplayFast.packedGroup 6 0x35c065806d002a0cf419b802100320bac17384ed0af2135412581e30c5a0c942d982131a2a37fa06bc015123a15f403640cb80da13e400a406f80da00541d7801f053630340d7406d80c60ec41cf8013003201b406b806f0a0a0444318862f0a8207b4065807501b5044603783370c063502037c139043e01bc036801500c60cec19c812f022204542d982770ee504be00a833d066e04ba09cc01500da018c19e83371bae0454097c5ad0c06135208ac6310c5e0a5c6e541118c6218bc2c68dca81af005419e833701ae16b46d141018fa21f6c3e987a512262bba06bc06d002a018c318862f03da035c5b7890d0455035e03680630c6218bc06881ed002a0ec400983a7003e0ce428280cb16d2158c48c88d301ae03a4080811107620ebc19d82a50bb22bb41154111875e007c0ff813c8203058425686d881af03441d883af073e0cf419d83a7003e16cc2ca85d9054a091c049813d0dda0582068c27104ea372a065c3b1067a0e9c19c88e9168e158c6a6406d802a018c03680cb0c6218bc08080d705b207b419288d3021e133c0c780d0821f0b6419e83370222135206bc2150c6218bc15784c307620e7c1d38541049a165c2da85b309e215743fb80d7021e21ac45388a91042203c45f854d0602271a087c7f307620e9c2ae839f0a82045443788ad06861524347810e822b1fa40e787e081af286c06b88b4821f0e7c1d383390dda04e2068c0d1021e16642ce886e8203018c0658631064a18bc0f6801507620ebc19e833b02020b6446982c50bb21654088c5970b66043c068c013003e03ac1d7839f093622ac3cf882310da034424089d0821f0b1416c810f1036209440a878906a61204252410f85b2004c00f80eb075e0e7c24d82c502820abc19b88bf19120a0c39b87390d5e1a7c36b810b118a06f40a4882d10de06b4118891e82171e2c3c987a108220fea080c063019618c41948325002a0ec419e850509ba165c19d839f17b60ec419e83a70672040413c84eb0ac6091c37684be820318bc31881ed04f607f43fb87c501f7282c06dc4b11bfd032e00a833d066e16b40974097867a0cec2fd40558066015200ac0150afe0e9c00a839f1a0900560368339002a29144a58373146d005603080db012e00542d78063067a0cdc009833b0032007c2ca85bf0b9e040406586030bf617bc21880c9023e04845ec825d150e042c3f587f70a8a1cdc3a087551586183c44480fb0efd042e4278829102e23d445f40cb812e00542d7833d0676165419b80cb0bde10c2080c0150c4e006400a809709160cdc2d7833b08622afc10e811f089e0cf42ca85bf01b6018c1d88013074e007c08085470ac6180c2fd80d717b22a1c12382ef0fee151439b87550c1a1fea06dc015012e0cdc2d7833b01b610c42f78b4881b7018c00a83b1073e004c1d3801f01b6042c314850702020a5c2b18919049e0cbc47481e301c6235c301808918d1042e03680db0192018c04b80151126226c42482f7051216f43a0874315861b0408587750222189c220810110ea151c07a843706de043a088c89310920a2444d82f710fe072c190410b889e047406f863481b703240318097002a224c03080cb10920a2406d862710fe16f43a08ac301f604843ba40fb8396042a06dc89310920a2403085070c6a01bc3ba84410b7a21d43a080f51586043a065c019023e0054009801f0c52141c080806f123232f412780e303c60cba00ac0cb00c60cf419c80db0c5e18cc2be8579097e045406f80fb00de140c2c184eb04f20054088814b028e224c44b87d913d61ee20a5c82510461f243d589f113d1051e2d481f50fba1f6c3d28b6d03e5044644d882703ea1f7a07dc0630196036c319862f022a044403180db0c66032c08a80fb064a28aa08ac32b145503ee03180db0c6618bc2bc857d097e286c14b84f50196025c1d7839f0026007c06f88bd065e01840a3808911a6038c33f859708b62dc407f80ef03d2052c07d88ab0ef61e7c41188e1038e221207dc5b90e6e1d043888755158603ec08a414b90221d943fe88cb0f0d051e030862f09ea0cdc19d818b010e061c218859708b62dc407f80ef03d21fdc2dc87370e821c443aa8ac3022a03ec40981f30f510456444877f040e1f0a07dc899114207cc3dd40db80c60ec41cf83a701b618b429d8507020212fc575856281bb0b1c04440db80da018c04b86310afa052c31885670816144408a40cb80c6025c03680cb01b6037431880fb0afa037c03081470992052e53b833906da29b20a3c9c9124a073209cca7b06da29c2088c013003201d406f40fb81b6113c04b40dd81b6032c157809707620e7c316853b089e004c00c84bf016601d414b832f1232040206dc0cb055e018c04b80130676006419c862f0c66037c06e80fb0532239406d83050b1a050c211819081bb018c065862f0c66037c15780dd0222239418287850afa08aa088c63300260cec00c833901f701d414b832f04ee348206fc0b5016615f462340dd80c618bc31980cb055e01b40098019067222ac44b88ad110e1e842cd85b90e6e1d54117883b060a2d1c197877d052e071c03a80fb1289032e031806d075e0e7c19d8339037212d4317863303ce078c24c845b087e03bc065877d1156225c147859b119e0dcc68c40cb86720cec25a83af03b6079c0f1845b087e) (ReplayFast.packedGroup 6 0x226031807300e20ebc1cf849919a220946448071002a110c031887b0e821c3403883af00e60e7c24c8cd1104a11d4443801500ea11443be856706d6102c21c84a3079e233203ac01500e601c403183af073e0cf419d801f067218bc185844308a221ec3be828f01ea16f43a180750932109421181e319a22b04412883b01121f7406682d9010e0cbc0c68ae504e2184c27587331142024c100881305f21ab203ac06300e20054228877d088621ec03988870e7e1d045618075104a334449387a10192071c4ca40758e5a018c00a8071088621ec228877d01ea0a3c039862f0616229c1b5888708160cdc2cf80750f422bdc0f180890fba033404381f5112e262c4c289fc819b018c3fc408980c601cc4438071002a11443be844310f603d403a87a103c618bc18583b1073e0a5c19782d901d901d614781c70ea101ce038844d002901c604486250112018c03a8097019e01c4437886d0f2616642dc87390dae078441682c30e9501c604480d100c60ebc1cf849300e20c2c0398075012e033c4e8833d0676104c06687a10f3e1e741a9873904b61b5c3cd85b515822b34157810a819b03343bd877906a61df439c86d7067a0cec2d1825b0eea07842da8ac10ed1033e03a8089061601c403180ef055e033c197827306760ce45e340cf855e0c2c03983af073e124c00f81db027a2a5406e89d1037a1d7c067878881df01d4044830b00e201cc03183af073e124c18c80ef065627640de82670aa103be03a839f002a004c1d386ed0722035c05a8757145501d6044830b00e201cc03180d1075e0e7c24980150762078c07080ec80e7004c00f807300e903b62a080d680e300540388089061623940f380d1073e0cec1d386ed01ae02d41138bda81c30b640ca40df8ef2149c3ba40dd90de1e4c15c882c81af0e7c1d386ed116103463118088812f025c43787a108fa221a04bcdf1120e1e4a044c089002a0fcc0f68097116101d6009801f01d201d45aa4097802a0e4400f808900c600541f9845300260ec41cf862d0a8207b429d84cf0b1a234c07483a709de157427d849f067202d42548447010e089c068824901ae06f404b89e1128227746228c6a81af1e7c3c1875f0f461e243c3879506021aca04bc01f002603a40de89cd02ca28aa044c01500c6022404b807103ce037c317409781120dac03183af073e124c009801f0672035c0dc832b03c60cb40ed832701ca04f45ab86c3012e097c2cb858b0552038406e8df1107622ac0f588ac81bb03744f140e183c6057206ecc7900c618bc2b380ec812f0cec19c83af01ae076c031839f0926007c00981e301ca115c21f80ef027a0cac0dc80dd037a025a06ec79f0ebe1e4c323878881af018c044862f0722037a065c27316bd022603183f50c5d01d6009801f167501ce0f180e480c7018c1c6801480c7022403980cb0c6a01d400a84fd09ee018c17282e312d5018e00a84f709fa01d419d83390afa018c6348dff010e05f40ef849118b210fc139867512d5032e301807503c6032a03ac6030196180c00f801500ea0294070844b01ae026c044807306d60ebc52180fb027a07bc31480dc81f7283407040ed87de1b8c3638037191631042d380cd0ef606cc3b840e1948602240398339002a01d4052836b01c20754381856708ae102c2bc86c318e200b44a840e18c06290c1d780d7002a01d4052809b06d6007c09e80e10ace293c4fb8951149206744d640eb820a2f12070c073002a0dac06ec3b1074e0ce452789f712a228ec52489ad033a03b469640d78112035c24a40db8672254451d8c7b1359035e2f7833d15c901d630180748197018c6ff4097938628ac0ac89d08113180c03184b51bfd01d6065801480e7035c00980750b92053400a809700e6180c1cf84bf145631a40598dd7011205c448582d111ea1f8a06bc015012e01cc03a8603073e004c25f8c690166060c04440cb872231a204bc0750b920534301896b067a0cdc66b40758c06025c54380970c3e187430185c9029a005444885af0bf20e446ff8013003e03ac1d7806d0896075409e8a9500ea032c4118879110a213c1d6879e81970d4c39b8743157a1b0406580d70f12205c3d582b30c91035e1d7801f027a228c3d7884515aa1e32065c7ad022620ba03ac81b105a228c420406d86760ce422b86e903dd018e1c8801580da005403185ad0a65018e1cf83a70dda01b42be806280df05e43ab406380c6005406b810f01960e7c0098019097e22f46ff807501b601bc18288e5058a0372037c0cb0026006403a80630c66113c080808700de21444278841102e04443c6406f81960454142806f104621b445586ef0f3d01be0658115050a018c00a810f0b7a1ce436b806f104e209440d87890b820afc632406f80c618cc2cf806d002a0ebc19b801f01c213b4037813d19d603ea08ac7db0fba1f243e887830223244c37741018196004c00c807500c618cc224844f002a043c036839f067a0cdc04484d509da165c3f2811102020c3c14d41118fee03ec34d87a681b7018c00a80d7021e37fc0658013003201d40948abf117a12fc03683af073e0cf419b80db0456022426a84ed0af2165c2d9824b17e61fdc0c881430c661f1407dc80d01f5043e009801f096a18cc0f381e30375036e06b801500c6036c2ad88bd010e043c17440db897e)) (q (ReplayFast.packedGroup 6 0x25c450b818d14920db428786e30d8e0d1409a818f08161b843688121072203a44b48d27173103a6581836d0a1e1b8c3638345081606440288d23043a0e4408f8121007a030c07480e5004605dc6f9825c8323143c371897908ca2f420c7cb2f13a60db428786e30d8e0d142058347098e1b841e781210abe25f451581910132063a0c8c36d0a1e1b8c36383450dc21b4433083cf06660134551849d1732153c6b3840e831f18244d0413593222cbc4f3840b0a1e0f3c090897d13f6026409a89b0831b29244a88a170a1e15f4622418780962f944e840ef8ad2013c1e78333101204f462b86e30dc208fc4b686610da2118460c80ef06b503f61c48051007e0f9403c8b93024210a46c4811f157e0e8c10e84f909e22b8422c827b1bbe004e00980fc82f3004c1024161802630aa0aec01317a5053600985ca8297004c1dc40238026008a0a4c50b0ad200c46288b330caa2d8c23c83d4828f184c5728bf28287013c45b414186da0b5c515413d98ea202209cc36d025f304433488088247321c08ac51f17ee0a8c2f885808227004c28b83cd156615cc1da8bbc822300ac6bf410f8012135c3698b6a820300ac1e7837106661b8c37086610da224045518c1916d6067c1ca823d0a9e08fc07b821902021aaa085c3cf06661b8c37086e50d8e1984368865115462dac4bb854f0cd50416015804b079e0dc419986e30dc21b9433086d10ca22a8c60c8b6b033e019c10182ff01ee086413686ad0d0a1c6426c84b90d5611940d041038056012c1e78371068e326c36286cf0da2194c5b5819f189e019a080c26d08ca1c9a07dc3cf06e20ccc37c86e3081a03e63638477172103be07b81a10d0a1bd421a40ed86e22702010cbcd1a22008410a856709ae36fa070c5110482305206fc697160e2dd46508bd10eb208e42e386b081bb15cc28b83e5119215841218559199e115a06dc6c708ee2f42046c04907a600ac1cb878f07de315c10b82190dc61b8458386970cc2023407982ff0c761444286852b0a52170c2d084c50b120cd400483ff172101a603483ee81b31174067845a81af05bc35240d184ee10fa067c5b30e3903362328b3880e3062461e846d00e1025e6638393157102265188075897e26b2038c0c300822fe409e8b7d036a308c07c8bdf0596038a001c04f07ae048c0018aa080db0de4655406384220c32010cb6b1aa62d0200fc1e301c100662f08a2a802b062c670401380260cdc5184013802a007c03180190c6e0e7c1d8801300c6007c29d802080d70f3c63586d506b901161e78c4507d9007e00a857d003e008625a80d6803f018c00c8579002a0fd419c86c3003e15f425f836b0ace18cc5d680d7072231a403583ef0dca1944022806d010e060c010404580c60ebc1cf8493067204140ef8097008a26dc463893a808b253c016804480d70064038806b00d901c6043818300ea2962035c063075e0e7c24981df012e29ca010c0751455007e00c8063002a113431983f50afa0e4463480d708a2102c2bc836b0ace007c0f7819706721b0c46680210122291a010c4bf1351007e0b8818302fa061454a892700e228aa009c01309ee0052009c01300c60064104801480270e7c1d386ed00c6006419e833b002a13ec27786370c62114c223806b0b6a23fc56085bf01120334009884f0fb61dec43c8839113e0a1407a89bb05e208045484013923a148400a84fb0032004c3e687cb056a0a1a009c599123a14842da801508a6004c00f831d0e721b5c2f282af04c603940438020819b018c00c885110de1df43ee88ab10f6228441d82890b3a28b407a820118390226031826100d501d600c806311ee1f8a035c063002a006431b863109de0cf419d806b1582133c3a583110baa0ec41d386190ac201d40ee8093036a09e4123407580c6006403a82ed055a07940bc88bc80eb178c675406b80d601c403180190c6e28ac17382e9010e079445e406b80e2018c00a80190c6e127c318836b09860cec19c806b14b22bb430986c307da01ce37186c7120501c600c80630db501ae03183b1073e150400a80190c6e089c174802183ca033a00cc07100ea01ac00a83f508a213f41b5856700e6018c1d7839f0042006400f84f30afa12fc044849908860e4406b81db064e0cb41958103145609ec109823301b62dca044c06b002a15f40f180d680d7018c1d8839f002a01ac0f1808900e2005403581e300c6033404380cf873e0e9c37688fc819b16cc126406b80e201cc00a845100c6004c00f806b0b66070c071892318420ec419e82d309b901ae1d7807300c60e7c24c8071002a114422180750c5e0ec429d806b019a0cac06b40cd861628ac06687950f3e1d7c2cc8a2d0e822b0c0678a950f0a1e2c15b8789124e234c06481b91329033e1d7801f0e960502066ca2b075e0cf419d801f058203340a0813d1582076c2db881d08fe1d9c0e38a26819b28ac15c8a95106211fc53e406b80e201cc00a84510886018c03a862f075e007c06f80d9019a06e40ed832b027a2a54067852710ee20dc3de80f50b860ae403540cf81b221fc4478893106a29d436f40cd80c600541cf83b1011314ec06b407580c622ac0318073110e01c400a807509fa11443ee877d011213dc44b88e30e822b0c0668cd1124e1e8422180c9038e265443d40cd80c61f7444b81f51049) (ReplayFast.packedGroup 6 0xccc01681051a1215b4081811d0e5601ac3898673193231f4592828b16d6043436980f1001103ee5188bf101f5041e333895a81f7199c0728a6081e701f41aa804501d7026c4d640e580fa0d5402280a50cce01a40728a490cce254451883cf005a013c03e8355008a06e4064833301f6159c6228c6b01f2193c33186d31932019c60c8aa3093a0a2c10080f3046e19ba072c6670a4203161f4808880eb01f41aa8045014a039403a80c512a5039652880750cce01f41aa804501ca03ac1b680a5129103ae03e8355008a041c04d80ea820f06e407740eb8cce2e0c4d340e580ea199c03e8355008a03941b680a512ad039629083e9025e039425f8a5e81cb2e0c4d9407580ea199c528807d06aa011404d837110121b9432886e30d8e012c03e8355008a05f40dc80410666037409e80ef1342211c4d340dd9b0e28ba03ac07500fa0d54022866701ba026c03e8355008a05f4020804b06e20ccc5258a33135e00b40858d090ace240432686c5169a019c1a380b7042a130c087850081bb2a0403ac52100e9031603e8355008a026c03a80c192aa02fe0a1893880eb01f41aa80450abe026c0648bb50182130c03a8a2b00960dc41e78333116e00ac4d589a719360d1c55785150d2a1b1410b82190c7208e4304866b01e20ffc05f407580fa0d54022817d008228d40818d090dca01d432880ea8183012c03e8355008a026c52880c1116e269a060c07d06aa011408e804102fa01ac0258371005a019c10a811d066601d42b3850109ae2dac36986c7169a02dc0044075805a012c1b883cf0666342463886e50816039405b863c80d70dc41e7864f0c9a194436386d10dca32ec0cf8c6b08163122034c3711b0501962be80c4808b01144c6404d8afa30ea022c045009a285c0328069180628c2034c54707960f3c199836d00d201ac580849f0d9214440a0839b0a5a062c61740698a420fa403a4065942e01a403280c1024601ce2b985fd095201ca060c54706da03040358039093e03742b389e50212259c01d8391020e102c20b8423068a1474362866117aa36d41d48a0f002a08ac66941078f32115450784330cca36d2060c54700d603742b3849f0181031661d8c93185103062fe807398762d5c2658c930c262b94614406580d20624020842501160fa403280b280d301a40918c03022626d2034c03907d201a41e5857300e6127c2fe8c3b16ae132c649814680e715cc28b836d18d61b8c3638bbb068d01a625f89bc80cb0e4409080c1018a1dca026c073008a013403488bb00c901a60328569079e041c02186f1084232941b584c300d1041e50b8065020e15a46c281351806273a09ac5690df21b8c583850b084a2cac22f896c80cb300c531404d80e6011450b813506da013c23a83cf066600e42648b010d9a1b14364868d0c861984368851100ca07e46da804d173218e40fd850d0a5a0e6c11b823507fa09fc2e184668213013c1b68be50212193c3268c9b0d8e3704645413586da2e0c2908c47137d01ce0398a4e802b0f2c00a40dd86da0f3c4668d0901ba37043704073808a01cc045807707d217f4254857d07ce18dc61d862f061634ac0b0406b86da013c01c8dd318d601ac0cd86e30dc21b1c33086d1068a0d1c5518b99098e080c54c8ac909b101ce0398123137a0fa425f4123980628ca06ec3cf06da00e4620407380e60372083c9b501322562039c36d007212a42be896f1876130c2f9834703161b3451589d30d1a35aa032cda115450116022898d142e01945248a4f00e605dc09a8a17078e2d4c1c584a1007622ec0838a2b0246294209ac13513ed041e288810682ef01cc5278a4900ca0f1c50b84a100760e2c5a98099098605dc2888dd1020e28ac09189b082ef0e2c65b840b09420f3c19989a108ca1bfc66d4073949e285c5248a31099201ca09ac4a11baa36046da8c0919b504c612a8915010e237a032c06507d2022c05941078bc2010c1e38cb7069e102c26187051add019650b8a49026201944a840e1897a28aa06fccc10dc62c1c5d98d4480cb0dc402587230dc61b9432881350056019c0328219042e041c34b833301c204f42b480de826b012c1b887230dca19445f289d50cce28ca098ca171492143c37086d10cc21b8c36383e9097e0db41e7833300e600e458084c7068a26bc551804d093a2e6454c8203081e1bdc23187150d56144c26c407386da01cc28740e989be1462022c04501d22a1451840e9808a0fa405a80dd976a28c2022ca1701d201141b683e901ba00e44cc850f0dc61b8436386d1068e0d14058840b098615cc28b83cf0722091468984ff17fe2fea06ec5730a2e151c1b683cd007202645248b2f0942143c37186e10e021b1c33086d1068e0d14261840b13022e9c11380dd009e04c4551849d0de62e6206ec5db01ba04d44cf40dd81ba121423289a481bb05944d1404581d2285c06e836d0ae6266425080451269037650b817706da15cc06e8b2f0942011449f40dd8072151c1b683cf129e274402581870212193c3268dcf19361b1c33086d1093e130c1a2871716d6067c20589ab09ae10cc06e41778072285c2af851706da15cc5158a490942143c0b286e30e021b1c1a383450986102c4c085db026a121423289f6826b25f469a868681d300e40c6836d142e2924597850f0dc61b1c1a28135031e))) (q (q (ReplayFast.packedGroup 6 0xde28d8426804701ec0618022806b2f54035402f9b761582015c3910952309a014c12508b500862f78bf2802312a46f2400d88ca1c3a004c029001200346cb836d079e159c4a88c970cb21b244c184c30caa1b44621812a801b00246cb856707220db41e78b131902325c24f840b0caa196422a86d10d9210cc4c18359098619e2004c00906aa00345188011008a008449a802b00960dc400483cf070e00bc4c784d1006a159c27f850709ae085465c8ba100cd00d61c384d10056313437d8394805f00ac02583710012264440486e10dca1b443288da71a1900860048991013e22ec4b44011801a294400880531462003401a8031079e00bc50b8037078a1f5c26880590816058c2508c3519de196c5d28567156e008201bc9531b5e292a017c387006a00c41e78355005e13440348d8b0ace00dc28384ff0416135c6188b8d086602046a9835880d301643eb840b175213441e2838700120f3c1b88721174a01fc32e865b0e122adc2be850709fe14ec10584d70bb608842448487065a0fac1cc85531a6d01661c384d1129e0dc402580ed0ace2fd45e6402f870e254c525802f052a2752017c04b06e20f3c0b4802f0dfa195432c85670da2194459f40359b1e052401a4053946200445428a4f02922922008c0531462004450b842f19461fbc261805912a62f0c4ea40599066378c0ad893e80230044518403784ea375c5b440258bda18c2010cd0f0a750036518800d15fa00241f480b500230e1c2108ca3099a134c2558b4f168a077c5cd400d8052009401b800d150a293a006c3870042145c2b987d7078a13446d2834f001a004407489ad07ca0534213402180620f3c0108952806f29241e7803700b2285c00483e90942058c0188c5119de19742b38643135a03f402883871a2600fc4e9851f048a2c645b880691a4a2a4a034c197035203344fb4059813e26b201bc3cf00b2285c01b8daf12a101661c3803118a2195432c86d10ca225441e783710096370a01bc94f006200861b8804b00410096012803700a72bf45184037949200a40128a31150a293c62886550cc20f3c027808f04661b4401b8a170006058c4fb8c510caa198460c8197079e013c1998511154a2ec4335829d016e354201bc38b024a15e45c68b9b086610041af84d7075613fc3098b84805300244c6402587d2002404580ae801301f41aa80fb004a0dc41b6895906d61bc4004402580520094004817b08da01f41aa8b0f008900a61aa807d008a0024012817b08da0f2c25584990c0208ac6648be880130d5403e8045014a00a4004803586e2253a004c00900fa0d540148045014a01a2004c07d06aa0114052802900fa0d5402283710012026c49c400980520dac34e8371001213444a9400980520dc40048521006a24fc02c8942806b1484045802906d60f1c021869d00fa0d54022837102e22c8411580bf190e04544aa402981e601f41aa8045005206e4012812d001203240298075006a03745264035806a03bc51a8bb7006e1b1203aca490a8e06e409683cf066600ac08283ed146203e433186d301ed014e064802900a601d45268bb3106501d60dc8a5102022022029c02502e2010c1e380c900520d54046856717ee0e1c25a859308e2184c31a81a303ce36a201ac9cf0272275a014c029009e00d45da88b714a500de33086d101ed00d601b802900120f3c01a8a3313aa292c0168411176e03d46384035806a050c52640378052022c05280c0805300a45da8a4e805300a42a381b900120f3c01b8a3313aa292c0828bb701ea0fba01bc029149200d60308074805300a40528bb512cd00a6052894f00ea254a012c9f7006e00d460183e9005200942908088805302e405e80290176014c01240bd8192285a012c025006f06e405e4025806a300c50b83e9006e28ac05c802501b600d4072c18508d10096527804f017600d40c283330c0a19ec113802514622e7c2974037942e00dc05c40db8eb626ba01bc0a5055e03ac4a8403580fa0d5402280a501b627d401b80db01ca0f3c199894f009600d404d89aa806f036c5258bb5006d03ae014804b01760ccc3208a2b0c860a7c11280f0806f00dc52f80db817201f41aa804501b603aa07dc0a5008903ae4fb80eb009e0f3c1998035149d016602c895281b701f41aa8045017200dc06d8a85007603ec51589f30206027c4d341038666013c09b40fb83061d5a06dcbb500e900de03e8355008a00dc5244053809e0f3c1998052806f036c1e78333017200dc2088c7101f627da07bcc19154612745cc82ff040603dc0d085870d0903ee2088465172a054c2928523081103d636286d116d600b402586cf0ca6019c1008c99079e067c07a89011895036e06d8a4881e3054405d829f0c7a19f45ae40e58012274206dc0c901b6018419f807513f1036e06d84110176191206dc00913aa018419f8074819302944a840b993a60026004888b017a002404d8c3d1b56060417080b8817b0d5403e804481732cf40db8d1e80eb01f41aa80450012026c4d681b91462254401680751822198c06d840c80eb041468485210ada1cac37a89d3176e104436286450da202e405e8435173101ae3628bb6801301f41aa8045014a0024072836d06e2041c1b8836d06d62f8c4ac400981e603ec524895100fa0d540228075009e03942a381b90192) (ReplayFast.packedGroup 6 0x2c06489ad145606e41b9898d14922f040b68973154d020600583e9002a01fe2b383e9097e293c6de89ac80b3132402c404386e6044201bca7f00ce29f2013c04110f900865d58c968003159c000400b8042252401380430016253c00487b71295009e0138021129200244a5873d0042009c004894b00f22524005894f006e02e44a940378042255449a894900161d4c4a74027804e00844a4800b129e00240eb894a804f00844aa8021127200c449a402194620084601803680430fa40428037004e008400487ef1479009e0048021130e009c51f403780162922013cd77153a2d02005c951001603a2006c3150afa0092005ca3100161cf403c83771b5a00341e3869d196e134c2768080801b0fa405a8377195610ec6d684e709c2135c04d8037052a00341198027017601fa013c1a5004e28ac25a81730bf6346c618407f94a226340528a4e804f014c528898d004e293a006c3e307d201fc3a6819713ee263400689d2817711d40a78d00806f0ddc6d684e1078a0dd42688036814b2b9c32f8554811f05940ac89ee801701242bc800a809326b402488b714a10216033803e80a70fa42b38014804f009c042400788ca14546b98643000e1aa2018c03117d500fe2bc8014806700244cb401d80a600cc01f801d011e027e27a84f9166a0e745c54033803a15f4019808b011100ce51880a5003a15f406080bb003a00cc4c7896907a6159c6984033806600742b38d4b013d03064c6812506d6325c32c86c9149e1c1c5cd40bb931226a400e8579018102be6a58d611a21027e32b80da80e70964039402988ca281a00ec015150a027c1c08125002a019c25a8b8d019e2e6c21d80af00523564215821d16e22cc400e8aed179d02be25a80ae816f02dc52a8155140502de0b68904813f005403384b5013e02be1e485fd162e02bc31786190ba602da04fc067013e00a625a812507222e6c014858b0b5e02bc5a1409f896a0494033809f03c60e445c68b9b175e1004068409f807a12d4092806707222e6c064809f017610ac196825d15c502fe1c08057007601dc6ac80c302f202fa060cd43148d02fe01d8ddb0045000625a837f0001004e22e801308b502ee08e8b9d171a106c007805b17b102be31b830b0c5d004e200801280430ddc010409f8c6a2ebc18b81ee80430f0c010408187c632ac6d68441088a12ec05d80d880b709cc0938da8803b185431a400f803a003a015c445198900565218a4f002a002451d805b013626b40158a31014a25441b9808117062942040c37f013d00ae0048a3b078e0ddc021834f069a13342698c03052a002c20c8a4913a6294401585691456098c0b5813080b7290c00a8a4f131a016c0408a3101ce31a204fc4e31a7e13fc10a84c3018102064d6898d015e002451d83771802294428585690062314420f865d093e2c8c29484c316a61cd41ce8a490102038202dc0091476293c045805b01121ad41bb809f14a236b44a8850b0ad2139c01380cf166202fa015c32b0055033e1bf8119087a2e32015c5fb162d005652180dd019e00546018dff146100560678a4f0076002451d8c03146200ac00a89d3145600ac254838301ad033e52780cf0166002451d80751802294466086e3160e03ac518856909922aa2075c3c71b262d4a067c08b0112033c074c0091475035e12a80d709520e0c45c8d691a7a3504094811b09ce3274317830b04f50056254801507520202067c077078e0f8c1bb8cb70d3a016c1b284e11956033c22284d301770534220862f0ba202ec0a540dd9486037405840e7801228ec6008d9514a1037650b800914762634527808b00b6022435a8a5107a215a458880dd149102061bf85eb0d0210ec27384e10bf618dc19283290101008665184210f6e1334269802106c6165206ecafd0169002e1c386b506c2138c1f0800b087613fc28f8dc51709035e26482151bd207dc22e868d08161b3460d40bf9666176c58b40b9817e0dd41f1841c80f729240af89d280b300b41b98c408053117402c802880d701ac152807b0295003e00780b8804311ac01040c98afa10b2060c373116502fe1bb834a817b02f40b6815912f502f64c989ff02ae295a05dc5d30b2a101420184588173101c009c013087d02de0f181ed0931023e02b8381139502364da8a1d03322812040c38100b901d66948a1680bb017460b827a80e710ac0734025804a2efc318406780e6019a035c5d7054d019e033857500d6014a017c05f005d01ae2b9808100d6019c03b83cd170e0f8428b8a7909c601d4107802e8103019c03b83cd170e01ac02d807587c2138c46483690ba611ca035c5730a2e019c03b83cd170e11bc238806b15da14fa035c06700ee020403580670a2e01dc1e68b87130201d42fb8cf680eb0f8427484c103e200ba035c06700ee0f345c38517010e01ac29b85f707c233dc12284e909822d2c2b0801d012604ea035c06700ee145c040898080cf01ac03a806680d701ac44a80ae8103133c265853919ee2e1a03fc05b179602d203ac08100ea2634029806b127a0f4c53c823318a21954330807f011d02064c6807500a629e411989ad1b1a29ba03fc047181d01d644a805280d73004029c053147501a625081990d05019e0298a6680b3100421840538012290a025c3c90a760d442494045834a035a01ac36f0069)) (q (ReplayFast.packedGroup 6 0x8c62e83a1083610ac21f80cb01fe031c3038636800700541c68003000204740bf807301562e6c5c68d3d0836007a012cdb912cd008e25880ad02422dea001c01500360f74006807d0002022c00184b10dda0e840568cb10242320c20d843f01fe2be4045808d14ba30643318b63145e3354509400380fa022c056801b07ba048425886ed190631741d0840b083610fc07f8af915ea28a40018a7c80431b4433083dd0dda0e8c25883d7009e2a8c11985610ac6135c272861706be045c2198b7a803f10fc02d8ccc803b05bc0d1400d810a007c4c6400580ce0e340998066800300040338005071a0032002c0010962019a000ca310042279400280210002007c011801d011600945e0836f002229b2012c0010042006c525402380422672000c0010043008401f83dd000a0184045857b071a007c4ba80ad0966004457d89df07460dbc3c8402180462e8c0108a48804700fc0108005004600942bd83dd01160e3425980a915f60e8c0088035132d0096002801d007d008e1ee867713310076030838d003a022c0564021803600fa002c00512a1007e1e0838480370f742bd8724800b28c44e9803f0036001400f802101562882010cc970caa1b4402a8233071e013c1eb83dd0af612c46e383a31a26158c2b0861709ae0d7c2198bff1905007e00d803f149e0e3c69d815b149210445b3401b807e029c4c640059802256400f80211802001449f801b17c2253a00dc4c3003500866098004803f008400f80048043300449b400598020012008c4b30021007e1bd801d8782371a00dc37d09c615ec27f40118af636dc1d183dd09c600bc3a24003941e000c536400f8036003a006c57700cd002e23a80bc80130f6411d8aac8003000453b40078002290a002c94d000303a40028001072232ac21d80510012348c6d684f509c2009c10e811f07c6001c02e4009800a03a4000801107d2009c0338009003a0e446d68cab087a008c049843b09c200cc010872916c61b8c32d8ab70942058c00589e7005a104462984830986342c04b845f1422176c2b3853d00c604fc0e4801f0019008e0748001072200146d684e70012007401980210016004401383e900ce1d340cb89e7005a03342618a110356087c61c40218016008c008c0090066002c000802701d229240088d59187235244e94011800203a40028033001629241e880090a2a36c44fb83911b5a139c10f80210355002e004800b00650026000898d0132001600289ac800f001c3a68315060e0092003c027062e0c240124005805600c400280370ace007400483d3004e0004019804114762634008855f017e28ac00389f68023000401d8039004e274c03d841100d227dc0378011145501065248037806200dc4c6402387d2008c0134005800a00ae1f4802700ce2942002c01d000a0f4c0dc807500810016018801d131a009c000803b0cf628ac0dc83d301162dfc45b86990c860244002866d0dce06641f8802b0382034a020c3f10dc61a5c5bf400b804e15f461d80651926002a01bc027079a013403284a9082e17cc0438de6804f009c527402d93ce2f8453f4027805a009c062402d80a600cc00080e918022944045850b16a21c6c55d802c8067009c518402b93a601c44fb402787d202140008afd004e00ac0048a3880570004542802b003b007450b402b804e002451f8009004e29b425080df004e128466086e316c63144019402780022a141f48027003a0fa4015401d80020fa400e402b805602c2016cb7f1359009e0138014805700540008379196e1a7402b809f09da2cdc2228366804f00041bc8dad00da015c27a84ed00562cda011c521006d008611980208017105c005401196fe22dc12a8699000a0352000c00112a1002e1e485fd1bce0134254857d0a62012a000c3e90002005403f800a80030004008802307d20394059402380160004008857d001228ec2fe807707d2019c69983e30046102c65d86c90dca329c24f8423082e3474317815d0b221862011c5fd004617f4016837311ce125c5de849f09862c52011c3c9005a0dcc01184c3068e1b243728ca7093e124c04385428047021c29e401187d2019c6998001001600444c683e900ce00b41b980430ace02ba008c00914760fa405a800100160f8c03c83e900ce34cc0168373095e17f4008840b082e108c6388d1d02ba159c2c88b4280230fa40338d33002205144c68373008631545534001808a002c1f48dff1492002c000804507d201d4059837307d2019c6998ca70dc61b1c5db89d306e600b41f480671a66329c37186c7068a102c3728651001201042af8a2b009225f40ba80c30d0e009c6cc8047012a0974011858f041a0bec1b48a3a80930dcc01683e900ce34cc65386e30d8e0d1c261808f13ee1c041f480671a660f341988465184a12142848b0a808b002c19f8049008a293c02980588093000404d83e900ce0122000c98d0002002c52483e906e60cfc0408067008a01aa040c3731a6601ae61b8a16808b0fa41e9808880030204064898d1456002c04080a507d2019c6998009017228e4000815513ea059c1f184b5023a2e0402281a707420ecc0354001801228e41b98aa715ee2f7432c8b630816130c32886e300020fba05ccd3300120dcc0b68aa715ee2f7432c8b630816130c32886e307de000451d40a58102) (q (ReplayFast.packedGroup 4 0x452880031455001e527800b0022001a005c3bf000d00260048a488003001c005837b00020c9419480128003006421d84b10afe00046bd4009802a007400781b90012006a000c4e10001003e00780068027004c02e4015800e005450b401f800a28ec006836f0c7e003400f82150255007e2618d55000d0016003800513190036518800d000d00761de80108037018405a401180221bb2000cdad000100666558000802f2254000401581460002009c3e3000100461ef8000801b0034000400f800202844a8400d877630ca004c007000b0274000c9ad000e00141e080011aca28ea000c04f00120002002c0051319002e02f84e707b5000e2648002800b00c400040038a162aaa000ca5100021d7404240018002000c042808b0021000e0068003011601f40564003980200062bc8005002a0e3400d83dd001a0004001800f023a02ac2598afb07420e8c5cd8b8d0816106c21f801d0026006c0068001001602dc041865500422972005c01b00fa325c32a865b00422adc5358029001600642434013940229845538655004a29b2007c00d00fa022c056800d00fa005400d8003003e064c0458001024200f41c684b1004631745748013001e005c071811f17ad007e006807d011602b4000800d002a000c00d83dd00fa022c09084b10dda) (ReplayFast.packedGroup 0 0x7801f002a003400480050e5219745918007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19437 : (runProg 6 (evenMask 217) (s19437,get4 s19437 0) p19437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h24 h38 h47 h52 h72 h82 h85 h88 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6473 u24 24) u47 47) u88 88) u111 111)
  have u89 := (R (R (R (R Z6474 u24 24) u47 47) u88 88) u111 111)
  have u59 := (R (R (R (R Z6475 u24 24) u47 47) u88 88) u111 111)
  have u123 := (R (R (R (R Z6476 u24 24) u47 47) u88 88) u111 111)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z7350,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2093 121),(R u128 Z3200 128)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4656,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1397 27),(R (R Z7846 u47 47) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2348,Z3447⟩,⟨⟨(R u91 Z558 91),Z5182,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1571 27),(R (R u116 Z2695 116) u124 124),Z3743⟩,⟨⟨Z710,(R (R Z6934 u24 24) u88 88),Z710,Z710⟩,(R u108 Z1853 108),(R u57 Z2915 57),Z4124⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z7456 u47 47) u111 111),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,(R u108 Z2154 108),(R u128 Z3298 128)⟩,⟨⟨(R u72 Z386 72),Z4704,(R u72 Z386 72),(R u72 Z386 72)⟩,(R Z1470 u25 25),Z2450,Z3566⟩,⟨⟨(R u108 Z606 108),(R Z5471 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R Z1631 u24 24) u64 64),Z2753,Z3816⟩,⟨⟨(R Z747 u47 47),(R (R Z7056 u24 24) u88 88),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u101 Z1891 101),(R u57 Z2951 57),Z4184⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4520,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),(R (R Z7661 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u108 Z2250 108),Z3325⟩,⟨⟨(R u65 Z434 65),(R Z5088 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,Z2537,Z3619⟩,⟨⟨Z669,Z6758,Z669,Z669⟩,Z1726,Z2803,Z3863⟩,⟨⟨Z784,Z7173,Z784,Z784⟩,(R u101 Z1935 101),(R u57 Z3106 57),Z4248⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z7760 u47 47) u111 111),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u37 Z2281 37),Z3382⟩,⟨⟨Z504,Z5131,Z504,Z504⟩,Z1544,(R u116 Z2623 116),Z3689⟩,⟨⟨Z685,Z6860,Z685,Z685⟩,Z1812,Z2855,Z4056⟩,⟨⟨Z815,Z7266,Z815,Z815⟩,(R u101 Z1996 101),Z3178,(R Z4320 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4398,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z970 91),Z7371,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2112,Z3211⟩,⟨⟨Z298,Z4672,Z298,Z298⟩,(R u27 Z1401 27),(R Z2355 u38 38),Z3470⟩,⟨⟨Z576,(R Z5190 u124 124),Z576,Z576⟩,(R u91 Z1585 91),Z2700,Z3756⟩,⟨⟨Z715,(R (R Z6974 u24 24) u88 88),Z715,Z715⟩,(R u108 Z1859 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4140⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R Z7480 u47 47) u111 111),(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,(R u108 Z2158 108),(R u128 Z3305 128)⟩,⟨⟨(R u72 Z394 72),Z4720,(R u72 Z394 72),(R u72 Z394 72)⟩,(R Z1496 u89 89),(R u128 (R u108 Z2473 108) 128),Z3574⟩,⟨⟨(R u108 Z611 108),(R Z5492 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u128 Z1645 128),(R (R Z2776 u22 22) u38 38),Z3825⟩,⟨⟨Z761,(R (R Z7110 u24 24) u88 88),Z761,Z761⟩,(R u101 Z1895 101),(R u57 Z2955 57),Z4200⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4532,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R (R (R Z7673 u24 24) u47 47) u88 88) u111 111),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u108 Z2256 108),Z3339⟩,⟨⟨Z459,(R Z5096 u22 22),Z459,Z459⟩,Z1530,(R u18 Z2560 18),Z3635⟩,⟨⟨Z673,(R (R Z6819 u24 24) u88 88),Z673,Z673⟩,(R Z1737 u38 38),Z2811,Z3873⟩,⟨⟨Z793,Z7192,Z793,Z793⟩,(R u101 Z1939 101),(R u121 Z3132 121),Z4264⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4604,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1371 27),Z7773,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2307 101),Z3390⟩,⟨⟨Z509,Z5155,Z509,Z509⟩,Z1549,Z2632,Z3696⟩,⟨⟨Z689,(R (R Z6889 u24 24) u88 88),Z689,Z689⟩,Z1817,Z2862,Z4076⟩,⟨⟨(R u72 Z821 72),(R (R Z7295 u24 24) u88 88),(R u72 Z821 72),(R u72 Z821 72)⟩,Z2011,(R Z3182 u64 64),(R Z4336 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4412 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R (R Z7390 u47 47) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2135,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4682 u124 124),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1421 91),Z2374,Z3510⟩,⟨⟨(R Z590 u44 44),(R Z5321 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u91 Z1592 91),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨⟨Z720,(R (R Z6980 u24 24) u88 88),Z720,Z720⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2939 121),Z4152⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4488,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1147 u82 82) u88 88),(R (R (R (R Z7647 u24 24) u47 47) u88 88) u111 111),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,Z2168,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z5071,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,Z1501,(R u128 (R u108 Z2478 108) 128),Z3591⟩,⟨⟨Z634,(R (R Z5507 u22 22) u124 124),Z634,Z634⟩,(R u37 (R u1 Z1666 1) 37),Z2786,Z3832⟩,⟨⟨(R Z773 u111 111),(R (R Z7116 u24 24) u88 88),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u101 Z1899 101),(R u121 Z2979 121),Z4216⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4548,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1200 u85 85),(R (R (R (R Z7680 u24 24) u47 47) u88 88) u111 111),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2264 108),Z3353⟩,⟨⟨Z478,(R Z5101 u22 22),Z478,Z478⟩,Z1536,(R u116 Z2579 116),Z3642⟩,⟨⟨Z677,(R (R (R (R Z6824 u24 24) u47 47) u88 88) u111 111),Z677,Z677⟩,Z1762,Z2824,Z3879⟩,⟨⟨Z806,(R (R Z7232 u24 24) u88 88),Z806,Z806⟩,(R u37 Z1961 37),(R u121 Z3142 121),Z4280⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4620,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1380 91),Z7794,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2322 101),Z3433⟩,⟨⟨(R u27 Z515 27),Z5170,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u27 Z1554 27),(R u116 Z2677 116),Z3716⟩,⟨⟨Z699,(R (R Z6905 u24 24) u88 88),Z699,Z699⟩,Z1825,(R (R (R Z2885 u24 24) u52 52) u64 64),Z4096⟩,⟨⟨(R u65 Z872 65),Z7304,(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R Z2035 u8 8) u38 38),(R u128 Z3188 128),(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1003 18),Z7434,(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u108 Z2145 108),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u72 Z380 72),Z4690,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u91 Z1426 91),Z2379,Z3521⟩,⟨⟨(R u108 Z598 108),(R Z5448 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1606,(R u101 Z2732 101),Z3792⟩,⟨⟨Z726,(R (R Z7022 u47 47) u111 111),Z726,Z726⟩,(R u37 Z1885 37),(R u57 Z2947 57),Z4166⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4504 u124 124),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u21 Z1163 21),(R (R Z7654 u24 24) u88 88),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3317⟩,⟨⟨(R u1 Z408 1),Z5081,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1510,(R u57 Z2499 57),Z3615⟩,⟨⟨Z647,(R (R Z6736 u24 24) u88 88),Z647,Z647⟩,(R u101 (R u65 Z1698 65) 101),Z2798,Z3859⟩,⟨⟨Z777,(R (R Z7158 u47 47) u111 111),Z777,Z777⟩,(R u101 Z1904 101),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z4232⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R (R Z7707 u47 47) u111 111),Z1352,Z1352⟩,(R (R u108 Z2273 108) u124 124),Z3375⟩,⟨⟨Z497,(R Z5112 u124 124),Z497,Z497⟩,Z1540,(R (R Z2616 u52 52) u59 59),Z3663⟩,⟨⟨Z681,(R (R Z6843 u47 47) u111 111),Z681,Z681⟩,Z1786,Z2841,Z3883⟩,⟨⟨Z810,Z7242,Z810,Z810⟩,(R u37 Z1974 37),Z3155,Z4292⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4640 u124 124),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1390 91),(R (R Z7810 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2332,Z3441⟩,⟨⟨(R u91 Z544 91),Z5177,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1564 27),(R u116 Z2686 116),Z3722⟩,⟨⟨Z705,(R (R Z6920 u24 24) u88 88),Z705,Z705⟩,Z1848,(R u128 (R u116 Z2890 116) 128),Z4108⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R Z7340 u24 24) u88 88),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,Z2058,(R u128 Z3196 128),(R Z4364 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z7356,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2096 121),Z3202⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4660,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u27 Z1398 27),(R Z2351 u38 38),Z3449⟩,⟨⟨Z560,(R Z5187 u124 124),Z560,Z560⟩,(R u27 Z1572 27),(R (R u116 Z2697 116) u124 124),Z3746⟩,⟨⟨Z711,Z6940,Z711,Z711⟩,(R u116 Z1854 116),(R u57 Z2917 57),Z4128⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4460 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z7462,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,(R u108 Z2155 108),(R u128 Z3299 128)⟩,⟨⟨(R u72 Z388 72),Z4708,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1483,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3569⟩,⟨⟨(R u108 Z607 108),(R Z5474 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,(R (R Z1632 u24 24) u64 64),Z2754,Z3817⟩,⟨⟨Z751,Z7057,Z751,Z751⟩,(R u101 Z1892 101),(R u57 Z2952 57),Z4188⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R (R (R Z7662 u24 24) u47 47) u88 88) u111 111),Z1193,Z1193⟩,(R u108 Z2251 108),Z3326⟩,⟨⟨(R u65 Z437 65),(R Z5090 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1527,Z2541,Z3620⟩,⟨⟨Z670,(R (R Z6767 u24 24) u88 88),Z670,Z670⟩,Z1727,Z2804,Z3864⟩,⟨⟨Z787,(R (R Z7176 u24 24) u88 88),Z787,Z787⟩,(R u101 Z1936 101),(R u57 Z3112 57),Z4252⟩⟩,⟨⟨⟨Z161,Z4588,Z161,Z161⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7761 u47 47) u111 111),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u37 Z2284 37),Z3384⟩,⟨⟨Z506,Z5136,Z506,Z506⟩,Z1545,(R u116 Z2626 116),Z3690⟩,⟨⟨Z686,(R (R Z6869 u47 47) u111 111),Z686,Z686⟩,Z1813,Z2856,(R Z4064 u22 22)⟩,⟨⟨(R u72 Z817 72),(R (R Z7278 u47 47) u111 111),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u101 Z1997 101),(R Z3179 u64 64),(R Z4324 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4400,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R (R Z7383 u47 47) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2117,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z300,Z4674,Z300,Z300⟩,(R u27 Z1402 27),Z2367,Z3491⟩,⟨⟨(R Z587 u44 44),(R Z5191 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1586 91),(R u37 Z2703 37),Z3760⟩,⟨⟨Z717,(R (R Z6976 u24 24) u88 88),Z717,Z717⟩,(R u116 Z1860 116),(R u121 Z2931 121),Z4144⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4476,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R (R Z7638 u24 24) u47 47) u88 88) u111 111),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,(R u108 Z2159 108),(R u128 Z3306 128)⟩,⟨⟨(R u72 Z397 72),(R Z4724 u124 124),(R u72 Z397 72),(R u72 Z397 72)⟩,(R (R Z1498 u85 85) u89 89),(R u108 Z2474 108),Z3575⟩,⟨⟨Z612,(R (R Z5496 u22 22) u124 124),Z612,Z612⟩,(R u128 Z1648 128),(R (R Z2777 u22 22) u38 38),Z3828⟩,⟨⟨Z764,(R (R Z7112 u24 24) u88 88),Z764,Z764⟩,(R u101 Z1896 101),(R u57 Z2956 57),Z4204⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7675 u24 24) u88 88),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u108 Z2258 108),Z3341⟩,⟨⟨Z471,(R Z5098 u22 22),Z471,Z471⟩,Z1531,(R u116 Z2568 116),Z3637⟩,⟨⟨Z674,(R (R Z6820 u24 24) u88 88),Z674,Z674⟩,Z1759,Z2813,Z3874⟩,⟨⟨Z796,Z7196,Z796,Z796⟩,(R u101 Z1940 101),(R u121 Z3136 121),Z4268⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4608,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1372 27),(R (R Z7782 u47 47) u111 111),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2310 101),Z3403⟩,⟨⟨Z510,Z5158,Z510,Z510⟩,Z1551,(R Z2646 u123 123),Z3708⟩,⟨⟨Z690,Z6895,Z690,Z690⟩,Z1818,(R (R Z2880 u52 52) u64 64),Z4080⟩,⟨⟨Z822,Z7297,Z822,Z822⟩,Z2028,(R Z3184 u64 64),(R Z4340 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4416,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z7424 u24 24) u88 88),Z985,Z985⟩,Z2137,(R u128 Z3239 128)⟩,⟨⟨(R u72 Z334 72),(R Z4684 u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u91 Z1422 91),Z2376,Z3512⟩,⟨⟨(R Z591 u44 44),Z5341,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u91 Z1596 91),(R u37 Z2714 37),Z3787⟩,⟨⟨Z721,Z6983,Z721,Z721⟩,(R u37 Z1879 37),(R u121 Z2940 121),Z4156⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R (R Z7649 u24 24) u88 88),Z1148,Z1148⟩,Z2170,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z5072,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,Z1503,(R u108 Z2479 108),Z3595⟩,⟨⟨Z637,(R Z5508 u22 22),Z637,Z637⟩,(R u37 (R u1 Z1672 1) 37),Z2790,Z3835⟩,⟨⟨(R Z774 u111 111),Z7131,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u101 Z1901 101),(R u121 Z2980 121),Z4220⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4556,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R (R Z7685 u24 24) u88 88),Z1307,Z1307⟩,(R u108 Z2267 108),Z3359⟩,⟨⟨Z480,Z5106,Z480,Z480⟩,Z1537,(R u116 Z2581 116),Z3644⟩,⟨⟨Z678,(R (R Z6826 u24 24) u88 88),Z678,Z678⟩,Z1763,Z2827,Z3880⟩,⟨⟨Z807,(R (R (R (R Z7233 u24 24) u47 47) u88 88) u111 111),Z807,Z807⟩,(R u37 Z1962 37),(R u121 Z3143 121),Z4284⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4624,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1381 91),(R (R Z7803 u47 47) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2325 u111 111),Z3434⟩,⟨⟨(R u27 Z518 27),Z5171,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1558 27),(R u116 Z2679 116),Z3718⟩,⟨⟨Z700,Z6911,Z700,Z700⟩,Z1831,(R u116 Z2886 116),Z4098⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z7333 u24 24) u88 88),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u72 Z2055 72),Z3192,(R Z4352 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z7447,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u108 Z2147 108),(R u128 Z3292 128)⟩,⟨⟨(R u72 Z381 72),Z4692,(R u72 Z381 72),(R u72 Z381 72)⟩,(R u91 Z1428 91),Z2380,Z3524⟩,⟨⟨(R u108 Z600 108),(R (R Z5451 u22 22) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1628 u24 24) u64 64),(R u101 Z2734 101),Z3810⟩,⟨⟨Z729,Z7024,Z729,Z729⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z2948 57),Z4168⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4508,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1164 21),(R (R (R (R Z7655 u24 24) u47 47) u88 88) u111 111),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2198 108),Z3319⟩,⟨⟨(R u1 Z411 1),Z5084,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1512,(R u121 Z2516 121),Z3616⟩,⟨⟨Z665,Z6742,Z665,Z665⟩,(R u101 (R u65 Z1703 65) 101),Z2800,Z3860⟩,⟨⟨Z780,Z7160,Z780,Z780⟩,(R u101 Z1932 101),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4236⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z7720,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R (R u108 Z2274 108) u124 124),Z3376⟩,⟨⟨Z498,Z5113,Z498,Z498⟩,Z1541,(R (R Z2618 u52 52) u59 59),Z3665⟩,⟨⟨Z682,Z6845,Z682,Z682⟩,Z1787,Z2850,Z3884⟩,⟨⟨(R u72 Z811 72),Z7251,(R u72 Z811 72),(R u72 Z811 72)⟩,(R u101 Z1985 101),Z3158,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4644,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7815,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2341,Z3443⟩,⟨⟨(R u91 Z548 91),Z5179,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1565 27),(R u116 Z2689 116),Z3724⟩,⟨⟨Z706,Z6923,Z706,Z706⟩,(R u108 Z1849 108),(R u116 Z2891 116),(R Z4112 u124 124)⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R Z7341 u24 24) u88 88),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,(R u57 Z2067 57),(R u128 Z3197 128),(R Z4368 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),(R (R Z7357 u47 47) u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 Z2102 121),Z3204⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4664 u124 124),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R u27 Z1399 27),(R Z2353 u38 38),Z3463⟩,⟨⟨Z565,Z5188,Z565,Z565⟩,(R u91 Z1580 91),(R (R u116 Z2698 116) u124 124),Z3747⟩,⟨⟨Z712,(R (R Z6941 u47 47) u111 111),Z712,Z712⟩,(R u108 Z1855 108),(R u57 Z2924 57),(R Z4132 u22 22)⟩⟩,⟨⟨⟨Z35,Z4464,Z35,Z35⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z7474 u47 47) u111 111),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,(R u108 Z2156 108),(R u128 Z3300 128)⟩,⟨⟨(R u72 Z390 72),(R Z4712 u124 124),(R u72 Z390 72),(R u72 Z390 72)⟩,(R (R Z1494 u85 85) u89 89),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3570⟩,⟨⟨(R u108 Z609 108),(R Z5475 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u128 Z1636 128),Z2755,Z3823⟩,⟨⟨Z752,(R (R Z7063 u47 47) u111 111),Z752,Z752⟩,(R u101 Z1893 101),(R u57 Z2953 57),Z4192⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,(R (R Z7664 u24 24) u88 88),Z1194,Z1194⟩,(R u108 Z2253 108),Z3327⟩,⟨⟨(R u65 Z441 65),(R Z5093 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1528,(R u18 Z2548 18),Z3632⟩,⟨⟨Z671,Z6784,Z671,Z671⟩,(R Z1734 u38 38),Z2805,Z3866⟩,⟨⟨Z789,Z7178,Z789,Z789⟩,(R u101 Z1937 101),(R u57 Z3118 57),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4596,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1363 27),Z7770,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2285 37),Z3385⟩,⟨⟨Z507,Z5148,Z507,Z507⟩,Z1546,(R u116 Z2627 116),Z3691⟩,⟨⟨Z687,Z6871,Z687,Z687⟩,Z1814,Z2857,Z4068⟩,⟨⟨(R u72 Z818 72),(R (R Z7284 u47 47) u111 111),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u101 Z2000 101),(R Z3180 u64 64),(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z7385,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2122,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4676,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u27 Z1403 27),Z2368,Z3495⟩,⟨⟨(R Z588 u44 44),Z5192,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1590 91),(R u37 Z2706 37),Z3762⟩,⟨⟨Z718,(R (R (R (R Z6977 u24 24) u47 47) u88 88) u111 111),Z718,Z718⟩,(R u116 (R u108 Z1861 108) 116),(R u121 Z2932 121),Z4148⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4480,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R Z7644 u24 24) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,Z2160,(R u128 Z3310 128)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4732,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,(R (R Z1499 u85 85) u89 89),(R u128 Z2475 128),Z3579⟩,⟨⟨Z618,(R Z5497 u22 22),Z618,Z618⟩,(R u128 Z1651 128),(R (R Z2778 u22 22) u38 38),Z3829⟩,⟨⟨Z771,(R (R (R (R Z7113 u24 24) u47 47) u88 88) u111 111),Z771,Z771⟩,(R u101 Z1897 101),(R u121 Z2977 121),Z4208⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4540,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z7676 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u108 Z2260 108),Z3351⟩,⟨⟨Z472,(R (R Z5099 u22 22) u124 124),Z472,Z472⟩,Z1534,(R u116 Z2570 116),Z3639⟩,⟨⟨Z675,(R (R Z6821 u24 24) u88 88),Z675,Z675⟩,Z1760,Z2815,Z3875⟩,⟨⟨(R Z799 u8 8),(R (R Z7197 u47 47) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1941 101),(R u121 Z3137 121),Z4272⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4612 u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7788 u47 47) u111 111),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2311 101),Z3415⟩,⟨⟨Z511,Z5159,Z511,Z511⟩,Z1552,(R u116 Z2674 116),Z3713⟩,⟨⟨Z691,Z6901,Z691,Z691⟩,Z1819,(R (R (R Z2881 u24 24) u52 52) u64 64),Z4084⟩,⟨⟨(R u72 Z823 72),Z7301,(R u72 Z823 72),(R u72 Z823 72)⟩,(R (R Z2033 u8 8) u38 38),(R u128 Z3186 128),(R Z4344 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z7428 u24 24) u88 88),Z989,Z989⟩,(R Z2140 u44 44),(R u128 Z3241 128)⟩,⟨⟨(R u72 Z335 72),Z4686,(R u72 Z335 72),(R u72 Z335 72)⟩,(R u91 Z1423 91),Z2377,Z3517⟩,⟨⟨Z593,(R Z5439 u22 22),Z593,Z593⟩,(R u91 Z1597 91),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨⟨Z723,Z6995,Z723,Z723⟩,(R u37 Z1882 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4160⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4492,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u21 Z1160 21),(R (R Z7650 u24 24) u88 88),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z5073 u22 22),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,Z1504,(R u128 (R u108 Z2480 108) 128),Z3613⟩,⟨⟨(R Z640 u5 5),(R (R Z6719 u24 24) u88 88),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2792,Z3854⟩,⟨⟨(R Z775 u111 111),(R (R Z7132 u47 47) u111 111),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u101 Z1902 101),(R u121 Z2981 121),Z4228⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4560,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1324 18),Z7691,(R u18 Z1324 18),(R u18 Z1324 18)⟩,(R (R u108 Z2270 108) u124 124),Z3372⟩,⟨⟨Z484,Z5108,Z484,Z484⟩,Z1538,(R Z2592 u82 82),Z3645⟩,⟨⟨Z679,(R (R Z6827 u24 24) u88 88),Z679,Z679⟩,Z1765,Z2829,Z3881⟩,⟨⟨(R u72 Z808 72),(R (R Z7235 u24 24) u88 88),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u37 Z1970 37),(R u121 Z3144 121),Z4288⟩⟩,⟨⟨⟨Z191,Z4628,Z191,Z191⟩,⟨(R u91 Z1387 91),Z7805,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2329,Z3437⟩,⟨⟨(R u27 Z522 27),Z5174,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1559 27),(R u116 Z2680 116),Z3719⟩,⟨⟨Z702,(R (R Z6912 u47 47) u111 111),Z702,Z702⟩,(R u108 Z1846 108),(R u128 Z2887 128),Z4100⟩,⟨⟨(R u18 Z898 18),(R (R Z7337 u24 24) u88 88),(R u18 Z898 18),(R u18 Z898 18)⟩,(R u72 Z2056 72),Z3193,(R Z4356 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4444,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1025 116),(R (R Z7448 u47 47) u111 111),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2148,(R u128 Z3293 128)⟩,⟨⟨(R u72 Z383 72),Z4696,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1447,Z2381,Z3539⟩,⟨⟨(R u108 Z604 108),(R Z5452 u22 22),(R u108 Z604 108),(R u108 Z604 108)⟩,(R Z1629 u64 64),(R u101 Z2738 101),Z3811⟩,⟨⟨Z735,(R (R Z7028 u47 47) u111 111),Z735,Z735⟩,(R u101 Z1889 101),(R u57 Z2949 57),Z4176⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z7657 u24 24) u88 88),Z1167,Z1167⟩,(R u108 Z2205 108),Z3321⟩,⟨⟨(R u1 Z415 1),Z5086,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1513,(R u121 Z2523 121),Z3617⟩,⟨⟨Z666,(R (R Z6743 u47 47) u111 111),Z666,Z666⟩,(R u101 (R u65 Z1704 65) 101),Z2801,Z3861⟩,⟨⟨Z781,(R (R Z7164 u47 47) u111 111),Z781,Z781⟩,(R u101 Z1933 101),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4240⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4576,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7736 u47 47) u111 111),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R u108 Z2275 108) u124 124),Z3378⟩,⟨⟨Z499,Z5114,Z499,Z499⟩,Z1542,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨⟨Z683,Z6853,Z683,Z683⟩,Z1788,Z2853,Z3885⟩,⟨⟨(R u72 Z812 72),Z7259,(R u72 Z812 72),(R u72 Z812 72)⟩,(R u101 Z1987 101),Z3166,Z4308⟩⟩,⟨⟨⟨Z247,Z4650,Z247,Z247⟩,⟨(R u27 Z1395 27),(R (R Z7834 u47 47) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2342,Z3445⟩,⟨⟨(R u91 Z554 91),(R Z5180 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1566 27),(R u116 Z2692 116),Z3741⟩,⟨⟨Z708,Z6926,Z708,Z708⟩,(R u116 Z1850 116),(R u128 (R u116 Z2896 116) 128),Z4116⟩,⟨⟨Z936,Z7343,Z936,Z936⟩,(R u57 Z2080 57),(R u128 Z3198 128),Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),(R (R Z7365 u47 47) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2106 121),Z3209⟩,⟨⟨(R u72 Z287 72),Z4668,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u27 Z1400 27),(R Z2354 u38 38),Z3465⟩,⟨⟨Z570,Z5189,Z570,Z570⟩,(R u91 Z1584 91),(R (R u116 Z2699 116) u124 124),Z3749⟩,⟨⟨Z714,(R (R Z6973 u24 24) u88 88),Z714,Z714⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z2926 57),Z4136⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4468,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z7476,Z1141,Z1141⟩,(R u108 Z2157 108),(R u128 Z3304 128)⟩,⟨⟨(R u72 Z392 72),Z4716,(R u72 Z392 72),(R u72 Z392 72)⟩,(R (R Z1495 u85 85) u89 89),(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨⟨(R u108 Z610 108),(R Z5479 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u128 Z1642 128),Z2764,Z3824⟩,⟨⟨Z753,(R (R Z7108 u24 24) u88 88),Z753,Z753⟩,(R u101 Z1894 101),(R u57 Z2954 57),(R Z4196 u22 22)⟩⟩,⟨⟨⟨Z88,Z4530,Z88,Z88⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z7665 u24 24) u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R u108 Z2254 108),Z3337⟩,⟨⟨(R u65 Z443 65),(R Z5095 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1529,(R u18 Z2551 18),Z3633⟩,⟨⟨Z672,Z6785,Z672,Z672⟩,(R Z1735 u38 38),Z2806,Z3868⟩,⟨⟨Z790,Z7182,Z790,Z790⟩,(R u101 Z1938 101),(R u57 Z3124 57),Z4260⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4600,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z7771 u47 47) u111 111),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2299 u47 47),Z3386⟩,⟨⟨Z508,Z5150,Z508,Z508⟩,Z1548,(R u116 Z2630 116),Z3694⟩,⟨⟨Z688,(R (R Z6875 u47 47) u111 111),Z688,Z688⟩,Z1815,Z2859,Z4072⟩,⟨⟨(R u72 Z820 72),(R (R Z7285 u47 47) u111 111),(R u72 Z820 72),(R u72 Z820 72)⟩,(R Z2009 u111 111),(R Z3181 u64 64),(R Z4332 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),(R (R Z7389 u47 47) u111 111),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2134,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4680,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u27 Z1404 27),Z2371,Z3496⟩,⟨⟨(R Z589 u44 44),(R Z5216 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u91 Z1591 91),(R u37 Z2708 37),Z3763⟩,⟨⟨Z719,(R (R Z6979 u24 24) u88 88),Z719,Z719⟩,(R u108 Z1862 108),(R u121 Z2933 121),Z4150⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4484,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z7646 u24 24) u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,Z2161,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4988 u124 124),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z1500,(R u128 Z2477 128),Z3589⟩,⟨⟨Z621,(R (R Z5506 u22 22) u124 124),Z621,Z621⟩,(R Z1653 u88 88),Z2781,Z3830⟩,⟨⟨(R Z772 u111 111),(R (R Z7115 u24 24) u88 88),(R Z772 u111 111),(R Z772 u111 111)⟩,(R u101 Z1898 101),(R u121 Z2978 121),Z4212⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4544 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z7679 u24 24) u47 47) u88 88) u111 111),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u108 Z2262 108),Z3352⟩,⟨⟨Z475,(R Z5100 u22 22),Z475,Z475⟩,Z1535,(R u116 Z2578 116),Z3641⟩,⟨⟨Z676,(R (R Z6823 u24 24) u88 88),Z676,Z676⟩,Z1761,Z2819,Z3876⟩,⟨⟨(R u72 Z805 72),(R (R Z7228 u24 24) u88 88),(R u72 Z805 72),(R u72 Z805 72)⟩,(R u37 Z1959 37),(R u121 Z3138 121),Z4276⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4616,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1379 91),(R (R Z7789 u47 47) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2320 101),Z3432⟩,⟨⟨Z512,Z5163,Z512,Z512⟩,Z1553,(R u116 Z2676 116),Z3715⟩,⟨⟨Z698,Z6902,Z698,Z698⟩,Z1822,(R (R (R Z2884 u24 24) u52 52) u64 64),Z4088⟩,⟨⟨Z826,(R (R Z7302 u47 47) u111 111),Z826,Z826⟩,(R (R Z2034 u8 8) u38 38),(R u128 Z3187 128),(R Z4346 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z992 18),(R (R (R (R Z7429 u24 24) u47 47) u88 88) u111 111),(R u18 Z992 18),(R u18 Z992 18)⟩,(R u108 Z2144 108),(R u128 Z3246 128)⟩,⟨⟨Z352,Z4688,Z352,Z352⟩,(R u91 Z1425 91),Z2378,Z3519⟩,⟨⟨(R u108 Z595 108),(R Z5445 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u91 Z1598 91),(R u101 Z2729 101),Z3791⟩,⟨⟨Z724,(R (R Z7004 u47 47) u111 111),Z724,Z724⟩,(R u37 Z1883 37),Z2946,Z4164⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1162 21),(R (R Z7652 u24 24) u88 88),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R (R Z2194 u44 44) u59 59),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z406,Z5074,Z406,Z406⟩,Z1507,(R u57 Z2490 57),Z3614⟩,⟨⟨(R Z643 u5 5),(R (R Z6726 u47 47) u111 111),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2797,Z3858⟩,⟨⟨(R Z776 u111 111),Z7139,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u101 Z1903 101),(R u121 Z2982 121),Z4230⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u25 25),Z7699,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R (R u108 Z2272 108) u124 124),Z3373⟩,⟨⟨Z488,Z5109,Z488,Z488⟩,Z1539,Z2594,Z3661⟩,⟨⟨Z680,Z6842,Z680,Z680⟩,Z1773,Z2839,Z3882⟩,⟨⟨Z809,(R (R Z7236 u24 24) u88 88),Z809,Z809⟩,(R u37 Z1971 37),(R u121 Z3150 121),Z4290⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4636,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1388 91),(R (R Z7809 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2330,Z3439⟩,⟨⟨(R u27 Z531 27),(R Z5175 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1560 27),(R u116 Z2685 116),Z3721⟩,⟨⟨Z703,Z6917,Z703,Z703⟩,(R u116 Z1847 116),Z2888,Z4104⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R (R (R Z7338 u24 24) u47 47) u88 88) u111 111),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,(R u72 Z2057 72),(R u128 Z3195 128),(R (R Z4360 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1035 116),Z7453,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2150,(R u128 Z3294 128)⟩,⟨⟨(R u72 Z384 72),(R Z4700 u124 124),(R u72 Z384 72),(R u72 Z384 72)⟩,(R u21 Z1455 21),Z2435,Z3564⟩,⟨⟨Z605,(R Z5453 u22 22),Z605,Z605⟩,(R (R Z1630 u24 24) u64 64),(R u101 Z2740 101),Z3813⟩,⟨⟨Z738,(R (R Z7048 u47 47) u111 111),Z738,Z738⟩,(R u101 Z1890 101),(R u57 Z2950 57),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R (R Z7658 u24 24) u88 88),Z1168,Z1168⟩,(R (R Z2222 u111 111) u123 123),Z3322⟩,⟨⟨(R Z429 u25 25),Z5087,(R Z429 u25 25),(R Z429 u25 25)⟩,Z1516,(R u121 Z2529 121),Z3618⟩,⟨⟨Z668,(R (R Z6752 u24 24) u88 88),Z668,Z668⟩,Z1712,Z2802,Z3862⟩,⟨⟨Z783,(R (R Z7165 u47 47) u111 111),Z783,Z783⟩,(R u101 Z1934 101),Z3105,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4580 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u89 89),(R (R Z7754 u47 47) u111 111),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2276,Z3380⟩,⟨⟨Z501,Z5123,Z501,Z501⟩,Z1543,(R u116 Z2621 116),Z3670⟩,⟨⟨Z684,Z6857,Z684,Z684⟩,Z1791,Z2854,Z4052⟩,⟨⟨(R u72 Z814 72),(R (R Z7260 u47 47) u111 111),(R u72 Z814 72),(R u72 Z814 72)⟩,(R u101 Z1988 101),Z3177,Z4312⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4652,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R (R Z7835 u47 47) u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2345,Z3446⟩,⟨⟨(R u91 Z557 91),Z5181,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1570 27),(R (R u116 Z2694 116) u124 124),Z3742⟩,⟨⟨Z709,(R (R Z6927 u47 47) u111 111),Z709,Z709⟩,(R u116 (R u108 Z1852 108) 116),(R u128 (R u116 Z2902 116) 128),Z4120⟩,⟨⟨(R u27 Z941 27),Z7344,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u57 Z2083 57),(R u128 Z3199 128),Z4376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19437 ok19437)
