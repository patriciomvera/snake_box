import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33688 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 11215908654132681343016) (lf 1008893187614048286) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738445) (lf 1117024664285020260) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762365821102) (lf 17180917840) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1206988891270258698) (lf 107214867136570) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361316282518) (lf 8486258964412544385052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239449) (lf 1112518862949941308) (lf 15101239449) (lf 15101239449)) (node (lf 16712114361) (lf 1071977664975962192) (lf 16712114361) (lf 16712114361))) (node (node (lf 981886983952629915) (lf 900827139132686376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 1080969474959999016) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862815) (lf 7305793433487435923464) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543)) (node (node (lf 401449) (lf 1116999922857476160) (lf 401449) (lf 401449)) (node (lf 1614019) (lf 8412580087702768582708) (lf 1614019) (lf 1614019)) (node (lf 8121016361) (lf 8191345237617185357836) (lf 8121016361) (lf 8121016361)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 132503030833321) (lf 1116987275252531244) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 135798813491208) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 8191237171017337569328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113261375897734) (lf 878297595049787416) (lf 113261375897734) (lf 113261375897734)) (node (lf 12953526441) (lf 7084387479601361141788) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 122052099571763) (lf 8255168603) (lf 8255168603)) (lf 16846250171)) (node (node (lf 121506572230797) (lf 963877534184423468) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 9371954888128416448552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585337444088922204) (lf 8781641045777941495816) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 70926889590849)) (node (node (lf 128655344124076) (lf 131955624009812) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630279) (lf 9371810782835944980538) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 140747824168986) (lf 15906726115) (lf 15906726115)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 417811) (lf 1144030863249358932) (lf 417811) (lf 417811)) (node (lf 7852433477) (lf 12617932860) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056518695862450) (lf 7305793462074738245692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1243039680132513810) (lf 878297595318222876) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 9224227824150620029082) (lf 8486529180390187106332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 630578719991365640) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768221)) (node (node (lf 14966579355) (lf 1135014320159031342) (lf 14966579355) (lf 14966579355)) (node (lf 17114341567) (lf 9150395803058917769260) (lf 17114341567) (lf 17114341567)) (node (lf 6778806341) (lf 122055186694156) (lf 6778806341) (lf 6778806341)) (lf 141304224555201)) (node (node (lf 15906250925) (lf 1144037463741677664) (lf 15906250925) (lf 15906250925)) (node (lf 44535120453641) (lf 1144046259633373248) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127639781) (lf 108863462883376) (lf 139104127639781) (lf 139104127639781)) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 516119) (lf 1144050654458658936) (lf 516119) (lf 516119)) (node (lf 14967038103) (lf 16577708126) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 1071964470836330564) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 878300893987373086) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311917) (lf 9298275992726942973982) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 130851011411976) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131196)) (node (node (lf 1368103) (lf 954870335869190202) (lf 1368103) (lf 1368103)) (node (lf 11806492703664571351088) (lf 9371846803936382615596) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1450159) (lf 1144052856904466556) (lf 1450159) (lf 1450159)) (node (lf 12175328519692063621130) (lf 9372081006510169096264) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826438291503) (lf 13153992772) (lf 69826438291503) (lf 69826438291503)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 1369129474381414440) (lf 900812294115098664) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465223) (lf 9372081032898448162936) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 140752253354076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918820095555379332) (lf 117660831580246) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 16711950537) (lf 990899682174271556) (lf 16711950537) (lf 16711950537)) (node (lf 8523849851) (lf 1071986461069115472) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 1026927928699289640) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138589) (lf 7822320299542938452008) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699514015) (lf 8781532959386884407304) (lf 140202699514015) (lf 140202699514015)) (lf 9445881521099734106302)) (node (node (lf 101716705222793) (lf 963880284506996808) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 9371810779537410097204) (lf 1613893) (lf 1613893)) (node (lf 6778593321) (lf 8781650055176219508748) (lf 6778593321) (lf 6778593321)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 106114751733905) (lf 954865385248292922) (lf 106114751733905) (lf 106114751733905)) (node (lf 184724396580942) (lf 891811141905858572) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 8191246178216592326704) (lf 2007251) (lf 2007251))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 8265006121918684200988) (lf 16711622825) (lf 16711622825)) (node (lf 16846135515) (lf 130853897093200) (lf 16846135515) (lf 16846135515)) (lf 70926889607277)) (node (node (lf 120956816408716) (lf 1116999921515298860) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592303) (lf 9298185926231953539112) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 9445795890026731372552) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002353)) (node (node (lf 4094042157) (lf 1008923977362178134) (lf 4094042157) (lf 4094042157)) (node (lf 98531217785703672605851654) (lf 9298276008120105762874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 882790194729222170) (lf 16846282987) (lf 16846282987)) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 1135030261064368224) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 13288128563) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 8117459208518689669180) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 954870333855924252) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026781) (lf 9150620974244193681436) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 8781280757807751200776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 1335331) (lf 900827139937992756) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 893029) (lf 7231916387398939181068) (lf 893029) (lf 893029)) (lf 141303419248833)) (node (node (lf 103915728511117) (lf 1135032463510175844) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899512329) (lf 8486511190180933402696) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091565) (lf 129754184122416) (lf 139104396091565) (lf 139104396091565)) (lf 3506491))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515687) (lf 9150287705672744402968) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 16577839214) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040562678857908) (lf 8781650085962545086532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85231410240267290920763402) (lf 954870333990141982) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570810909) (lf 8486276985408123666472) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (lf 9445872510601273245884)) (node (node (lf 11342766243) (lf 1035935129162006586) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 1135039059036438572) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 9445615748240659480588) (lf 131407143526599) (lf 131407143526599)) (lf 3178761)) (node (node (lf 16040468655) (lf 810733704497758236) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 9298185950421209350228) (lf 1925325) (lf 1925325)) (node (lf 13503584176538181550126) (lf 130855037943876) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 106114751783081) (lf 1144006673993547816) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 9127780360) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 130857722298476) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11745353873) (lf 16107307019) (lf 11745353873) (lf 11745353873)) (node (lf 8120705081) (lf 8412490002516081475612) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227720) (lf 1153057307447263300) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8255266875) (lf 8781650099156684619868) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 9150485872852442087464) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 8707754990291166740488) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2105473)) (node (node (lf 101166412513416) (lf 131954818703432) (lf 101166412513416) (lf 101166412513416)) (node (lf 1459221260487139394) (lf 1080990366486544436) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196221107966115880) (lf 103364428267546) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3195163))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 7084346957107568115856) (lf 1026930675867746376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698586323) (lf 10335182874) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 999895880608383024) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1026927927625547800) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751533025091634) (lf 8412616103305648078876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070875) (lf 140754065293392) (lf 14967070875) (lf 14967070875)) (lf 68726792364093)) (node (node (lf 120958896808076) (lf 878304193596047406) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228341791) (lf 1117024660258488360) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 141304358969537)) (node (node (lf 59927477755949) (lf 1117010368419266646) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 8707755000186771390490) (lf 1941613) (lf 1941613)) (lf 3211569))) (node (node (node (lf 1188989885655097350) (lf 3408249) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103366442524850) (lf 1135032460087623780) (lf 103366442524850) (lf 103366442524850)) (node (lf 134705007206597) (lf 655411) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 8117459212916736180292) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 9372062967922403770396) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 96766150443016) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653533)) (node (node (lf 6778363945) (lf 1026927929504596020) (lf 6778363945) (lf 6778363945)) (node (lf 35738356260913) (lf 8412580083304722071596) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307497681093) (lf 8191147079233580695564) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506746634698944)) (node (node (lf 1062952877965025420) (lf 1117019164512288870) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490512009) (lf 1080989268317077576) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167116) (lf 108864268189756) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309885))) (node (node (node (lf 7379454317793767399558) (lf 3506559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1466535) (lf 9371846792941266337816) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 1112497971423395888) (lf 15101255881) (lf 15101255881)) (node (lf 974935) (lf 1071965570347958342) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897410068490) (lf 1035935127282958366) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95509714830349899516968988) (lf 7822230227550390878248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451415) (lf 8707655911099364409352) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634747966)) (node (node (lf 11745419427) (lf 1144021520219095098) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 9150422825756193669166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720846502) (lf 8707754992490189996044) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326217)) (node (node (lf 1958063) (lf 954848892573876252) (lf 1958063) (lf 1958063)) (node (lf 1794243) (lf 9298185957018279116896) (lf 1794243) (lf 1794243)) (node (lf 140203907735759) (lf 122059079008326) (lf 140203907735759) (lf 140203907735759)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 1335431) (lf 1335431)) (node (lf 132504104607919) (lf 963864887921655852) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695943) (lf 882803942382665736) (lf 1695943) (lf 1695943)) (node (lf 140753663525040) (lf 8707709976285125509168) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 95668115996806) (lf 138551552508028) (lf 95668115996806) (lf 95668115996806)) (node (lf 12953526453) (lf 8412526031313100505116) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867118911640) (lf 1112510067527876678) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16980598971)) (node (node (lf 6241624093) (lf 878304193461829676) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 1080981569588084776) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 1062924286098538504) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 15772016813) (lf 963886881576763476) (lf 15772016813) (lf 15772016813)) (node (lf 7822338331541218279556) (lf 8486367067296275890234) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 120956614574106) (lf 7449976939) (lf 7449976939)) (lf 3490077))) (node (node (node (lf 1122439) (lf 3244397) (lf 1122439) (lf 1122439)) (node (lf 8855301943827363070096) (lf 1135017066924834888) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8043744303020015894674) (lf 1112511164086730778) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 8707854091473201627184) (lf 2056371) (lf 2056371))) (node (node (lf 5704687641) (lf 1135014318682636312) (lf 5704687641) (lf 5704687641)) (node (lf 16845873339) (lf 8412670146501176623132) (lf 16845873339) (lf 16845873339)) (node (lf 1810525) (lf 6493884492663606050824) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 1288081174635470874) (lf 1026927929101942830) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 107761535320076) (lf 15772475619) (lf 15772475619)) (lf 141304224751857)) (node (node (lf 7315234829) (lf 131956428505099) (lf 7315234829) (lf 7315234829)) (node (lf 44535120453701) (lf 1080987068756918336) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399517228) (lf 1153006175592775706) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036538034) (lf 136355549151352) (lf 134153036538034) (lf 134153036538034)) (node (lf 12618104422856248573974) (lf 14764703795) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 9445624786226239815748) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 1144021518205829148) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 7084360459103108497438) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 9127460872) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527037)) (node (node (lf 1315106069726691362) (lf 1135014320561684532) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 96718788228421268288241712) (lf 9371810775139363586092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 129757741859012) (lf 8117414146134136815628) (lf 129757741859012) (lf 129757741859012)) (lf 3227907)) (node (node (lf 11142328850567662002214) (lf 138554572824700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745551) (lf 9150620998433449492552) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 129754989428796) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961))) (node (node (node (lf 1155085) (lf 107212988088350) (lf 1155085) (lf 1155085)) (node (lf 2023615) (lf 6641584557038233780252) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 882808893070671932) (lf 14430052505) (lf 14430052505)) (node (lf 2023639) (lf 8781650087062056714310) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 1144021518340046878) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472891) (lf 7084387486198430908456) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 8117414143935113560072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985951)) (node (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231119024) (lf 9297996781644673400884) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 999876089399083020) (lf 8121016421) (lf 8121016421)) (lf 3260685)) (node (node (lf 35737416622125) (lf 1116978479159509020) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 1144046261780856928) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 14764703824) (lf 140203773452463) (lf 140203773452463)) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 1369121227842879528) (lf 1144001176435408926) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15906480269) (lf 1135043461646352504) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762097385646) (lf 122060555403356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95118293082253) (lf 107215269789760) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515577) (lf 1080956280014962716) (lf 1515577) (lf 1515577)) (node (lf 16711852233) (lf 1112497972765573188) (lf 16711852233) (lf 16711852233)) (node (lf 17249018041) (lf 1153042459476590672) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983818403986) (lf 954870334661230632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 9150449844055423057960) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 882780299124572168) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415)) (node (node (lf 335881) (lf 1135014321366990912) (lf 335881) (lf 335881)) (node (lf 1630403) (lf 1080969475765305396) (lf 1630403) (lf 1630403)) (node (lf 6912811049) (lf 8707854071681992327180) (lf 6912811049) (lf 6912811049)) (lf 3227925))) (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751766673) (lf 1135001673762045996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076936) (lf 12013633548) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 8707746005082144538672) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 878300893584719896) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 129754385449040) (lf 6376087579) (lf 6376087579)) (lf 16846119099)) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 8486529186987256873000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922192) (lf 8707863076682223829000) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70926889394241)) (node (node (lf 128655344107682) (lf 1117009268907638868) (lf 128655344107682) (lf 128655344107682)) (node (lf 56630687899719) (lf 9371846811632964010042) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 7305703371390492999706) (lf 16846266603) (lf 16846266603)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 1482931) (lf 1008923973939626070) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 16577429564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 8117450201319434911804) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1080989265364287516) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 8117197971152999383048) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768189)) (node (node (lf 14966579351) (lf 1144021519413788718) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 9297969755648862617644) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 129751768203276) (lf 827491) (lf 827491)) (lf 141303956250849)) (node (node (lf 12684992653) (lf 1035953271707844708) (lf 12684992653) (lf 12684992653)) (node (lf 4899528713) (lf 9372062987713613070400) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091621) (lf 11811815472) (lf 139104396091621) (lf 139104396091621)) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 93696104730989123072213014) (lf 7084252369413516525592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430036119) (lf 15839158380) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 1153029265336959044) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640520) (lf 878304192522305566) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311901) (lf 6641602578033813061672) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 140746616209416) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345000124)) (node (node (lf 3154452519) (lf 963877535123947578) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 1080987067414741036) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024071) (lf 8191237151226128269324) (lf 6913024071) (lf 6913024071)) (lf 3547567)) (node (node (lf 16040468655) (lf 711654512695427100) (lf 16040468655) (lf 16040468655)) (node (lf 1695949) (lf 8412724220483030745172) (lf 1695949) (lf 1695949)) (node (lf 13503584176538450182222) (lf 120959433146436) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 106114751783085) (lf 1026913083681701928) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 806221308240166920) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363505) (lf 129757271130206) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828891648401540) (lf 123158389719136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639541) (lf 7084324429206577840156) (lf 8120639541) (lf 8120639541)) (node (lf 15101141145) (lf 1112511166905303108) (lf 15101141145) (lf 15101141145)) (node (lf 8389615723) (lf 1153051255569743952) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093878299) (lf 1035935127954047016) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 8412616109902717845544) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 9445615746041636225032) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099733975230)) (node (node (lf 828759099802173576) (lf 1008916280780783688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 9371846808334429126708) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120770601) (lf 9445795892225754628108) (lf 8120770601) (lf 8120770601)) (lf 3490073))) (node (node (node (lf 107761535877253) (lf 3490145) (lf 107761535877253) (lf 107761535877253)) (node (lf 132504104607913) (lf 1116994971833925690) (lf 132504104607913) (lf 132504104607913)) (node (lf 184724396580936) (lf 98415686582284) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007219) (lf 8707755012281399296048) (lf 2007219) (lf 2007219))) (node (node (lf 96766755176584) (lf 954870333587488792) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622809) (lf 8412580074508629049372) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 135805658841168) (lf 14832853147) (lf 14832853147)) (lf 70926889492573)) (node (node (lf 120958896808090) (lf 1135014320024813612) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592287) (lf 1080990365681238056) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 9445804897225986129928) (lf 17248821471) (lf 17248821471)) (lf 141304359002337)) (node (node (lf 3288702989) (lf 1026938375871692886) (lf 3288702989) (lf 3288702989)) (node (lf 127008023060679) (lf 7822320312737077985344) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958123) (lf 9445615755937240875034) (lf 1958123) (lf 1958123)) (lf 3440943))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1144037460319125600) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 13289021510) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 8707755018878469062716) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 963877533110681628) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 1135039057962696732) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 9445363544462503018504) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085)) (node (node (lf 1368227) (lf 954870335466537012) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 958565) (lf 7305703363693911605260) (lf 958565) (lf 958565)) (lf 9482770506747171700960)) (node (node (lf 130304812916909) (lf 1144039662764933220) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416009) (lf 1080987069293789256) (lf 5436416009) (lf 5436416009)) (node (lf 132507057627309) (lf 130853695766576) (lf 132507057627309) (lf 132507057627309)) (lf 3522875))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515671) (lf 1080956279746527256) (lf 1515671) (lf 1515671)) (node (lf 14430150857) (lf 17180917811) (lf 14430150857) (lf 14430150857)) (node (lf 991351) (lf 8781713136357328388164) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 963877533244899358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95507501207548606221221916) (lf 1080958479843557416) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 792708306576998408) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 11745435815) (lf 131954483085370) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 1144046258291195948) (lf 141300197728441) (lf 141300197728441)) (node (lf 127008828350631) (lf 891789697402585100) (lf 127008828350631) (lf 127008828350631)) (lf 3211529)) (node (node (lf 1433767) (lf 837755302262030364) (lf 1433767) (lf 1433767)) (node (lf 1695939) (lf 1144046260975550548) (lf 1695939) (lf 1695939)) (node (lf 140203907735787) (lf 140750642741316) (lf 140203907735787) (lf 140203907735787)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 1335429) (lf 1335429)) (node (lf 97318524493969) (lf 837764098355052588) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449862223) (lf 16577003528) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 140753327095916) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13892837521) (lf 16107307075) (lf 13892837521) (lf 13892837521)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253227672) (lf 108857020432435) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 8781713150650979549278) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 1144021519011135528) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 9298059825442386935848) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 8781541966586139164680) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841401)) (node (node (lf 828759099802173576) (lf 1117002671837872200) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 125907840344261) (lf 1117024661063794740) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843396739112) (lf 107762474844186) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 8855301943827497320616) (lf 1035937875122503752) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 12013748250) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1062946276331094064) (lf 2023603) (lf 2023603))) (node (node (lf 945853788618670227) (lf 1035935126880305176) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 8486403079600620503068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 1112511168515915868) (lf 14698569883) (lf 14698569883)) (lf 114852675792889672658419804)) (node (node (lf 1302559) (lf 878307492130979886) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1135039058768003112) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 693631313797922828) (lf 15504023779) (lf 15504023779)) (lf 141304358904033)) (node (node (lf 59926672416781) (lf 1144031966183538774) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9371900858127027437632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 990876586591518746) (lf 68726792429613) (lf 68726792429613)) (lf 3244337))) (node (node (node (lf 1188989886728839174) (lf 3424633) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1098981675520925874) (lf 131956831551590) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269653364932) (lf 1466448) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 8191246189211708604484) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 131954482839580) (lf 10671546503) (lf 10671546503)) (node (lf 33539064438813) (lf 9372080982320913285148) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890928797) (lf 103363220307976) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653501)) (node (node (lf 6778429481) (lf 1035935128759353396) (lf 6778429481) (lf 6778429481)) (node (lf 70922862583857) (lf 1080969475228434476) (lf 70922862583857) (lf 70922862583857)) (node (lf 134706081079493) (lf 8781442889593360089100) (lf 134706081079493) (lf 134706081079493)) (lf 9482770504547611443392)) (node (node (lf 1433647) (lf 1135033563021803622) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 9150611991234194735176) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167084) (lf 12617121852) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466519) (lf 1080987066072563736) (lf 1466519) (lf 1466519)) (node (lf 16711950551) (lf 98418102501424) (lf 16711950551) (lf 16711950551)) (node (lf 2040055) (lf 1153030364848586822) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 131954482855966) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187765) (lf 8264952085320225423400) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 8781442887394336833544) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894)) (node (node (lf 15503515811) (lf 900827140743299136) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 9371846805035894243374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108012517094375590) (lf 8781541968785162420236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178765)) (node (node (lf 16040452263) (lf 1008892088102420508) (lf 16040452263) (lf 16040452263)) (node (lf 1925315) (lf 1080990369439334496) (lf 1925315) (lf 1925315)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3293533) (lf 1597575) (lf 1597575)) (node (lf 132503030849681) (lf 1008900884195442732) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040845519) (lf 891811141637423112) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 7305793455477668479024) (lf 1007733) (lf 1007733))) (node (node (lf 113260302041222) (lf 139651064135806) (lf 113260302041222) (lf 113260302041222)) (node (lf 12416622761) (lf 1080962877084827676) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1112519963132674118) (lf 1794139) (lf 1794139)) (lf 17114816747)) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 8412724196293774934056) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 1071931485487497224) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 15772115117) (lf 1008922877850550356) (lf 15772115117) (lf 15772115117)) (node (lf 8412634141899923931268) (lf 1080969476167958586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960547) (lf 122056126218266) (lf 7449960547) (lf 7449960547)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 434227) (lf 1144024266179592264) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 11811577904) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8781641067768174051376) (lf 1859795) (lf 1859795))) (node (node (lf 5704687645) (lf 1144021517937393688) (lf 5704687645) (lf 5704687645)) (node (lf 138001394393243) (lf 9150539909450900865052) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 6936606350433440595976) (lf 68725987057749) (lf 68725987057749)) (lf 114852565098911132447113276)) (node (node (lf 1288081174635470870) (lf 1035935128356700206) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575611) (lf 6862999537914772619308) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 59927477723149) (lf 131956429316192) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899528773) (lf 9371972915721065496640) (lf 4899528773) (lf 4899528773)) (node (lf 1639378441399468076) (lf 8707863086577828479002) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 516153) (lf 138554572406908) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 14765416540) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 990899676335702084) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410057) (lf 878294296917508126) (lf 3825410057) (lf 3825410057)) (node (lf 35738221977629) (lf 9150449838557864919070) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 120955406614536) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664395965)) (node (node (lf 1315106070263562274) (lf 1144021519816441908) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 11806492703664705601592) (lf 8412616112101741101100) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134155788370116) (lf 8781496932788888633356) (lf 134155788370116) (lf 134155788370116)) (lf 3252619)) (node (node (lf 1360147564766552102) (lf 139654084452478) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 876623) (lf 9371981927318366765128) (lf 876623) (lf 876623)) (node (lf 9298240007367613317292) (lf 130854501072956) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473729))) (node (node (node (lf 147336437276682) (lf 107213659177000) (lf 147336437276682) (lf 147336437276682)) (node (lf 1368215) (lf 7379454319987958022172) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 1112496872717058108) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 8781713137456840015942) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 878296496611885096) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665325) (lf 9297996775047603634216) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424395685918) (lf 8191201120230085984264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358985919)) (node (node (lf 1384489) (lf 1026927930309902400) (lf 1384489) (lf 1384489)) (node (lf 1153027620096901296) (lf 7379562419573154644020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040457) (lf 1062926485121794060) (lf 6913040457) (lf 6913040457)) (lf 3293453)) (node (node (lf 35737416622121) (lf 1134992877669023772) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 9372063005305799114848) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762366017742) (lf 14898937936) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178833))))) (node (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 1369129474381430828) (lf 810740301567524904) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472097415308) (lf 1144050660901109880) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372022478413690945710) (lf 129757136912476) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112710479126669) (lf 109964250185800) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362543157) (lf 9150341751067296202780) (lf 4362543157) (lf 4362543157)) (node (lf 14295834777) (lf 107764152664132) (lf 14295834777) (lf 14295834777)) (node (lf 1153058410315284664) (lf 1062971565098647632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952621714) (lf 963877533915988008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 8117450172732132589576) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 3288670217) (lf 1144021520621748288) (lf 3288670217) (lf 3288670217)) (node (lf 1728707) (lf 9150449850652492824628) (lf 1728707) (lf 1728707)) (node (lf 8121000009) (lf 8781641047976964751372) (lf 8121000009) (lf 8121000009)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607917) (lf 1144008873016803372) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 16577036300) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 891809488611885104) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 878304192119652376) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 14967087323) (lf 135805524607056) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 121508719730829) (lf 1035935128222482476) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 1080989266169593896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088905808) (lf 8781650052977196253192) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 70926620958785)) (node (node (lf 128655344124066) (lf 1135023667417153620) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821735768226848834) (lf 1080987068354265146) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941739) (lf 7231970438291049119770) (lf 1941739) (lf 1941739)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 1532083) (lf 1144031962760986710) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 13154803780) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 8781532987974186729532) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 9150611967044938924060) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 8190984947447971807240) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180253)) (node (node (lf 14966841503) (lf 878304193998700596) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 7084387488397454164012) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 130851279847436) (lf 7315693667) (lf 7315693667)) (lf 141303956250817)) (node (node (lf 15906349229) (lf 131956697751652) (lf 15906349229) (lf 15906349229)) (node (lf 5436416069) (lf 9371900862525073948744) (lf 5436416069) (lf 5436416069)) (node (lf 132507057823949) (lf 120958090969136) (lf 132507057823949) (lf 132507057823949)) (lf 3440955))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515699) (lf 7822122132363240767512) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 16577822828) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 8191345268403510935620) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 8264916056523206393896) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 6936768480020026228744) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513899808129212)) (node (node (lf 6912548903) (lf 1008913531397734458) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 1080989266438029356) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927751) (lf 8707745985290935238668) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 11879702695) (lf 756690508969213980) (lf 11879702695) (lf 11879702695)) (node (lf 1679555) (lf 1080987070099095636) (lf 1679555) (lf 1679555)) (node (lf 13503516619794991923246) (lf 122058944790596) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3227973)))) (node (node (node (node (lf 9518817198302440800262) (lf 3408215) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 97318524526737) (lf 131952670801960) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449747535) (lf 9127223304) (lf 7449747535) (lf 7449747535)) (node (lf 141303419347121) (lf 130856782774366) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 918828892453732493) (lf 125357412974692) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362543145) (lf 7379472334386467536924) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 1071964475467087940) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 1153052355081388112) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 131954482937896) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 8486403086197690269736) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 891787498379329544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881518900173848766)) (node (node (lf 101166882300070) (lf 1026930679290298440) (lf 101166882300070) (lf 101166882300070)) (node (lf 1459212463588810818) (lf 8412670159695316156468) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1621361843396968488) (lf 9445804899425009385484) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3522841))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 132503030800529) (lf 131954281414720) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 135799081926668) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 8781541988576371720240) (lf 2056439) (lf 2056439))) (node (node (lf 221203) (lf 963877532842246168) (lf 221203) (lf 221203)) (node (lf 9150449853405299277976) (lf 1080969474154692636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070931) (lf 140746078945331) (lf 14967070931) (lf 14967070931)) (lf 70926889492541)) (node (node (lf 990895282651873420) (lf 1144021519279570988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 9150620980841263448104) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 84671790792716) (lf 17248821469) (lf 17248821469)) (lf 141304359002305)) (node (node (lf 7315267629) (lf 1035945575126450262) (lf 7315267629) (lf 7315267629)) (node (lf 8486466157489772093634) (lf 1080973874617188416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925347) (lf 891797393983979546) (lf 1925347) (lf 1925347)) (lf 3457327))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094107701) (lf 1035953268285292644) (lf 4094107701) (lf 4094107701)) (node (lf 16443482325) (lf 13288529990) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 8781541995173441486908) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504365) (lf 1144046257217454108) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218715) (lf 84671522357256) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719069)) (node (node (lf 1859747) (lf 963877534721294388) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 7822284272944942678060) (lf 17114325151) (lf 17114325151)) (node (lf 827461) (lf 792710505600253964) (lf 827461) (lf 827461)) (lf 9482770506747171700928)) (node (node (lf 130304007577741) (lf 131956831207435) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 9371954905720602493000) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590605) (lf 140749300564016) (lf 139104127590605) (lf 139104127590605)) (lf 3195197))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2023609) (lf 7084360455804573614104) (lf 2023609) (lf 2023609)) (node (lf 16711868629) (lf 17181335680) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 999907975236288582) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897477251082) (lf 1008913529518686238) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919622172) (lf 6862999535715749363752) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690001951) (lf 8117360100739585015816) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 11342766215) (lf 1116999922454822970) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728433) (lf 9298276000423524368428) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143297191) (lf 8117459182130410602508) (lf 131407143297191) (lf 131407143297191)) (lf 3227913)) (node (node (lf 1564847) (lf 864776900026302492) (lf 1564847) (lf 1564847)) (node (lf 1794255) (lf 9150621006130030886998) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 13288210502) (lf 140203907735783) (lf 140203907735783)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (node (lf 132503030849705) (lf 900814493138354220) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972615) (lf 846775145363636232) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011731837104) (lf 7231970450385677025328) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13892968593) (lf 16107724944) (lf 13892968593) (lf 13892968593)) (node (lf 8120639529) (lf 7084360458003596869660) (lf 8120639529) (lf 8120639529)) (node (lf 1117010369560772760) (lf 108863664291910) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980599019)) (node (node (lf 4093878285) (lf 878297596391964716) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 9371846801737359360040) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 9445624753240890982408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377)) (node (node (lf 101166882300040) (lf 1135017070347386952) (lf 101166882300040) (lf 101166882300040)) (node (lf 125908377215173) (lf 1144046258828066868) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843262521384) (lf 108861986488346) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (node (lf 8855234388183685070992) (lf 131954818285640) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 16577151002) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1071953475720052784) (lf 2056419) (lf 2056419))) (node (node (lf 3557007385) (lf 131954482806808) (lf 3557007385) (lf 3557007385)) (node (lf 12819341499) (lf 9150485866255372320796) (lf 12819341499) (lf 12819341499)) (node (lf 16846119067) (lf 1071977664975962163) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419772)) (node (node (lf 52228882915351) (lf 900827139535339566) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 1144046258022760488) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 96766418878476) (lf 15772459235) (lf 15772459235)) (lf 141304358904001)) (node (node (lf 4094009357) (lf 1026943873429831776) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489704943750) (lf 9371909865326282195008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 999883785980477466) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309873))) (node (node (node (lf 1188989886728962057) (lf 3449251) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1098981675520925874) (lf 1135033559599251558) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 974928) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8707755023276515573828) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 1116999920441557020) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860077) (lf 7379454321087469649950) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 107761266884616) (lf 139103322218701) (lf 139103322218701)) (lf 141304224522429)) (node (node (lf 6778429485) (lf 131954483036212) (lf 6778429485) (lf 6778429485)) (node (lf 35738222010417) (lf 9150449846254446313516) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008066820260036) (lf 7231970430594467725324) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482761497348356702400)) (node (node (lf 1360121175547961382) (lf 1144040762276560998) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 110514207752328) (lf 9371972920119112007752) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855504637150434525356) (lf 120958896275516) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))) (node (node (node (lf 106507) (lf 107212585435160) (lf 106507) (lf 106507)) (node (lf 1564839) (lf 1144046256949018648) (lf 1564839) (lf 1564839)) (node (lf 15101255833) (lf 1112510066051481648) (lf 15101255833) (lf 15101255833)) (node (lf 2089207) (lf 8191345269503022563398) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1116999920575774750) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187757) (lf 1080962877890134056) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 7231970428395444469768) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711701987074490430)) (node (node (lf 15503581351) (lf 954870336271843392) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151800) (lf 7084387492795500675124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 9445624755439914237964) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195149)) (node (node (lf 16040583343) (lf 1026906486611935260) (lf 16040583343) (lf 16040583343)) (node (lf 1925339) (lf 1117024664016584800) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 130855172161606) (lf 140203773485287) (lf 140203773485287)) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (node (lf 106114751766697) (lf 1026915282704957484) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827023) (lf 1112497968739041288) (lf 1827023) (lf 1827023)) (node (lf 958515) (lf 882802289357127728) (lf 958515) (lf 958515))) (node (node (lf 113261375783046) (lf 878287699444989976) (lf 113261375783046) (lf 113261375783046)) (node (lf 12416622745) (lf 9150395794262824747036) (lf 12416622745) (lf 12416622745)) (node (lf 6376104027) (lf 120952453726259) (lf 6376104027) (lf 6376104027)) (lf 17114816731)) (node (node (lf 10478164998020038606860) (lf 900827139401121836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808194401697964) (lf 1080987067146305576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 1152996279988125704) (lf 70925010329681) (lf 70925010329681)) (lf 70927023611969)) (node (node (lf 102266259734690) (lf 1026937276360065108) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670170696942895236) (lf 9150449853951027707962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8255299691) (lf 129752707727386) (lf 8255299691) (lf 8255299691)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 483379) (lf 1008922874427998292) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 12013928496) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 8707863098672456384560) (lf 1859763) (lf 1859763))) (node (node (lf 1243022086335823890) (lf 878294296783290396) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 12819325083) (lf 8412724189696705167388) (lf 12819325083) (lf 12819325083)) (node (lf 53332555767837) (lf 7231754255613330292744) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792886373586534460)) (node (node (lf 10671579287) (lf 131954482987054) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 9395896332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224686305)) (node (node (lf 12685025453) (lf 1117015865977405536) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 1117024661869101120) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873125) (lf 103365904662576) (lf 132507057873125) (lf 132507057873125)) (lf 3506487))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 417831) (lf 139654084034686) (lf 417831) (lf 417831)) (node (lf 14430134471) (lf 16577691740) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 999906875724660804) (lf 16980549861) (lf 16980549861))) (node (node (lf 1261038683667218440) (lf 878296495940796446) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311925) (lf 9371810767442782191646) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 122054918258696) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104127525053)) (node (node (lf 1315106070263595042) (lf 878307492936286266) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 11806492703664705601584) (lf 8486403088396713525292) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1099008066820260036) (lf 7305793435686459179020) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 11879702695) (lf 1135043458626453624) (lf 11879702695) (lf 11879702695)) (node (lf 647179) (lf 1117024662405972040) (lf 647179) (lf 647179)) (node (lf 1957999) (lf 140750105870396) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 147337511018506) (lf 107214061830190) (lf 147337511018506) (lf 147337511018506)) (node (lf 2023591) (lf 7822176177757792567324) (lf 2023591) (lf 2023591)) (node (lf 15101239497) (lf 891816092325429308) (lf 15101239497) (lf 15101239497)) (node (lf 13872528070710259515448) (lf 999920069864292432) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 837756402579759250) (lf 878300894658461736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399665309) (lf 8265006128515753967656) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025195679) (lf 8707709954294892953608) (lf 123710025195679) (lf 123710025195679)) (lf 141304358887647)) (node (node (lf 3825606697) (lf 1035935129564659776) (lf 3825606697) (lf 3825606697)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 6913040425) (lf 1071933684510752780) (lf 6913040425) (lf 6913040425)) (lf 3326221)) (node (node (lf 35737416605737) (lf 1144000076923781148) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 1080990369707769956) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017710) (lf 15838576720) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 1369129474381430824) (lf 837761899331797032) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695823) (lf 1144052859924365436) (lf 1695823) (lf 1695823)) (node (lf 141303419363565) (lf 130856648556636) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774704907479523460) (lf 116561319952468) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 16711852185) (lf 990899676335603763) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 1071978764487606352) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8191237149027105013768) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099734106334)) (node (node (lf 97318121824393) (lf 954873085252239432) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 9298023803242437673012) (lf 1859779) (lf 1859779)) (node (lf 8120999977) (lf 8707863078881247084556) (lf 8120999977) (lf 8120999977)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833297) (lf 131953476108340) (lf 132503030833297) (lf 132503030833297)) (node (lf 184723389923400) (lf 882803942651101196) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007267) (lf 8117459201921619902512) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 878307490654584856) (lf 11879456905) (lf 11879456905)) (node (lf 12416524441) (lf 7822284264148849655836) (lf 12416524441) (lf 12416524441)) (node (lf 14832853203) (lf 130849266335795) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 103364630364300) (lf 131954482970668) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362592315) (lf 9150611973642008690728) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 8781713103371979554824) (lf 15101321437) (lf 15101321437)) (lf 141304359002361)) (node (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 1144046259230720058) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 7305793443383040573466) (lf 16040943843) (lf 16040943843)) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 131956428898400) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 16577495108) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 9445615774628938547260) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 900827138327379996) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 9298185919634883772444) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 8707493781512778776584) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180221)) (node (node (lf 999903581552459926) (lf 878307492533633076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 9150422824656682041388) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 140746884644876) (lf 7315693637) (lf 7315693637)) (lf 141303956119745)) (node (node (lf 15906218125) (lf 1117018065000661092) (lf 15906218125) (lf 15906218125)) (node (lf 44535120437257) (lf 9371909869724328706120) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 122057602613296) (lf 132507057823917) (lf 132507057823917)) (lf 3473723))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 8412417942723020161048) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 15973376110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 8707854102468317904964) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 900827138461597726) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 8412490009113151242280) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 6912598055) (lf 1026927929907249210) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 9150611975841031946284) (lf 141300197744817) (lf 141300197744817)) (node (lf 6912794663) (lf 8781532961585907662860) (lf 6912794663) (lf 6912794663)) (lf 3424519)) (node (node (lf 12819243183) (lf 774704907478728732) (lf 12819243183) (lf 12819243183)) (node (lf 1794253) (lf 1080989269122383956) (lf 1794253) (lf 1794253)) (node (lf 13503584176538449985582) (lf 129755526299716) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 1134999474738790440) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 12013600776) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541484) (lf 140752387571806) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918828892453707908) (lf 126456924602470) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 16711753881) (lf 1112519962998456388) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 8707863122861712195676) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472877) (lf 1080973873006575656) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 8191246156226359771144) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9408965512754617893054)) (node (node (lf 96768366002312) (lf 1035937878545055816) (lf 96768366002312) (lf 96768366002312)) (node (lf 1459221259681833026) (lf 1080987067951611956) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1621351947657871400) (lf 96767358402586) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3162395))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607889) (lf 1135012668878323776) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 1112511163147206668) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 990888681219424304) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1008913529116033048) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 140749501890640) (lf 16846151899) (lf 16846151899)) (lf 70926889361469)) (node (node (lf 990895282651873420) (lf 878300895061114926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341807) (lf 9298194933431208296488) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668572) (lf 7231817308207136849932) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969585)) (node (node (lf 33538393350157) (lf 131955758227542) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 9371846814931498893376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056427) (lf 8191246166121964421146) (lf 2056427) (lf 2056427)) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 499765) (lf 131956697333860) (lf 499765) (lf 499765)) (node (lf 16443416773) (lf 16577511494) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 891820483728162884) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546515) (lf 1026927927893983260) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504349) (lf 9298275991627431346204) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 8191047997842755108872) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719037)) (node (node (lf 3557138473) (lf 1008913530995081268) (lf 3557138473) (lf 3557138473)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8117360102938608271372) (lf 7315693637) (lf 7315693637)) (lf 9482770506747171569856)) (node (node (lf 130304812884109) (lf 131956831969382) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 107764756545596) (lf 139104127590573) (lf 139104127590573)) (lf 3277117))) (node (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564851) (lf 7822284261949826400280) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 17181892736) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 1062958370958999622) (lf 974951) (lf 974951))) (node (node (lf 85232590957988797898440714) (lf 1026927928028200990) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95509714816837451367415836) (lf 7084360464600666636328) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701855) (lf 8191147077034557440008) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747998)) (node (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846534) (lf 8191246158425383026700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293449)) (node (node (lf 16040583343) (lf 900805697045331996) (lf 16040583343) (lf 16040583343)) (node (lf 1925327) (lf 1144046261109768278) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 120959567364166) (lf 132507192058031) (lf 132507192058031)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 106114751783057) (lf 954857688666898476) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040714439) (lf 1112492471180820488) (lf 16040714439) (lf 16040714439)) (node (lf 140753663541424) (lf 7305757426680649449520) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 13892968607) (lf 136352529252472) (lf 13892968607) (lf 13892968607)) (node (lf 8120639513) (lf 7822230220953321111580) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253129368) (lf 135802974240838) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980599003)) (node (node (lf 6241361933) (lf 878300894926897196) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971869) (lf 1080980470076440616) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 990866690986868744) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 12550791341) (lf 1144024269602144328) (lf 12550791341) (lf 12550791341)) (node (lf 8412670172896167502018) (lf 8412580091001303466042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 10335420442) (lf 1925227) (lf 1925227)) (lf 3326235))) (node (node (node (lf 9666409167489918369799) (lf 3195245) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 8855301943827497320592) (lf 1117002668415320136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 882803943590625306) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8191345257408394657840) (lf 2056403) (lf 2056403))) (node (node (lf 5704491033) (lf 1116999920173121560) (lf 5704491033) (lf 5704491033)) (node (lf 12685107355) (lf 9371846795140289593372) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 76974940848136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 52231030431771) (lf 954870335063883822) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 103363488743436) (lf 15369789603) (lf 15369789603)) (lf 141304358772929)) (node (node (lf 7315365933) (lf 1035951072684589152) (lf 7315365933) (lf 7315365933)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 1639370194860933164) (lf 1062934181703188506) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3359031))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 134152768102578) (lf 1144040758854008934) (lf 134152768102578) (lf 134152768102578)) (node (lf 12618104422856248672278) (lf 2023504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 8781541999571487998020) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 1135014318951071772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 1080956280149180446) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 108860778528776) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 1315079681447624738) (lf 1116999922052169780) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 70922862567473) (lf 9298023798844391161900) (lf 70922862567473) (lf 70922862567473)) (node (lf 134156258156770) (lf 7305757406889440149516) (lf 134156258156770) (lf 134156258156770)) (lf 3162371)) (node (node (lf 11142328850567662002214) (lf 136355549569144) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 647235) (lf 1080990367828721736) (lf 647235) (lf 647235)) (node (lf 9298240007368015970476) (lf 122058407919676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408193))) (node (node (node (lf 221195) (lf 107212853870620) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 16711868617) (lf 999895880608145456) (lf 16711868617) (lf 16711868617)) (node (lf 2023655) (lf 8781641079862801956934) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 1135014319085289502) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187741) (lf 9297969753449839362088) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 7305757404690416893960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985967)) (node (node (lf 15503515783) (lf 963877535526600768) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151792) (lf 9150422829054728552500) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 990868890010124300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244301)) (node (node (lf 1450033) (lf 131951865495580) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 1135039062526099552) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 131407411994799) (lf 140750776959046) (lf 131407411994799) (lf 131407411994799)) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 97318390276241) (lf 131952939237420) (lf 97318390276241) (lf 97318390276241)) (node (lf 1958095) (lf 98415418146824) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 8117450194722365145136) (lf 1007667) (lf 1007667))) (node (node (lf 113261375897744) (lf 878294296514854936) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711622837) (lf 9297969746852769595420) (lf 16711622837) (lf 16711622837)) (node (lf 6241869851) (lf 120958292295760) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 103914386186381) (lf 954870334929666092) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 9298167911833444024360) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 8191345235418162102280) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590881)) (node (node (lf 128654538801314) (lf 1035944475614822484) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412670172895966150788) (lf 9298023806540972556346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 130852219371546) (lf 16040960235) (lf 16040960235)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 1135023663994601556) (lf 417827) (lf 417827)) (node (lf 6241820741) (lf 12616958003) (lf 6241820741) (lf 6241820741)) (node (lf 1728691) (lf 8781650074967428808752) (lf 1728691) (lf 1728691))) (node (node (lf 1243039678521868306) (lf 878296495806578716) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 16845856923) (lf 1080987066340999196) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057693) (lf 7305541231908302716936) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768237)) (node (node (lf 12819095707) (lf 1116999921649516590) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 7822230229749414133804) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069)) (lf 141304224686273)) (node (node (lf 11879686285) (lf 1135030264486920288) (lf 11879686285) (lf 11879686285)) (node (lf 5436416071) (lf 1135039060378615872) (lf 5436416071) (lf 5436416071)) (node (lf 139104396091627) (lf 107763951239216) (lf 139104396091627) (lf 139104396091627)) (lf 3522871))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 417815) (lf 1135043455203901560) (lf 417815) (lf 417815)) (node (lf 14967038151) (lf 14899634270) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 1062957271447371844) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 878297595452440606) (lf 10268893321) (lf 10268893321)) (node (lf 35738221912093) (lf 9371846796239801221150) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 129751499767816) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131228)) (node (node (lf 1315106070263595048) (lf 900827140340645946) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 11806492703664705568816) (lf 9150485875051465343020) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 134156258156740) (lf 882782498147827724) (lf 134156258156740) (lf 134156258156740)) (lf 3416479)) (node (node (lf 12819243183) (lf 1144050657881211000) (lf 12819243183) (lf 12819243183)) (node (lf 876635) (lf 1144046260170244168) (lf 876635) (lf 876635)) (node (lf 69826438324271) (lf 108864805060676) (lf 69826438324271) (lf 69826438324271)) (lf 3547567))) (node (node (node (lf 1206988891270258698) (lf 107214464483380) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2023575) (lf 8412471988117571960860) (lf 2023575) (lf 2023575)) (node (lf 16711950549) (lf 1112497972228702268) (lf 16711950549) (lf 16711950549)) (node (lf 17249018101) (lf 1062970465587003472) (lf 17249018101) (lf 17249018101))) (node (node (lf 981871590655615122) (lf 878307491728326696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100906021045) (lf 8486367057400671240232) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 8781496930589865377800) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887615)) (node (node (lf 3288670217) (lf 131954483134528) (lf 3288670217) (lf 3288670217)) (node (lf 581699) (lf 8265006135112823734324) (lf 581699) (lf 581699)) (node (lf 8121016393) (lf 1152998479011381260) (lf 8121016393) (lf 8121016393)) (lf 3178773)) (node (node (lf 11215908654132681343016) (lf 963857191340261406) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 9150621013826612281444) (lf 15906611405) (lf 15906611405)) (node (lf 8855513644349823500462) (lf 15972810832) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p33688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2052210c6e902660f741ec8fc91f5237bc41a88371076044c42d885d10821e3c3b5881901d6131c00184211f5d3f3e3748fcf1fba3f7c7e44fe18b5618027efc401106a03c642d878f094a04cc20383dd07b23ea40f88fdf015a03c27efc2af0b56069401083f69f9f3f3c6f98f9b1a753f762068df48dd31ba46e84fd583e2027a791c0a100361f962d583f68dd310347e786e90816101c6fb8df31f9237c46fa86fd107220ec42688410fca2064791852b0a213c8e203840b1be210346fa86fd1faa37bc62783d907e20f9c1fa84b11b2a044c26384c9084210ec0f880a10c0a003c0218f231dc60e7c6ef4fdb81423f6601c80aa9fa3129437e8fd09faf102c206840707ba0f6c6fb8df11bea3eac37e8def1fab12947e8c5290a213f3e0d481ad1c951ba637483db1be616e441b885d080e3f3c7e98fd119ed3f4e01c80a301353f463d8840706ae08140e9809f0146335a7e7cdd107b637cc2dc883710ba1ec41ab8d6d830a0822374c3db1be616e441d88410f9e20dc42e87b1081610342038f9b1ae6355c6b78357040a074c050801700323f3c08386e91ada044c7e58d308dd3041c374810b1a613f3e17682af1f9b16ac0d24fcb896203fa517cb57010628ba7e4c3db1be637440d885b89f8f08247e2c7b510053e6e1ed8f9a9f8719e433a850a9f8305141a580a09f7f09c431e85709f7b15340c1883390660e3a7ddc07b0ee61dd442d885d0f1e1dac075800300a53ee60f4809c9f6f01f43b9885b0f1e04247b24fb5889a1a042494fb3831e2c3a7d8c07d0eea21743b58faf82fe014a7d6c2b702013eae6f98f951a753ea60a08d948f2b21043ca4fa79aba39541f483e3058606ec03f877310b61e3c07682af03e20684300860b03a13e96013806e8d871b0c36786409f4700fc1e783b09f43060477c4f9f85721a927cec83d104a1dec03d4f9b9f2601f27cac6b11f29206e7c2881a9f330f947cbc249048e008a7cac117037601ec7c9cebd0b713e460f786009def061477b4f8f83e202827c6c7550be61d3a7c5c1f101391ed641287b49f13100c0474edf87fe3b7a7c3c0811d7a16da7c2c8251079144e1fe808e8a1f144c1f6850e8be30fbc1fa850c8bd717c42f583f69e4319d41a38f208e1719d43854f838d321b827c0c02707a60e727bfc2a903250956121829d04a93df669a81111b891fe63fc83e09ef71f8c3fe4f7980fa3dde2128f758efa1f4c4024f738eee014c3b6c84d0ed93ce679c88689ee3217441b4f6f8cb21a127b6c3410e6a0de2159c23d01ce0aca7b5c23d05653da643588688d0b19cc15486849ecf09dc1bc4f65815a03aa7b1cf5b00f91f8e42e87e29ec33c141c74f5f9d7e1dca7aec07b071a3d6e3be87d30fd53d6640f885b0ff51f763ee87df10cd1f0643587c09eaf04446664f5582de15ca7a9c67509fe1c2c13b84669ea319cc3424f1f8ce63c7a7a7c4450c813d3632e85c30dbd3d2e19f83789e9319cc1548f1e9e8f18dc3714f4585420d04115837290173ce44054f438cea1a4c3834f419a7634e41dc8d3c9e7f04346c94f3d84860c2c14c866104a93cee33b8f229e7321ac427475f8ebe1f0c1584f378b921b9279ac7d91e6721544294f318cba1b8a797c0dd0ec2215a12cc24304b13cb634986e09e57090c14c82549e53089c30c4f27821a34b23b1c7630fb91e2642a87889e4b19cc32b8f2304d21a12423c6730cb60a7c34247658eca211c3104f238a6615ca790c69f0e151ede3b287b704c53c7e32a86849e3b1a4c320478b8cca095a3b0c7610f153c6e12286750d3e1902129c24304a5095e12182569e330cbc78bc68d056308f41584f1590d6202a789c6930e111ba625580fe84a3090c12846e58dd218943724f1185220a2c5774f0f8c6a155a761c65f0dcd157e194835f04c63b0c3ea45598cee05cc29d857086f71564313855e86ef0dec133837696072c1c57e871916053c365de8c030e2e3012785c02901110dbe331855486cf0dbc1b382809e13117c1d74f079dc6151c419c7e90b1e1d763ae88329e0b20e4781c84d0fc93c0613a837288b319c422c4ea780523a9a77fc1d904c61eae3d588550f750ec61c183b09dfb00a41fe808a908b20dc42e882e8f5b21143d6419582de15d20c7c18f04d2065277dc1750a6615c277cc1ab1def01f477ac2031de71dd442e87b09de3026c04e806d00d603541a482a71d593bbe1e18ece9ddb078c2ff475b80fa1ddc3ad87e5071d3bae2a385b69dd3131c773c7791dcb210440c4ee386fa153c1c74ee18306014a76fc5a507ed3b762cf83f69db705343204ed9838e175276bc7e90f4b20943d24ed5895a1902769c4b107ed3aee75d807d80ea01f2768c17f077a3b3e01980529d9b06042a681589d97078404e4ec9854e0632763c2a306f13b1643188488fdb216c3f64ec390d61eda760c56516b93abe1a686931d5d3afe42d878e9d7b20f4412877a9d77056475cc7770f4721343d14eb78a9216da75ac4bb0c9e1ada415c82d10553ace193823d058e0ac2758c42d08ad3abe33a85010e561c2a756c67702de0a02755c3470d3e0b02754c41f01413a9e1fe839a9d4b0cac1af4ea38cea17e4750c1750aed3a7e145829117013a760b785709d37119c06684989d33020c0984e97810607425f6c66f0ce22fb25b8c32706522dc274ac0470769) (ReplayFast.packedGroup 6 0x3e027aac6771ea93c4e33a8f129e8b1cd47a24f11852a3c4277dc6771df5065633b81949ff30f2477143b587060ed21d6c38307593a561c18e948e0f19d4383470f8cea1c3a384c6750e1110e61c2843887330e041cc470d8cea1c32059c249016515ce33b85729d4319dc75045778cee15da2b7c6770add3a7633b8e9c8ae319dc2b845758cee15d21d9c38307650ebe1c183ae8a7b0e1c29e439787020e5a1cfc381073d0e761c0839c87370e041cd44678cf2119a7dfc41f1ff118ce3198fbea04f1ce47a44bed8cd62fb2753c3811d4d210602284191d95208e42088229f6f01d47db50258fc61daa811c41707ed3fc62548ff09ecb0fe47b2502187c60fb426e501f83ca0a02421c825108540761fc901b8702112c1cf50198dda179a80bc41f1dd93ee620f8fb8a02b15242dd5013804e0fe41c0844b07a60e62808c1b90eb5403634c81a2807700ec806500f837201f2803c075200d403601e8280a0173c142db5009804a0222802c3b9200a109a3b8c7d30ee1401e80090058ffa1dd403d5003877e109a800c3c1084d3ffe0c18eee80e71474214407180e2003c0394ffd8b56078c0cf4ffb8d62131a762c2630c423b143dc4ff9808607cc04e4ff7886212da09ec13d05013fc625386409f4f3e9c20784111d0d1efe13187df0f7d1e4642e87909fbf16b47f84fdd8502010c0f580a09adb12c40a08d6c9fa334dc6ea81111b213aae3b5877590ba1dd2723c38507ed390e72186ab1c8d369e1228eaa903325e44c2871913011f9e40c88410fcd35b607f8ad3802e026a568c69d0e1528be35885b8922b061403e8ef3041121a659b8b1f0e322ce20ccc19907ed214e7798204909307b4140483d8dfe3e42160c245068a0b0241bc1f11d511f3e3e7811b022634b23e7cd3f021e36623d5c8fb123607ec48a45a98c6a16a42b986048f3f0914160478f83e216ac0cf46f58b560682374c42f0c8103b60c28eee80ff03b4204807f1ba514a6424862080ff03b420784091bf603b4204807f1bf90f765178aae85db074c0bd8200850f005c082407f836201fc076840907b637e435885b9106a20ec42d88410f1e1f3c40c8287026605046cb81130dd10a1e0768409082237fc03f8df9080e046414382ed055e0f5e0f885ab1b4d0a1e0768409082237fc1ab8e010dfa0d441aa8c5500fe37e4207840707b2131c28b8511096212bc09585231052209c42a886b10a621a437a8ad3159a1ce43738ad10c8619f2057c82d0f3d01fe07683d7081e10246fd84091bfa06c403f8409080e0f6c70086ad06ae16e441a88371076216c42e88410f1e1ec43e78287026605046cb840918aa0824102810b015d0a1e7e98d6d19b101fe204807e815f058c20883dd07b20bb4178823d050e0cbc07580af0a5101fe1ed8dfd1c0234f40d886ad0b7220f4412877b022a0f7403f43d781da10241eb8dfc8a53098c3d581da87af03b41eb840f081214a46fd4d319f521902294c3db036216e441a885b0f1e104420484071bfe3f4409981411b2e042c37443d787ae1a9c07685290812103c6fd452988021044204852887af03b41eb86a70822103c2048dfb0a5307dc20385291bfd0f5e1fc81b108120f6c1eb8d311abe0eec7754d3187f210246f081b11a611d6e2a3875a9faf20543fe4fd5906e21743fe4f6183a60812076c0ed1ba114a67e881450a511e0642e87809def074c77b4eeb9dd6151c7b04fcf869a1c2a7e4c0c10f0721343c14fab8f1e216c3f04fa9870e16b41fb4f9d8b5e16b432040ed81da37b2210c019033903b621080ed1be61ac46f74f8f8072028c04e4f2383e23f82076c40b01da37c273dc039004a028c0364db18a5a13822d3c24f017903b620680ed08421a9c6d881450b4e1ab46f945a7880207dc2038df51bee14a625285290dfa136c2858679085e11b4226874f06e2099413485a707ee0e1c2b981f10c09169e2d485a70c8136c607684a51fba100420381f11e4503b607683dd07b63eac6f74da7834a00640504d3187b63fdc03e40ed81da369a078c381004e0f4c1cd40ed9bda37cc21086ad01da3f3c2068fd71a7637d47d48fc901e21dca076cda71a6237b47ef83e91f9e101c1ee83d9081a3e3c6b88e7b00fe3f543b981330282216c6d8878f03e203b404e82af003206927c7c4210d5a0fe47e781f7081a3f5c6fa8fa902663e747fd4d319a62369e6f6840b1be134c61fc8fcf07ba0f6c7ef8d311ff239ba698cdf3081a07dc7ef80ab00720fe47e784210d5a37d47c78133028234c47e783db1b4d3e9e73c8e71082639b273cc40d081639e26d3cffd1f4e3bac6d34ffd87b63bac72c4fa787b60f741ec86fd1dd63e9a7fdc3db1dd6377a7c7c4071f1d3fe66b58e4f00fe3fde3bd8825107a3baa7fac01f07ed3fce25881009fe305340d24fef8d3206927f6c6fd0c013fae1c3864095f71ec43e6c85d0f992bde57d82c515ed3fa615183709fcf0a841b94d3187ba20f47ce88251a621dec03f4fe58022040a7f1c43b099110862108dec9fbf045469d4fcf836206bc6b8477d8fa61df27e4c3dd021e01fa7b2c44b09b910862108dd08dd30f741ec8f648843102c6f884210dd13e761ee83d9106a216c3c780ed03e20abc2d581d103411ba63748fdd080e0f747e48cd71f5200e40f8809d014634ec0878f9c88433f3c210481590ba)) (q (ReplayFast.packedGroup 6 0x13728a6c445089a42fa85ec5db0baa1a5485e44498b46168422884490c811e9e3d3883ea2973ffc42a88058ee220128a1d1430751452636284392209428e36884da8fdf1fbc3ff4fbf8b3e18240f4841f1f7e428c2ea4ebd8b6e3af403e514790aa45167ba807ca28715f47774ecd8a9a3b348a0ced7071d44fe2cf8600a27b1994129513b8b56415a89cc38f0fd21fac3d28771226f056489ac00500a541061de9040a2671a643cf513183e20682844c403211144be76b8158a25b02948964eff865e3bfa896c1bf03c2022c04e83e9225700640cf50419da2153c82051298fc60e3a893c5330c81440e2579102a24b12bc25691048f773e143dd47bf8f7e216257fc56515fd448e2a78390a243118c1d7511f8a2e126288ecfd306923e3a88dc3d10c5b106401f83b10c5a0eba88cc03f07060f444125117880204840445115800a417a889c0e11091444622f85710769443e27084dd0cbe1a5432045f5894a117c29383b50bea142a886c69f068e1c22885c0a9039a022a884c5af20d1441e25a84b3220b15442a98640a20716bc1fb48218f22208287fc02907fa029487f510188960f341cc50ff837e022a87ec54f21e543ee29384daa1f30ffc2ea50f78a7e3aea87ac1ab00f61dec3d28ecca1e716642db50e78072439a874c02707020fec81483990aa242c48749068a1e3038406f8280a1df19742ab50ed894a3b7a80fc09b203e0272875c9010b0e264a0f9c1f303ea0a02424c1eb1091050e0a181450501407e1a4901ea1d312d41fb50e7814e3b2a872c18300a9438e25180eaa1c3166443050df8a5a136a846c37d211943760208043050104f609f813ca1b742fc1fb509d8706427286cc0490501435e22d84389da7167c76950d58eee3c0c83e50c1a18201ea868c40321a1434e0cf8013011d43460e3808ea19f3d6c818453d829a14f2866c1dd033d421608b807b0eee3c0c8424f8b883e3e2a865c14b0045432620885650749431e0d590c58a9a430e03e90c19eb60e3a85fc5a3217b168432050a587fe429285dc1ab1ec6420a85cc66504b142de0a6855aa16b19842ec50b38efa1fe2858c5a30b4241a2857cff10c82168c1fb50ad86fa0f2484650ab94fe42a62c28a84a14f0e041fd83f6a14b17542ec86d10c2d417e208905ea1473cec2ff50a1896a0afc08150258792409284fc1c10ba942762cf9022a13712a4255879e9f6306ac7d850999ee601f284bc5a50382067a812c18320c24094029439587f615442a983951fe2138c2e083f6a12b06ac03e509389661902848c3ff0ba2391e36b86c51fe2391c3204eab9d5603b282dc4110aca416a847c133207f042481f4eab9d5601f2846c117087e21aa845c7751f7942260e3808aa10f107c7e94821904213da842c54d2061420e1dd907c9deb3bd4040508183d6063283fc6d10ba141f62a6838ea0f710fc1c650798eaa1d4c349870ea0ef0d1c34f870ea003104480050758a6615c2839c3e307de1752838c59f0c121752837c53f0ba941b60c283c900a640941c6506b879a3a9a834c447089e1902833c77d00f50e9e1d390650719417e2a683bb20bd41963f687e0a0c701ec3bb8f0320c315341e4838ea0bf0e3c2b287e10fda0ea21a1c3430f3d3b6e07b84b3096a3b6c0d1505d87f6154c2ec865f073d416e02983a90fda1da2825d04b20a9416621980b2a0af07c40d25055815a043407550538d460b02828c0cf01a6008a827c44b073141363318452a0973eac8185049802e01aa769c41b1da5411e3318556a08b0f4c1cc504382be030429f843b073d1e4e01f8022801b067c0d08149055e00343c980eea08340941c7503f815a03aa81ec3e301113c2e1fe8f0aa077078c30050398ee6020281bc1d3014140d60a48158a067004c0cf5031887e0e42817c6570a66155a816c7770eda3ffa005cebf093e002c075502b822e0202808c43b0989002e00587b8a00f127c801c0ad01dd40062b283a88f971bac2f146218c421f2c1584fbd822e01ea7d3c4a31f6d3e1e0d9807c9ebb105c1d74f2387de067a784c419008a3e2a783c7dd0d6d3bc620c804501413ac63ba807c9d37061c0c482809cf31064022809a9adb0abc1ebc41f07ad20ce1be88328c5b00e477845a98c5a16a2435c0751eb9218e1e48fbc90c301d47c3485d8cf23a6a42dc409200d21562049002909b1024800475b86fa1d6a425c1b31f3520f61e48f0690630df4808482d883e20f2412c4151e110e361be838c87230df41c8438f86fa0e3a22bc67108ad207e3388eb08cfb19ac33e46f38cda1bca377c66d0ddd1bc633686f081d301dc07440ef80ee03ba1d2c37f07490ea61bf83a881d701dc07543a786fe0e9a03dc07500f5020603a80808fbf1f7c7d3480f883e3c8a404c41d1ad91f7e2048e788f971f7c3e5478d8fbe1e323b3c8550ecd00de42a80368fa7215440447a78fa61e9a3cbc7d30f2d0f8642e83e08f4321743d047f7905a203a3ccc82d0f3114a643185288feb218c43047c390c61f0a3cdc86b0f351f4641287d0801b213400647f3909a20c23f7c84d0fdd1ee642d87b88eaf216c3ab47bd90b6207a310c84b0c410f863fa83e08f771fdc1f047b98fe60f82131c7bd04c51d9e3dd82628eb31ee413140378ece00da006c75900191d5e3ab800c9dd70df41e48eeaa053009c1cd4f818702) (ReplayFast.packedGroup 6 0x1f3426a80a706ee298c533cdd906ae3722531d1fd14c602dc53344d58cbe19843e691f50dae197436686db0caa1352534cf7700f5299e05a8b7c94c729b45314a658706408a26ac4d709aa29941cb839f076e00a428b8dd91bfa350c08a807b0eea1ff42154a658a2e29bc66f8de714ca149c6fe8e0b078e102c21287fd0fc60e341c780b9153a161c54d8a79045a1862532c51714ca299c534838b0a4e37f4705840b084a1ffc3b6858700a929be6ec81151a8629bc1ab80a51b9129be53780b7016a2df45c68377240e08a459f815115e129be6ec81151a8629b4052837694db29b405d8a6e8f9b135426b91f50cc21b5c32f865d0d9a1b6c32a86a70f9a2a645484aab845e3002298c5311d892a9e0228419075d2a965528aa707162aaa855c2a306e92a466f38a911bf92a6624583969523337c24580d915321ffc3b691e9005a00cc6f9841908ea0eba3e6c06100c637646fe8a990ffa1dd43e68a91215604546a150aba4163002548cdd900f62a446a183570152372254cc5170852102c2938e0a95232a448558a7a9523485454c8aab240e053c548521582a2054c1784ff59fea040a909c3cd072d48461e38424a41f27d44f4815313c9483601c806ca41702a430c520982663aa2903c22306ed48162a690c0a4070fe4013839ea4031dd43fe91ff878a109a8feca63152a02e455351fb822a47e60da8080a3ef0fe41cb51f58dae1b3470951f38dba1b6c2aa51f18c9219f28f7c4d10cbe1b7a8f6c50116af0d343864b49880204940474a8b85be0b941698b7495132a2459e8a87058a2a2a59eca8905920b3c59e4b3b815a47440774a8995122cec16d8b44968747b45ab8b43058a2d228f6d1ed168a0b4459e51ed85960b7459d47db8f5a1f6a8f5cf7b084947a61e38050a3cf0f141e58c18a3cb060459251e38f2a20028f0c7750ffa109a8efc547078a0e3a8eec60719f93b5e76b815ea3b701940c751d7849e02043bd87a523ad476612791d78302057a8eac6790ce6124a8e9c247029a3fc22c9c75d0b25218e1be8862a3a31e543bc8080a39f199c12b51cd819e008a8e5c349068a3f328e4c7f510d9471e2268ff0a38b13ac40f51c39ed2209a8e0d1c12386340c1dd8d0ca3870f241e18e4ea3830f141df83cb1a0146d67bd8426a317462c2134c01980246d28dfc7c110bd3d8e7b1838ca37b102421351bb8cee19d42fd51b987ea0f9c0478013034546de08780809c970f1c7254bd1878a151c5e84c01a36e2cc42c48c00a36f162c2c28b24a36b2c3c5e8858717b90eae23383ab093146b61c191aca367166420687b8a36304cc22a84faa35f06cc2dc51ad808a20928d5c111093e03aa8d4c1171f7a469e77384c4a34b1ff43f1907a89cb11b41d744df89be0f9c27251a387ea03ec0d242bd857a0afc38440d381a6032c03551a180d601b40b58ec8a33f01ac036816b21e1442e012910aa33b04940e4808c9f273e4c040519b804e0f3c3165055893e41528ccc1c7232f16940d15195871a1f9c26251939eea10a28c8c3e907ce0adc8c7c103231b00740d1518b9ef60e328c4c11100f5461e035806d01963a6a81ec025207a3e3a8c2c2b70205442e201910a8bb7107c7c745d38ba60fa42ed51838bde46060ba857082e3008c7cb817105011a5e06280dc8d2b1a5434b83f6a2ff0cdc378517d87020fe41fb4ebd8a923af2395c6930e561b7a8bdc68f1ed545e619d879ea2ef193c26086b6a2eb0c241ba5173808a106404e51718d121bc28b7cde322db1aac6f351618e520d2c2f98f12a2931c5c87fc32d06b52f662f6870c97a70cac1ad4bcf8bd61c22588c31704a90b0607a82c0961b2f3c5888b0d0af22c2a5e7cbd30b0e16045e74bd397b215f45e9508b8656407639082910cfa3cd679a835a9c973fe47758f0319ff0f6c3ff842699fb167c2eb4ce58d261c2a63ec4a508360fda1cacc7d072a339260bcff10d8a136a1caccf707aa374c1ca8c17034e06fc8a38cba982f33e460a9165197530568458854872b0f541ca90ff19750e5667b8dd3072a069c8a343959ba60f542258c1519ee305c1db8e1719fa169442a87fd0ff61dd43f6807b020e0e5467f90c908aa07840cf801d0026053480e905d1fe245242714e1790aa31fe3fe8775201d31f61ea83b71ba6458470b8c7d1c9231fc87f8d5698ff3ef43bd87751f0a1ff48b681a70382392c2a48c7ea2db3ef48b78e4b0b4a1dd43fe81e1033e052c0a6857322da182420f85fea2df060c0dc854922d33aec03e80051ee5422e84587fc98fb0f5487f8c7d1aad45960528efc98fb0edc6e98c7d034e070403e8e4b0ef61dd42a48f850ffa31fe21383db0b6d31f61ea8c7d18fe0edc6e9818322ca45a4029876b0eea01ec03e81070372392c1ca916d9c9a45ae2068426872b16941c08394a2d3060c63e8c7f070200140f091691c9616940cf8013029a41747f88edf080e109a8b4c1b922cf152475d516583061ff43ff87750f421db403d807d00a601540dc80051c9616940f0819f0026407429f80b502b5458e28c8422a2c3452c6e9439583c618248388ffd0342175c1ca814b0da2106c79d8f210bf9457e019915b200145762c7875d0fe1456e3f687fb109945661a6870ea2af147c21151558a5a428a8a9c7b9106a16e22f8c3ef0be2142c1a68708a2a30fd42ea514f8956))) (q (q (ReplayFast.packedGroup 6 0x1e940ae52999ef645aa94bc3ff0dba4a562d285d6a5270f148b55291893a13da2efc49d0a32177c5db8f5909f14a3e3328554904b0e0c41251298ffa1534894528d83c62e4a74ec5331d394a1e120823b1f7a10fc943528ba19e3ef2944c51f0851057611f823b02b94a1e08b8fc99f921dda942d203084d21ae1be886a8a2700a42895283879e40a2940c4a922090f0620483c116a143ee25290faa4ff12ac09184e2a3d710348f59082a4fb06f415a81df033949ee2d282b5034149e624e91a8a4ef3d6c8155275a1e201ba939c565106549c62b28a52a07b15945fe4b7780720094044903d07c62dda937c12b1e1549b6010819ea4d710541fb5269884a499e3fe87e31dc5458e2059162a1f3169487c5265893a131a931c76510be1ada7f5c3851fd549860d9875aa4bf02947dc525d879628d292dc17f1d9d49660228b4aa2130e041fb8fa92211495e1bf849d081e1ee292ac5010e15494e3ff884ca4a312742644a6f898a102c7728a6ea49f16940cf524d804e0f3c1cc510187f2440259fc401167d414e07d9052a25f44bc1c7524b834e067a924c02908960b3a923c3bf200149161e19000a48700e40538fb8a48306ac04046038b521e7a2fec60307de17f291fc55b07f6155a91ec70d1e420d041904fd18d1a1ada3e7c7cf1fa148ee27685a6a473199c12a52378b661ad291ac29723e136ce322867c8fbb0a4432282cb0d1a0d6c3ee86b484a71984129464b821236ca26ac64b09a948ce1a5870ca4631c5c917c6890de548b633e86b724571fd442852299d72057280ec64520394746361874e9c33127c8e88e18a44f14fc21d83908d1f1a3c379522585361e2a7bad1bd1eea0202911c0ad0181488614f865b04a5487e3338f2aa43b183436985d6a4371b742eb52199116008a8cfc349233d485e32b8684a42b0c341bb520ba28a10a2901c7fd0eea42528fec13320a947d60f885daa3d3070c5a451df895646128d3c3b508d60ec28bcc6db0c813eb625581231f59455e0bf81ab041145560228022a2a3118c2b68280a29f070c04751438796109a896c3f30c0944760559172a1b30a7412850a38b5618122f4c045100617a442183df0bc52a6622f8a989faf3f5c2634b8587e6008a0dfc1bf1709419e00c85590761416e2088b50a08b00fc1d850238a6615ba7fac19d1fcf00740814ecf878221344028ece9eef00b404e4f5f80660f0c82d4ee7893e3eda762c40102424022734c29b04a1386608880ea98033b9c0404bc3883a026a5ddd1931f7917a620c88030ff6210c3de84f909ea04cc22a80a1076a074c2b085e8976f14642058428976b10342058e6897670f9c8a84bb1804e0e725d5c6b10b323e4a5d0c40d20f63dec8ab4b9d883e01142b483b097331ff43fd87ff0fc61fb43b69143071d2e5e206842897270adc0d042bb896a0aec7fa4b8d8b3e0ffc63e8ad107ed2e261e291b523bd2e1605281e1170a022c00780131e4602725c2c1e107c60fa4819912c9703100c0e7808c96ff00941fe904496fb0f1c1c64b7b9f1e2dde88e919e96ab0ffc1fa85bf09c52d4601983a8969f15442a98ff109b52d3677d8396903b131c833881c96970e0c1e68824968f3d7c03d4af18da6174a56ed1a701012a962528a6787fe455240fc3ff2145169e064881e89ab0a2c33e4047808e4362167c3fd0731014602891f50dae1b6c53386cd0db6014416786550cba197c36b866123ea135456e8af106ee169c5528063015610045a384dd094a2d2c5bf8bb101762aa25a5ce0b0a3a37f25a3c401099e020c5a78b5512362d4c38c86150bd62d62552c3770b4e0ddc5bd8bab169602ec55245a78b4e2d160d48dd8967f04848a745a79c32169c54ec061054e2d0413d81928b4f093c2d38b80859f197432f86d700a22b745788a9d0db61b5c6ec865f0db6197436b805123ea2b745788b3f03520b3a5a0c061054e038a59fca9d06ae376254ec3c51c650b3e36d86cd0cba197c36b805115ba2bc4167840106ee074454e42cf876e135432f865509321b6c366865d0dae014456e8af106ee0b3c54e8aa59d2e2a9254ecb4d07162d42167c6db0d9a197432f86d723ea13540288add15e2041c26e84a50956197c32e8377153a0b3c6ec4af18dae379a56ec3f914f2480c0554adb80f62b6620491e080a31b5c02880a719bd014636b80511bf9169e0a88aee80a32b6c56c84d50dae197c32a8add23f61ddc3ba876d0f061ff402880d90926109c20584091c16117c6f9405195ba045402880030b4d2b760528d4295b71b5c36d8dd895b3197432f86d7076e47dc6f383c51bf92a765db838b17612a6e08a8dd89533129420a850a952308a47f34a7980520e7a169c85d09210b3e33086550c4a29e416782d3170a0d5c16f8b931b92089c5a042d3a40e45e45a082d316ed0b3e16d82cf05ca2a449039179168d2a465ce90531e422b6c5e184ef1c1529e6330865f0cba1894392871914f20b3c1728a9106ee2a645d98bbb17420e2c8298baf15ba11e45da84ed1c152a667908f4317362e5c2f6857917312a465488a991e422e6c1138b4495332f041138b58952342ac8bc822f06822e9a53cca7906ee42ac1178341172929e65c48ce51e420d345ba8ad901ce3672537c801084929b610b819e8f9b0cfc0a3826b06e913568fa86610dae197c36686db09ae) (ReplayFast.packedGroup 6 0x102c7028e0b0a2e147c709845f0dfa143c09981411f563672987c401084e102c2fa8e0aa61b011420c930b88be0ed42b08862847f107c0f8880f047e0282984d13502ad4c1e12781568beb0e0c2fa53058d9a136a904c02d24114c0e67f8cdea10f01dc84353018a32337297fc04508be0ed297ec1b10d624bee2cc85b88beb17d463e52ed881a2e22851c7fd0fc641825cccb991099402e20f86750cee3a260f890a297fb402c6e18bfd25da402c69e4bfda01635ec65180a3004a446c8fa8e891cde0e241bd8613030215342b28bfd032a2c92843c49f2365402e805908725db47d4051838906f64bb297cc33f061a0dc2976c6130a8e293a974c54f25d14b9e245848509b50a6e14d831304a1421e80592ed16ee028c83e87e11e063afc3f687ff1b9237cc204842325ce382c28c8e050802402408381211b3a128c05680eb026613b484390c91c214b9e6f9841d1f1e1534973856503e238427e2c4271f8a080a805d00b25da3dec6b85083807220da7bdc8551ef6420a97bc275028d4bd60658280a0174bb480592ef1a954bce0a08d40a5e302741f583ef083a008c0d28099259f033c96752ef88122e22976c03907064bac05180251f2e446a975cd431a6a402e5bb8cff9dc6153c0d68f0319fe402a974c59920154b9e0c08832a5cb141c3a752e3828a4b860fa8ef0a5bf4b7c778833f069a1d3a96fc34b067a1d3a5bbcb7725be4a8c9708c21077a325a970c3c707723072951c41925454b7e5bb86770cf20edc01c83b325bb0f141dd8c96945f06c45174ad3883a05045698104a5b709ec0c652cb878a4b2a5bbcb77078a314a96cc3bb19294b5e28a84750a21454e2cc9152a1a7100409281c321a546468c885baa5ab002406040858962050420e81f10142027c00b801b01fe02143f25191a5aa08227f2c1c3056e047c8c891b91fca023a96acf710f614b4e3e18758a5a31bb45e051c78a5a471a30fc0770c3d4b262a781ad0b6d2dde1db92c907d6106420e83c525964b3405180251cf62ddc01c806b054e46840c6809904f609d40a5814701e6008a964d2d107924b22968c3c5076e2dec69e52cf868a03e40a352cd87760f2468652cb877635aa5bdc039014600945bd51c789c2471c26f52c9878a3362963c3ed07c6138c23e84e0a58b042408b8d98a587046c6fc428782820a1c7544d0f9a2a147468752af87060f5444252ad87ce0fd42eb501f8086407a951c6770cf201141da4b5587fe174c5aa85d8a53b045c08a8dd4a32b10fc8ca529b81023d6c1c64faba0f63eac82a4e91881a102c7485277881a102468951458812102c68750af83961b742e9509fa4ee41ea849d145084d3f26671851f19b53ab62d2909e9b6b10342048df4993b1404283849298d7146428f8e0e8c5b19dc1da41e7814e45cc0f38e790832490c01c81890c5a017c1d883af0c660354756462d8312029c8b981e703ca39e420c8383248600e47cb862d1c320ed433b8559193931660e5921a98a30ffc8574c3f87fe17441fa84da98770f8c9574c31881a108a3abc60d083a07a42cf8fec8c3f128c3dc461d893e12746da43438b4a07840d042ef8b4a07845c942eb84860914191425f849209140814037a55a00da12ec3b9237900de01b81c1187509062d285d0847f04cc37584f882bb12d48494037806e057461d853f253503be0d18343033d00de62c929d18a212e40ae825f0482187c12e861d047a08fc11d85b106fa01d461d8c6b187e06bc03e877b0ee61dd43e88ebf0eae1ff461892a301de0bac17783d906ae1acc213900510ca0f1c01b4c6b82ba30ec11e823b095630fc0d7807d0ef61f4408a8fc905d610ec1ab8a6718d54ae63ba92b8a5830e3495fcf7b08554a7662c83ff25394af62d285d8a5770f9c943c3f50bb131669438c58904b0edc41252b98ffa2eda95bd293256b1ff43ba91faa567464c03d52b188ba1902953c41d01414a5e1f183ef0bb148f631286350ab547361508eaca283033c21c5019888a138a70cc67901aa0a02653c6d319c905760ae8c0d18a20f1c0c1854d047e08ec6534cad8b4a42dc0d14ca7a282056a074c10901d132862099018993b00e474d805f2399324e32e855a82bb32748738407083205742a68c9282bb05746e94c93a52e324a64ed23d0c1a182464e86dd07fe029c873840707da0fbc20c841d0bb214fc6498ca7252e32b465083bb0dda430408384e109c6386423e8a3a994f329c94bc85507724a9a91ed297193b4a1c64e4cb5871e3dec8b14c9da48632d49528c9c8bbf0f6c2ef4bab83762eaa76dc3f51db5002e03b800a9c333d0c91e4b3d822238623eec7210fb92a2e5458b3c9677042459d508b8c8a422a8afc3cb22bd3af60dc8ebca223105488845f5882a17d27cac0751f2946de0dd91b6a2eb0a648ba527b838a49ea855c33f215548c619692308d1f0ccc347519d880246728bdc33322f5435e25690d6a00f0434803500ba0160e3a7e0c41d1f81487e184921e859f00a41674a7987fa29e229ec5ad0a79473e14e91ce9623198458852af87de175a956c54d2535324e64983c525574a9c213521b87fe486a954c3bb20014a9e7bd838e82bb15340da815d00f94a961e2912922d54a8e0878c3ea54310541c190ec9f93090411d8fc900f54a7e36e927ea53b169436e85d8a53742540d5815d8ef6)) (q (ReplayFast.packedGroup 6 0x42ae0f0909699270e1c1f283f30bae324c2ea4b5ba1ce43540bd805f22161064965924316b635f46b590738a9a49ca5adcb5b00be442c20c92cb083a101c30690aa96b72d6c0d3838920e630ec32e855b0a6e28da86ac1e100be442c20c841d16b6069c05382350c1a4b2c69e8407215744a47914b5b96b6439a1c8cf0307212d6e5ad910b00be10649654c818a3235025add0e716b6442c02f9243083210746a28d3d1a8234fc28c91eb1a752d6e1c481e12486425c2ac8b5b0072029c04c81c10686004c0a490e7083a169486a82ef01ea4b1c64086d1046242ac03450d5868a051c065806902f644bc29f937f252e1b143cf4f47881a102c6c44f239a8e4d746a04ed7a0fa153476b4c8182f64cd25afc6291e8d2d5636e83ff16bd0e363ba87e300f60e3c1c6810716a92d7e93f847d22291f8609489e6846f03541da41899086178a09ec1cb0c1a08da069c0cb028d017e0538039273e20c40f090e707de107404c805f034e28dc009814b01a606240bd8841248607840d381a1055e04cc09e854d20fa1f8475f80e91b2a49cc6cf413d834e4d9409e8b9316bd03a605680e881a7069c0d0834526ca08d411880690546032c0a38281172642ac30681b51901017e0f08039014e034c9cf8f2302f6017c978814926693c8e87383ef03c2029c9cf883100723c8c0348013212e4e6454d90d49e47034c0f090e70072029c04c841d273e20c403c848500ba122c978801d1e4604fc19f8231038206f4093909f20423812791c0cb028e43541f681070206408415b929c946f439c0f08f2281a707840539173273e0e2492180d3274206540538039013a0fbc9b2939d0c4618bc339855b146628dc2bc8a3096bf06d46214b5b814e00e404e83ef03824d949ce8b5d0c4618bc339855b16be15e45ad53a181a600e4053806d0026425a88ac6dd2071034e01c80a7013a10741f7809922e64e7c4189243274205ec88a81a7033e0684009834501a6051c5c980f5153627ba88ace111be6445499a50d5a1aa02029d0c039014e027420e83ef01324e7c418807100da032c0099399034a2a6c1a2814701ea27ba9cfc1e107760f1405391731bd94e7601c80a7013207041a1924f068a004c8c351798d9245e29cdc1091b294e660de819ea72f170426d53958956049a819c5a52065349e9498d26a72715849bb5391888a10e29c7c24b02b54e361c7838d16ab14fc21d8b54a7171b442968c3e809b055c001804d01794e2608a8cd2a70f05249274ff5856e3fd2806d00d01dd2bc60e58af0a70b0fd42715383844208540cf538183be49ea95fd2bf071d4dfe36e83ff0bb13d5e7ab8cdaa6fb1b745aa537b868218029bcc41d0282026a9bbc5ab1dd9477e09191de9fcf0adc5c9819d07ea3f9a99bc243266d4dd630593738dfa3f860f18fe0a6e33ff400c8ea8a6df0784778536d9ed21bca9b5c36d046508de1b68236a6d3032c071536790624b361e292cca5b30f1496c4d1587920eec68a5365848a091c0d25363a6524d86421935f900645aa9aec51d0845433e867902aa6b71aac97d5359837a3ff29abc3c910614d5601f83b2a6a7197436f5351822a374a9a7c6750bf933ee24e8cfaa69b16649a5c6ad022a3e4a9a4c54f0d5a16ea9a3c6730cea1d4a8a8c4170eaa1d4434186ff008e0ebc8a883b0a68b16647755343878a20c2999c43b23152eae08d8baaa66305240d2514181aa45027e7c38314ca180463e84a91f9d43f626d8f4f889a3d3a81cc4ab02461382690c43f1a4132669518c989eff10348494e718212187c81c4d1b82d63dfa143c4b1050d03e607c80b296ef2ddc9998dc296ef39c4998933316ee01e4055934303663e1c3bd8f8521fa2ddc99993311ce201e405593431f0e1ddc7818ff91a353c260558f089a3701147c58d1aa68734640d58ef79dee45ca9a0c1170d563e4a99fc1851ebd4cf6879883f0efa3e1a998d3331bfa151c5bb8e7107a2106401c83b10ac206040d98f871f421dec7c287b50f4a1d74967c5bb0412057c2c6832905ba4072861d2cf03493f7e9678fde9ce34ccc5bb93311bda06cc2a383bb218516761dd8e708943167425087b8a67705d42ba5331a66639bc1dd9330a6670f14999455d8cba15728e1c6f323861482994c40d2651368e0848da2a673480c8b5533785320a0299ac54d225d3a4e2058e92a6672ddc99888311b914806900807ca663431c5bb532fa40646f2996c1a715b32b6403e532b82522a32825c49f2095187e209861ea65316642f2481b903616ea993cee51002458a992c45502664a42991c40d1a49180e6d38602a4cf499c8b1531383624c4a990c5650b1d4c7e28f842aa63b102c98dd129084d4c663968f12a62f0c940cb831ea6233f542dd530b867a0dca851c673092d2ff628c840b26152dde5bb8bfd21464c446e153138d6216ea988ccd9226a37f23afc3571c011d663af8758a5d7166420887b887c3166420883e0a26b3b8c2a781ad02fe1fac8978771226935b60998d6ca4a70d0438650a397fa2ddc97590a324a64c442068dcaa6232e24988530ba34a108a929d3112146494c9878dc6a4a74c4c20f93112146494c022930aa4a737047718f0324a54c56933842aa627428c66853119b92428e67f90a2a61f102c5c453038216400a851d303214645ac7088f7b1be60114213842b261e) (q (ReplayFast.packedGroup 6 0x47623c9ca05188209cc9c8835718da4cd461181af250202043ba87fd0eee3c0c3c9916b211a3d8c1c78c6718b610ec29f860727151e4e1e383b90f26303a502c00f188209cc0fb827104ca090c9ca8c5f188a2d6c607818b02fe093c5024c5f988209cc0fb826f04ca0dc499a8c23035e4a049ca89ed001e02043ba87fd024e4de462f840b23fd4e5699a827303ee02ac0138c45048e09142d281a503e24a946335391a66a308c1398c41035e4a04040877b0f6a091c12285a51ec206929c4c40920094d7e0fb8b76a66b466413981f7266a2ddc6225199848e09148cc5335a5ce4cd401c8c0ea66b4b9c139817f1d9e0114625532187be1322973c38100523e5a963c1b925530f2c84947938f26312a94cc7771e0630f61e2907c84e730f413991f7837e308a139c05f181e09cc62283c7048e20c42c84273837e017c6078c2304e60114625928110b509ce611805f181e4a0403d87770eda09cc7ff8c4a84e7308c02f8c0f08320f345a583b1079609ca2c8d0ab18c509ce62f840b0ac20f34607928100f61dec3ae827304ca038c53485170a32316c22591f7093214fc33d81830b214a0608381170212316c8de8c32a4e70ffc84e5245848e42aa921c3cb14d148a60f4841f0b3e18242ff4793848e09241c1879295a712c456951f980722d6a557caaf05a22a828f5c6511fa127b6122824313d627a416289eca3c7073c7c451bd8956097a175c1250dba073c1754cfba0a63bc267cccfb19f1461e0008007236545761e38830a25f14fc21d839ca2530834778511582824dba885ce7904363bc2873c3cd20ce2b6a86ac4e108d2138a832c5390ae1417e332864081d307840de80e89e471174791505b86ce41e2816c1b91efd06260c487f09feb0fb42714f5fa1e63e149af4195837e0652791c0b1272135c63c8900698630504050439187221dda52bc60d186106560ca83891ae2295a737c52d0da20ffc61f914d0ba135c695281949ab3129c9404c318da2174a608c7ed181b00cc9224421883a05042104adb83c206f415b819c832b2f246ac819500be0efc65b8cdb022e2b6a22bc5a5214d065602f8cb7097235c46ac819507f6104402f844b077e115c0e586dd24fe43ec6668cdd0212128c60687fd0f22400c1578342981b30c49ae851719c6136c30692ac88af3034608938908ae334a2a5c41d21d9150e9ca84de832b017c65b805f032a337a22bc24f036a01d4208837f23f21dcc3bb87ed0f0640048648005000600d421180c10a86152c2168443100e3c543b284a108ad10860f081bd056e10840504d719922457c52b4c9180be335252bcc9114ae356602f8cd89923017c5e48d0285df072c1774bd7a2ba2d425e4c1831ebd2d7601992a920ca3fe252bc03320bd29362b283c3030615248ae905a946706e4816807c874b0adc09840e98956048c7fa40a78cc2096202fd24301d231a407492a3189e0e9402f80a701d20efc2b2867707a628ca1d2cc5701d1017e074805f074a435464543a581d2017c9518c830cea18bc3118677014e156c2b28a4d14ae294c2a486ed1bce183464840e980be00e492180e9074a2d6c6464ab3837e3512410c4a3104240fa1d2cab3014e00e401381e125e205341e983a49567490c02f8de901d303a401c8ab316b70e040138f969567017c622434383820d0a3d1c10f23f10e9687383e303c20e6c1cc939d208d06560dc8b5a81d306fc07483a500be029c0ca81e122e635646ae419581d20e9402f8039014e490c1d087a30aca0efc0f0809d07c6107469c802707a6404c036806b073234fc0ca848119022f223d1c05f1abe2d746bd40e9874a017c05380e903c245cc6ef8e6f1be504f63fe916a81d31e8c0da81a7074a017c01c80a724860e84208856517ae0efc0f0809d01320fbc20e813301d2009c1e99013230e01b409f819502524b1455940e99bca379c6e78b93034204f46c982af1bd603a48f1935c97af0e9402f81e11bc20f4c9ce8dfc96bb078473747a397ae029c3d1919b074a07845ae8d599cde35c25aecd590f4600e4053919b004e490c1df856507a601b40ca8b5c9cdf0f4c9ce4bd7814e1e8c8cd802700723c8c0f0809d013210740998df11f4e39bc6ca4b5d97ae08845ae4f2396b6356669e8039014e1e8c0f080990266027420e80271bf60f4c8c3813f1f4e365a3d1c0a710821e8c02f8d388f471e8c02f8b5b1bbd1e8e02f8de0874b0e943d181a7014e009c01c90e703c20fbc04c81a1068a3562737c13f1ab30f4c8c34b5b877e3dfa3f7d1bd0fde400241cc3bf26411e8e2a483a516b605ec01385990072029c0f085b710721e8c0ac814925e12d6e0138039014e0f4c03643a580be0e940dc8d38874b029c420805f1bc243541d284e98a9243ca1d2c40d106a3e143f688031bca34e46ef807506fe0efc8d98c310aca13a41d24a37922e054c49147f38c6e1b82211c115049e48a4040436d9faa43ca118c58f0fe61ffa02fc1bf00bd079e1e283bb1cdd017e921805f1a8a2d6c02f823102f6079c965836d1af635ac2a7927286db017c11881e725962d6c6a18235a5323b8a118c0a70462017c42092ca8463435402f8d3d16b6017c01c80a724863d1c6a18ee325d23c0c87381e1034e06dc3ff83e307da08d41188a3708463c8c39f801319020db4036806925ce356286ac41d21cd) (ReplayFast.packedGroup 6 0x2c320b8c27504fa05c2a07c3e507e617620b8c17101394a1e1fd839ea3874a5c1f392870a2105a686c830702d605a4179819c958f0f1c8494abd8e920de255ccac7157212ec55e512d8d1213bc19c91c285670cc41594ac589de0ce49174ac1919e008a542c8c700452a065408a8515892a065608a7f0af22a02560c5810b0e2b02854c3eb22593fd601c80988d1f3da43474f39852a47c2522ca451e7216248544f39958a162c53f4bf1803a069250aca151442161450e4be98a32370a5f1c57316192ad625584da956327cc4f184ef13f9292679c868e948b2ad45584a3d87c63fd2501ca03097a12fc5f44a0397c613045f84a01820e28f452443e787c60f9c28849ff9402291450184eb13fd291627684ef1489503619f8146970b07740a58b850349502e3a28846a70b065466b4a4b9a8a065469d4a4387d24e122d3c4f30b4d28065258a4309e628029aad355075e105c2ac54098ce619d43a54e43a812390c6ec54098d5e1ab4733540787021552a02c3812807170c2aa54018cea0d0499b53ff870615ca2e2c33d0cee05d499b43938b8a0e4c20253fd853a038a978cf8101c52ffe03180e2965b4bc44eb4b279062376255aca7b0b0e2ad2586cac916192c8e2a38d6095932b242bd85890b0a2cb2564cac90afe160c5934ac99646162c5ff4a85959215f454253fb87e600840d252f18b0e243262ec4c1097e266a021c14b00864bc251ec4c1097e28f2621cc2518ba046c62149f1949227cc25d89f0949327ec51f84bd14914fe60218098a7eb11e41d8846682db05b49fa47a98f861ea23acc0a323351a463488758a487146492153978dee203a5bec43f16f9406e0148401203511262008449272e29e2887cfa9221d4bbe01280a3011517f679085fc9aaf374c9fc8d5723fe35526abcdd327f24bbc72088311aad4fe61df83c51c814fde0f186f48327019c153821503254fd60b48022a6131a6c3834edd883e3b728dac6d109bd2df61e391b516f91ece3d887b30f421db498453f38b4a06829f8c6a301dd3c3e3128f0ea7df18ec31a84b6a7db0e249f353eb81964fa62808146a7cf15242a68de6a1b70e0489290daa7cb44945d95005881240129f1c59f0836429a93cc5ab24f14f86051911aa48f1fb48c39246a7bf4ae47de5243822e490a9eec1c302554eb61b68b96a00b01d480253ab889a43ea9d4c01d020946fe038806d007a43c276bc24f1dad2dd634686b5237e3daa35ec16b27511ae635c861b0d790d861988f1686bb0d8412d835c85ab0b9c16a8b7496f30b1c17082d916f13c369d68f0d27562f023f8c0a32011164e2c987f0a7b7009c1e7803f00dd4eb637593aca3d70b448f553d9851e2f4a88dc2492235324e1c08c92a6e307c49b853d785864a723eec3270fb92a2e1528a8aa503100c9404f2389663c8a8cdd1f923352bc63068af0a51b16ac9464c538316314a651c18b1945003603b800c9f7701dc7dd45e9882617a2887c3f5221d4f5634d83f6a7a71bdc2fd53d18796458a9e7c4750a294bae1bf92eaa79b07c40a09058a7970ee456c53c9a406215298dc3c526354f1e1e2854d257d4f160528b76a7870f2c8ff53c1878e4232949c7750ffa4a4a7dfcfb9008a3efa9dcc41f27711eee2cc87bb21e54efe31d8556a77b06b40ac51af8b3246ba9ddc44707314ee67c585ab03e2006400d83f7013e414c7e653b78bde3bea946c1bd25194ed601383d300d54126008904895bb10fc08b8adc9dd3045c774902a8bcb15942cc84110bc94ece18682f703454ec62f9834b0e114ebe00c801300d94eb678693ad27571c6c9d553ad8e262efa9d5c721180d4ea61a48e18a6170844150930a87230e440405081842a42022fbc5f702ea4192762c0a31d8936c63688db0a27b44f42e853a78a3212742628ee510022eda9d2c45d096d4e8e2338492a74314fc53c539f88ba0eba9cec44b1cde154c2a88ff114cd16b601390290732198c2d65395883618142ff86fd0c313fce0988ff2a4d712c41c1926aa723073c5a4538b80724de29b9c5a50b5b16b42ab5365876e492299acb4b001e4402953c1410a214a6620d9372a503073c36991dca0b300e49534aa182e614ec2b94a8b8e8a3d42544c1ab036a3852272ca891516139454982c71529139616c82cd154103ce24184e4819f033c0799058973300cc20483c7173149e61c083f918f9481604e8349013510de1ff86d123b9034621b80d10165456e0c58c848783456c1e051ff83723af41ed9092a32f011420c83b09fdb106c7f65155849e2bd2124c24704920e0c8aa4fd98b3e0ffc63e4f63a5324252646c115240931b602f8b76809b00140264c5f87963b82625c5a526c9303e1278ae2968f04245a3903e909b146493c4793848e09140d381e10339062e3c9818b18c509ce22584da831709cc0c590950eea1ff46368c4b109a303a625cc5f266a09cc0fb8c6d015645cc6254c6d988a062c13981f70f262ddc8fc8c8d18cf166475e4c5f84e6062c62dc1d31f41062e13981f70f262ddc99a827104ca309c62291f90156302c0c5817f0c262832622c247048a44ea620c8510cf9308e20f8ea91fb2027a3c9c793140b07144f6c247048a465a3c9cc4104e64cd461181af250202043c98c45140a1dec3d281f704de09941b88c5b089604c44f691f90155316e1fd839f0a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x89c10791730316288464a46338b62080402f8869188a183c3198a1d037e479c2cc8a2510623bac6054a259efe309a50ec20100be28746424633988a2894514820122ca017c4348633181629346144633988a18cc100805f10d228e451f8c1b14830f2c7bf4a3f877e3b0251cc869076e3dfa514c63314452896622863314423254511c3cd232d2886100805f183e29344344a1d90d208043068c1f268a328a434cc45031632a2174cb0310d21c5c390872317f50806100827104ca0632100ca130302284c0c58c450c2631146548a1d0c6646645028c4b13da374c0e985c90b8e28841008a2305d20edc56491970e8a2bfc64a42e98f621f8c17491f920fa3212174c7b10eea30ac60f808105d21eca511cb0516522cbc3a28579166d2886122824315ee091412182cb05ba2bb250ecc450c2a062c6578c7304de09941228243140a27b41b98dd30b920d5c5778af905a22c1250cc89b142b1c6c44b4a13831631ca508c57f138d283e63691f91909280e283834d01aa1c2c31b846693ff0cd406287b693f7154c86d49f98a3e37824fac5ff0e1127be01e806c93cf371c5f48dc48d1f0e041c3855a8b8b0e141c083e509c2114a2a0c6a51fd5061e13a818706f11306521921a865f0cf410b8378853b0cf410c837882e30cbc158403b80760a743c5410186821cc41bc40fd93ea34e2043d2c51e4e34fa02ecd2f021a358201dd1cf0075015e2a48e66807703f486c8309060e171414e80e3010e00ec2a0805d00ae017c4fc40fd8076436418483070b8a0a74071854100ba4bc44f78a1d010e2c8a02ec5c521b20c24183830b13ce0a7407189ef21b20c2418580fd067e017c02e85b3098227ea02ec05d0b8a0a7407190d906120c1c04392f10a820c2c08040fd80ba0a742e280e321b20c24183808725e227bc2a0830b13fe03f40fb81710203040469c41718b661aac0b884c1957a2f9c2608ac282e30d946a340fd853a436402e85410b8a038c0b88309060e021c69a82570c460d8c1848307010e0bcc121868f1d36004407e8f27148927e64f18d4e93df17142a0805721b20c1c184829d01c6350c043c025010d171614e8b4100ba436418382f304ae196c4f785c5161927be0ce86f50ab22c323adc43f151d18be9158fd08a83017401d805721b20c1c184829d02e218bc2a08b4125e227bc522875b13eb045c6f149ef955601e44f58de68eb71d6c2a38b670b162b9a4f5cc6d0155150602e81710c5e150486c8309168229122a0c03b00ae045c2a081b316822aac501462fa1b20c24317817100ba045c4f789f50b0a27e24f3ca2313ce130450b468f84860d8c12b86231d3646fa317c17100ba43641838a150372150601d80571c0905c614e865b04ad0176247805d00be4ff202ec29d17fe4364161830b05e60c1c2458479061205c42a094010c5e283c01d805700ba021c4f1462f9432288c5098a1b13d618bc512885f09d61a3a2a0d0d906160c242458171141e11e401d8057060e0bcc161829d04ea01741bc80870e22278c50e8a191446284c50b862f0ce210b4326823d0d1a219493187d30a82110a507d0d9061600ec02b8309053a283c02580e2941f2ddc507405d853a01740714a0f8916283c5088ce71c3e018c0b84a11876e29e47c08cb923fe33c2507ca0f1f0233aa507ce231c3e15244fd4a03837238e24ffc309061605c24fdca03157127ae38f871516dd278e0d581ad1b0518be5118a13144219147e84101947e29441c58a3880774364183810109020c2c1848a4305e6463401d862300b30a7412b403ba1b20c1c080848106160c2452182f3053a14b401d862f06f100ee86c829d02020c2c184848127fa122c521830705e6090c1b1933700763a6c4f180591709278e9d781a28c5f0cf40d04101a1b20c2418591cf09bd015e86c830706120c2c95d805726fa0ffc24084e080af4364184830727fa05a4080805682d300947c44101853a436418582f306120c1c0b492bb02020cfc51440579422090c14e90d906160bcc184830702d2500495d92970586283c4ff805713c62ac44fd89eb13ea279c4fe89f30d1a0cc43268715246e47243794057a1b20c2c183816928022844121829d252e4aec9fe8a0f00c2015c0318a2b067a171499b83b10c5e19cc5f149ff84860a7486c830b060e4a5c95d816928024ff45088a0f0ba6502c4ff806100c62c342e28a2a93ff4364185830702d250045088243053a4a5c95d89ff141f0cfc70c850b028d27fe86c830b060e05a4a008a11238627fc507933693ff19e44ff8c2f1966044461c4a2b80ae0282508d0d906160c1c2e9874902d2500495d9297142205a414e8a29a66e188c12b4a11867e4f3c2974a0f867a49ea503c219212d05a686c830b060e05a42e982f304324fca4f8c27d203d05a68e790d906160c1c2e9829d04ea05a41bc830901c60164031827d048600ec3a28abd25760bcc24889f101a2040404893f29403102c98d49f1a81e432a0b4c29d02d2038a0b8ca0113e105a68e790d9060e0c2413a829d04fa090c01d830b0ba6502c55e8169281e4a5c2d882f305860de47b68711013a1714a08817104ae18a432180b301ca2dd45008a070d72295452f8581141d281e432885f1e661f04503917b14c2284479c8a40940f28ac5038f3914512dd64fd89eb13fa0ccc5ba541180ba) (ReplayFast.packedGroup 6 0xbd41868ec706f209ac28485cb0e1614141528d950bd636664ab8d97916e02d446a4d958e6a08bc6ac45cb8be61a7438185ca8a130d04117873506f20a947638d8f061e0c34929870923da142428285070c4a171424945cb828e040c00e8fcc8a131a6c34e822f0e6a494c28485ca9b27071430a49ff8cde059c4ff4d919e6613522e5c3f70b9618526c7c735240d35662e586189a630a64183837282eb17ec0ba86009a5b440c6984cfd87f60e62678caa10ae60e1c011484b8d56147c4254ccd8196503265cc679214532be0f193988c0716ac7e693990c0529160b58a449097212c6314ca997ea2fdc3908bb8990b0f442b4904498e71c3c3a74c658bda1d3a631d1931f0d312e9018428987306048394c358dda104c0c4c56503123032619c5a5038a486a1d6c6790cee0eb2617cd5925750426084812a9853182467e44e585863e0c2724c278e3e12ec8f545cd854e0aa424b45c18b8217341fb4c1b83022832260c6dd0981302e36981c523b92fee89293e297cf0e041bd4be38a7e4aaa5c2cb6f0bad1eae0bd81fd0f5624a449393b70b0224925c0c2fd03452dd635f86cb1fd52dbe36386d91fd52d9e1e39138966f052c0f5924e965f071c2d2841f03e2493c0d08019004202848298ac896530f2c8724b25819a4fd2057c0af0f912c8e194901c961b0d5c0d48204902f0c0495e4813887e0df42628813102e1ee4781859720de40c2537c519093a29ba581c1b326791fbe1df87ee95ff06b46de4ac98b4a100c1fb4ac3968a29f60d381ab1a8607dc6fe8b771bce0ff49778cdf02fe29f41e6925b1be529f60fb8b771bce37f41fe92ef19be3bf46318c651d4e0b3c53e83ef012a177a53ecc6318ca44241fa85df03e23b3c6f9885b9df6465a2efc19f0342053415c90688b2314645dd438f8ab23bec927412b825633341c785911b1e06ac0d68d2d15da3672095c5911b1e0e3c09581a91b2104ae42d8d2d0bbe364c1e485911b1e06141c781a7035a15346ce812b1f12004c92781d314fa1b7483e87e90fd61ed43d28771040e014c1a78005271e0c9253ec5911b1e0e3c0d68d9d034e216c696812b1f12004c92780151702100c2d285df1b261534025818f079206146cc907b087e1fa43f5906d0f4a1dc4002815b00aa02d404a8a7f14fa0fdc331843108a504ae42d8d2d0b22363c1c781ad1b3a177c6c981251b3204ac6cb485b871e16440d58d8e8bbf177c6ce85911b1e06b41c745df8b22363c1c781a7186a30cc0d581a91a5a364428985df10b60ae48828d9724b6365420c8045079a4e7a42dc5a5071e069c0d181a10b22363c0d58d2d1dfa365c92d809503e236541e690668bbf16941fd85d50bb21b4c18291310c2d176e9028146871f0e3c6cb4049809215b41d8438f8b22363c561838f1b26176c1db83cb077e3a9c1678ccd1b2a14fc21d9013223236646cd840b0a32127421487fd102a1e8426291d9020e2b222edcac3071e364c2c88d8f03022bfc21588030ff61ed4101885b1b322c0c66681d30fda028c3ac85db1f1e3fd46ca8d9f083a04cc8008d9b0002177c92b4b038b22363c0c08aff08561ffc3b687fd0f420e3c6c98ac318be3bbc0028d9502b214fc835485b8b22363c0c08aff08561ffc3b68ac3071e364c0149013199a3bbc42d4aff871e364c56185911b1e2c0c6cc8aff0a3233346cd925b24b23652581cac3071e364c0149013199a452c42d4aff986a30cc28c8d9b07a610745bd438f878a15341c787e90f6a16446c781811d9a05245618cff040636740e98af7838e493a561c5911b1e34b484a87771e062b0c61e8d92958734b42c88d8f212a1dd43fe88551b2a2bdc88c90131586366a57cc3c524c12bde69685911b1e3334577c0ab1ded04ae25c83cb087e41ec09592c11e06147c3ff8da114264a046cf4aed8806071c9774ac98a26070c6c84ac3976e36622c8c59100be333255ed2b9201d216e8808d948b2316440df8d2c8b23365c1e5885b1b2a2af42c88d9d22ba364c849840b24b2366a2c8c85b1b2a365c1e58abd00fa1dd43fe916b1b3e105c3bb876d0ef61e941c18079186a30cc2cf86091dda15a45618d9307f6317c0c1800502b214fc0f48edd0ba2424477886010d4e366404385050b22366a561cd970796431455ec85b1b2a365c1e58079034e2af46cf916b0ffa1dd43f1807b010e2b0c6ce8419070630d461985a526de0d0c76f905320c212a4253937f220a364a561cd9707962af48168d9e957b216c6ca8d97079601e420b8abd1b32021c03d87750ffa4c7c8b18da126ea366a42dcd9700f2457c42d91471b3e021c55ec1b9036a36746c88ab98b3e182462c4ab19f9a4e646d34aaba33e026a530c4bb0e2a44b252fc6452459202e32485a7101619f2526c725149929561528f50945728ac0554a51897e3c1c8a44a4d85223cd48f84a4586924bd2521c02702da3e9251fc0c701b928e61898e98945313cc19c85a7245e1fdc438429f8cb60a7c12b4a25843a4852510c305226528769848f430bad284e1e5916a93db1034944486988764e823c9c125170118f62ad85d0848f284c02f82468c6715849944591893a146440e42479426062c13882650322080431e862b183e060c9228ca30aae083e2a48b24840308040d389ed041e3114309420f8f260806100820f048e1642107c2010c66)) (q (ReplayFast.packedGroup 6 0x263a86cc225044217244be890b1cb2274c2c48723131e12244db50cb842a425a862c3f307ca43140e085d8a18b41bc0e483f3004217240cf821b042a08648b090c5121225ec4e585810b061c744e3898d091226d2862c381002a006c1c1857b0af215f4480890f217b0f54851c48f00d141ce2bc8992a0df0704649504193ae273c647c581121918f664783eb07e618248dd83e5070e0e041c18d8b1e6209a434085731fd617ec349863c9f130f941c38381070a156c85e4f3187e60f9478f8f510cae17426c5c2650c563d42647c3eb0c124e4c0ee838122b60fac1f98609237607241c38383139e3d542b98b2d04d209d40ba89c5191e0dd468a4c8f87e60f941c383eb1c8e1a4c79841dd87e60e041f581dd1b16323c30491ba9b170e041c18195190507761f980211b16077410a93989cb339644e941dd87e6362c1c083830042005400d81dd076e4704036821b273107760e583f307ca362c1008b6f0bb20e041c3855b0cae0e0c304856f1f1207741ea5001925224942c088fa83bb08041f98021002a006c0cf927d03ba086c7fed0f100d13e264808f3f93263ce62c0898e9d1b23fc390890e9cb32744390897c9bbb25cc4c987211329362e1c0915b170935d64ed89d70e3625fa4fcc9f91bc535a61f883e5090e123426d4d1593b2275c390897e98df26ec4ec871f13ad2e664a7871d12b52d761f980210382068a0e4d00118de07245ae8ccb1aea2e646bf4b5d870631bc68a8d8b16ba35a41c18c6f1a2a26425aecd69070631bc68a8b5d1aea0e1c6ee86090ade263c2b28e8d173234aa6eece8b173234a25aecc6f07062d748008d15106135a61c0838318de0f525aecddd1f1200847fe8381039235a463785b107062d726eecd7518de07241c08dcd1bba35a48208cca9bbb37346ee8e591f0d377663783831a2a49846e64d8ba18e37326bac3831bed31be1c181c918de35d402f8d8b1b9931be6378ddd0392351c08a81c91a8e01d47008381271237aa637c1c91c02062c1f883e5070e0e041c28d4718de37ac79f8e0922f240140838f391e9e138a79fce010392351c79f8381211a37aa767c3f11d9d39661c083831cb21dd43fe88551cc541ae2c08896a05b005400d83eb01222aaa80fc3f107d64b5a800c3811bd53f467aa85fe9f4b3d5447f4f899c02069c1c083831f1237dc9e58dea9f1338041c181c91aea0e047bd8d68839307247004f83860a068a7bfc083034533fe2be898e839333fc0e48dcc9dd73bac48d82cd128d3bae16382c5122d082e1f98eea83930f9400a801b07d6029404e808b0416065c0e488831102377416582c51132029c43f4cff870237ac79f8cff1efe2bb46714f7f870637dc1c08b991bd53d9e1f2801501160c340444cff99fe384a79fc381070637dc1dc8dea82af00240ab4f3987e60f941f5811502120aec6ee4f3580664092797c2211ff92e161f983e503962e12739c381070647049574d8b87020e0c6c58e63279239626c5c3831ec642ec7394b5d9aea332c6c68b5d1b153c9e1de886a85af23144ae82d7130527ee1fd89fa955f09ac7b34aa3955e0b1416e8aa28b5b0fa42d64f0787f2112c9094eef895649ca3f9c6290fe5180e0f186029ddb169415b81c52752068a775c02103453b3e00f80ff06020412761c2b7038a463a65ac3c719693b06205935c97e714fc9454bf182ea3cec2fd4be1801e004422e843907da0eba5edcf4f21ad2f563398490979b1c645f94bc788320f525e2cbfb07f60e6a30dc61b0de51bfe13a86ff0ae12ebe5f8810290370b3c753843b0a7e206c26441ef83de16ac0d2819f056a0742522c5c90e721b92153c2a714892e8e34986550e4e1b825c5c4eb1ed23c54917826123892dce150822b1ed92d86389868922ed28ee94e8a3b023234fa56fc6990dcd2ade32b855494fb29f46e44a8b92821c8449f4a718c8a407433e82611e5d28ee94e8d36944b12c420e92a69023031419587b6901b191438f867c8fef0cf4761450f86123caa19ac73b14a9098e1268a8b17bd093632d8b8b049a29c432c80b91789093633f865b171619645e2865517c2123423d8bcd178e28ec56f923b10221d8c1268baf050a0cac16e8ec106b5093632c8bc50cb62e2c51d8adf0caa2f8433f848d179a11ec5e38ecf01762adc91d880d0f861fdc276850f0ce208ec32b8bd517b62dcc19a824d02aa098c5b08163144a2c52126c24d1746375a51dc0cb0cb62e2c32b8bd502a62c545a08a3a97470bdc5d14ecf818a0324538847b178d2f6e19e82a514aa189c32b8bdb162a3b0e108837897b72f542be8bdf23062f6a760c2ab091a3c7c5e6872317c13a6e26c8ec2944303d41a28a2097473c645d1421d854208741b84b7b96f604a2733c299060e0dc2711d2170ba5386632b8a8a9b43112c26f4d9f87a63e926ced1e10101366e02383b49b27196452a44598ce2098c3fb8458979f4f545e7411d821204726c7d0dd0141356646680b7133534c644e88c30bd702e446445cb817602dc45142879b1e070c1434509917a230c0a988ce850f08bc39a82871b1e364c2f98c22850f14242f98341045e1cd41bc82a104d6363c187830d05ea172c38585050a020a1c6988d590bd536560848d388bd717b42f584e10702365446885811179365604381cf278a3cfc6f14d3186821cd41178d311b1e) (q (ReplayFast.packedGroup 6 0x49861f886590b890cf61f983eb067a4dea922c3e5002a0224111808e9ecf0f9400a8f67011608941bb523787e649b28c6c8d711aa1c7c4664f018a023c82536c3811b2909361268a6d044a0fcc0108219033d2a461c38383231929b60ee861904990cbe835888e849b22541c38383065e29b41118f010ae6077491b89cf07e60084922930b049a2a42922d18f191e271432b8a54a46f088c30c522b845e1862536c3f3004229b41bb832f87e600849d9832ea42724444ca85891391249e49389c50b662762197c1dd07e20f941c080152426023c915832f045e0da41148be7165a295478f865909c603f2596cb2d13890cbe90983f3004248dc922925b065e067a92dc387070609a41508573208149160ee8618a46f211c1528f1f06460cec1bc522d83920fcc010819f03460cbc2f982f9054a4812915d22b045e234a915c1dd0c32234a909c1dd24263ca44695213803e0fc417a81030702070c6ca405d82120172903c3f3004207140d15205a40a481c4e08713137d481e38c871f13c148164ee89df0e2a26f2901c65f08a547ae49788a1017224da750c387070617bc7504da581ce369251bca37029e05444a851e7a3c2278438e89bea3c31c8c38b89c093eb27d44ee8725137d0af61f983e5070e0e0415e85d0a3931c7448691611225471623e89a0a387277c38b89dc9e270d3478951bf839227d4390871723da277a8cfcdcf23330d5c6df437386e63e2617c830f0345386648682a112fd2a2638f897893eb1c8439189bc8c7b22dc39088a6849b0cec0d241dd83ba0e1c1c1863d13ea093470c85c90b8642a47c48a890b0e16148c9c98f1eaa2402854c387070627444e389291eaa05444874a8993ea38642e482010c7a07741c383831f12161c854867516de2a248c6c5ed0add2a261f28381002a242c492818f1512019404550a984020724865871b1f4a463448591932152185a8c9c2a1210146361c383830cee15cc5b78f0184d23c02865c387070627547aa89129f4b0e1c1c18fa512f93e262e1820103920e1c1c189c30cee15bc2b985ed16de09a413a89cb06e61c6c4bd4e19849a27d431e81dd03920e1c1c18e191f1215bc2b985ed219646342c389c90e26272a8c6c27504d207244ee89df0e2e0de44c051778b12162c4e350cb87e600841c1838703ba18f44fa824d1c323e242b785ef0b8e067a7c4c1c913a239644e9858b0e261c7c4c789d5136e0d04245847d1166267c1bc80b90532254a70cc24d13ea18f40ee81c91c32274472c89d312161c4c1508f6d13a938661c383831c3215ba798c3870706270c7aa89089c330e1c1c18f550bda243c4888713122509364fa81dd03920fcc1f283870706211c70c856f1eaa15cc2f68f2504d209d478f8f510bb219641268f3106e60c348658f8911fa240c05d88bc9f1316247c4899512b2457e4d2848f228f02e445c50cb933a254405d88ce9f131624865848f1f121c546989133934e02ec4ad50cb82a625227c4c489091e253c45780b913353cc64c188ff12f626142c4871512e612244bc424d908e0724798824d1392054c4ac424d83921c8c38b89c1139612242c4824c9e63244438b89129c2b0e041c18e151c82374c0c083bf2196240270cc84713ea18f44a98e190b923d24492814f12153866423863d12a607244e98e1913aa1c547984e198c7a274c4fa83f307ca3e244be8e190bb20a1c4474f89908e254c0e487231e6326dc246847f116602e44cf49f58c7a07741c38383139e3d542b9826904ea3cc4596914706f225fa31ec63d1f12457c8bb863d1f12457c647856103ba27144eb897f054244cc0e483f307020fac4ec8713247a06344ed827502d627d2647cc8f13ad457e79882a512fd3e2631e81c9231a19cc6c58f3122be1a047c4918f138a24342e7858313b2264439184891375463e2be890ca31b18f48a391778af2275a8a3d14713ad457e1548f30a28f0d3c0e4867b1a2a2714899c5cf192544b633a86931fd543764c0857912f53d169858f45215127e61f983e516de07142ec463d83ba43740c7863d13f22844032888d20e715e444b4a11a0e628444c650738af641ca4fcc1dd21ba18f4154818d04ea420434286590c4a409c423856103920f9430b90a90e1643ec8969131226644241c0848d13f226d2899c3810af6252405c88a9091a27e44c55131930e15ec4ce512d8d0a1964423818f00ca019c43a887f0172221a884c95121cb43944ce50dd8c7a43742be85810b06271c4c68847090625444ce848f21cb02e445850dd921215ec2bc8901121e120c42390db91fa432e481848f0172227a837c5810b06264a806c4bb119939161c0838300ca0f52544ca891aaa06a46a4463d8c7a171c1f98021151707c40cf4a079326265438989968c7b077430b4215951624ca0eec02120de432c806906f042a170c2e38383070e18f42b781dd039243145038e451d19425e84b89289c8b40047228581212d3a367468910a12f27741708980a0d741ac43d4a078042281a722c381070639042b28e44a01b41bc10a85c307060e1c31e856f0042403484b50d987aa122c03450c5870e0e0415e500d83920e1c1c082191cb20af632b855a842b41bc1c183870c7a15bc0ee81c907e6008486289c321b2503c806819f03460af410a821913aa242c4be871d0e3616244db89d10912) (ReplayFast.packedGroup 6 0xf941c0801501fe369c15986db0606023c02e42b380ae041c07f8da707e6008434f83470e1232bc12681dd0392186468a411d92ba039c15987c90f32047207fc3f1003e040c78080fea30b470c390871b13c10c5608383e5070200540478089062a089c8cf514f803e015c08383f103ba17ac7a6c10314d93cb633a869304023faa6d2c1c9049a015c7218da5130a1c644bc84d11701390e100897e9b4b1a4c33a8feb0cbe2e0605d8974918f07241c38381070a1c9438d88c70cbe114c2688ba3137619d434982011e9d231e46388e183ba1b9402b810707ca0e0400a88e103ba1b9402b810707e2007c8c248e1a29e0172463c057020e0fc41f284dd118e041c1f88381003e44cc75780ff1b4e23845c08945017625825c0c2c91b49238647080bb11d1231e1f883e5020e13741c38381070a007c36d91330cea3abc78d917901fe080461b88f301ce25aa30ac1c900ae09344c0854509a2268c30a8639816e22da30ac66100b117ae330869905fe1b822d9c3f300420c540d14545974626f433a86931ede08047f5865f0cc2134e4d180bb12ad08861c38381251d015e110829f0442231c02b85eb049a07740e483f30042134c390871b0a8a3454721919913c115160e484d7062e16ca269c221118e015c2f581dd0392151426984d70b6719847968ba28a8b0fcc0108b8089a707240ee8381049a345446385eb07e6008444b8615233e086c0cf4221918e17ac12681dd03920e0495385450c7234544fa8de7044227748e185b3257a24a2110c545254e14fc31c85eb00ae072446389f509a619a41268d15070e0e14390871b12b2278478d82211e9a0c72110c38102a605544888221125518e62a288c700ae17ac0e484d70c724abe4dd8f6f8e4a275a31cc1c9118e15142f5805709ae2e8c33a92a7070e0e041c2820122f23dbc392895702a6055431c8929044308848cf4f6f937a3dbc8f0c587120d3dbe1c383831eaa15e44db4ba39746270438d89bc97471c9438e89de8c73241c392890e8a8b231c02b85eb03ba07242a284d70caa18e47b78ba30d0a241c38e8912a28f276c38e89ba9edf19cc02b8387070a35a66c591788c73151432a85eb00ae135c953853f118e07740e48b990c721b8418c8a36973319cc1c3838522f22e8c0a98b988a8b4a9c29f854512b2478490980570bd63dbc26989a51ad2451a7b7c3f107ca3dbc26d51e180ae0fc41f284830912136a2a2d2a7118e015c0e483f107ca151495792c123c2136c2be85891522120c4c752c183ba0e046f392a70b6617ac24492c1123a185444252c18b124a9a957c15312a9151646381c90e46015c2f5854512aa26ec26989a11e5f02e424688b48a8b4a9c32688c703921c8c02b84b90bd607741c08de70d523cbc47e89070476134c2398903120a19c42168443100e15143b24f2f83ba008430c8f2f0c1d4a9e46380570bd607740e492a7255e2adc4e489510e4626d4269848d21c94abe1c0837b13921c844e352a7870e0e0426b916d0aba4a264da8725138d45b61c383850ce62adc4da871d138a4a244e548c783ba0e041bd824d070e0e0c4bd92af254e260c46388ff1eaa409c86e897c918f09344bd92a7130607741c08de70bd645b418c88c7146d45b612692a7130617ac02b84d712f245b412681dd0392198491086e113021a4c38c8984a54f07741c092af1bce09340e485b312364a9c4c087130e3e26144bc85eb03ba4af630a9056a54f09340ee8381255e379c2d9891b0bd64a9c95e88fea54f0e046f392c1244245b60a98946918f0c5c18989830b66246a02bc5eb118e0fcc1268057254e260a02bc24d03ba07241c0837b12f645b402b52c18b66054c48d8313128d4af6110861897030c4c5c052af849a25fa463c8c722df07240ee838122dd231e1f988c70bd64a9e0ee86e524fb0c640108f82918f231c2f581c913ba1c6c4f0824d1a2a0fcc0108f4d2333067c1f9802127621a7c0d1505780360fac04d809d0be647b230ac3f3004218527a6c1c9049a34540ee83f30042226430ac083044e074430a830120ad390e68a83130702373c8cc82271131231e2f588c71c863d34939c31324413d364ac92730d0a077455b89c90cb23d341c38383091e3d544ca857b13a549ce4ac81dd156e27240a989109e9b22e405c89a4956f0e1c1c08ab69c8717ac0ee838707023d3455b8e429e9b0fcc0108b812441390e46389c9125605544ac48c78bd607741f980210dca195436f86990632068a395c387280d17ae12681dd03922314939872b11aa17ac391871d11ae236432a86930dbd17ae2f588c30e560a7c46a45eb919a1cac46a927307020e14463889d1c86235c32a84530bd5390e125872b11aa49cc12688c503ba07241c38381070a1a9c38b8e4311b20c7c78d86590bd5231e395848d11a91cae939824d118a07740e48021002a006c00f87210e4a1c6c46b88cd11b2234c39586931e9a197c3308ac11192230c05c889d091616144635273849a23140e4801b07d649cc93e88d50e4a1c6c46688d911a6458475780a0a4fb0934462927303ba07241c383850ce649f4466871d11a62364944c20122f22e8a93ec24d118a49cc339838707020e14268848d119222748ad9179244202e4461527383920fc41f284e111ae138c390847f11a949b64eb89db0e262762931c71913ad)))) (q (q (ReplayFast.packedGroup 6 0x16602c80fd13ba07241a782151bba134c2c58e8c89a727740e48ddd070e0e0c7aa84598afe396210ac05901fa27740e4834f1a2a27845488e590b023a34722889881fb431402c884712b202bc4ca848322bd02be4e48057076e0e2c4d286590d0a484a02cc1c90e460164057821508b2479c07e93b10c4a1a142bb4459842a0164057805708fe431426984891d4216cc239834b0be64ec48f6870d0c4a1a1c34f84e7091a1a1427f81d5065614c4481899f1156266422c89608a630e2c48489c3116226ac4b38459851a059406383a3047a116227fc901130e2634454898912be263c14681650c9e031c338842d047a0c9c29844d3a18a015c02e84d285af211c4aa421580b202bc02b821509fe11fc16b85cb091243142d945cb80ae47b424490c50b962644480898d0bda33fa2e5c05d0bda172c1c585eb9212160c4e145cba262267a16bc057242e12242d982d70c4a1a122d9c99713960e2c4d344ff83921c8c02b84ff039203f48f385778aee43144da4577920e2a442be89b689ff485c4238685136a253c32c899b0716262c24780b9115d134e2448990842b006c1f580a083f3171c55b41d987020e0c8e041d792720e2c49b41d591de0e2c4744171851e0e1c1c1881113fe058c4478f5510f5059e1c38383232502be0e48721069e006c1f588d51a2a46140ec80af12da1a7c9d880a081930fcc010924a815f07640e4834f0e420fcc01082af0d1a0b2c269863d015e0a341428e8d12ae0a6c0d140af8392075c4fa823d069e46142d988f50656059c91984ff1362032415887c5015e1d9a0b3c1d711ea0cac1a78d15070e0fac1c18215112e172c49481f902e21f1c3d681d502c2059c2bb8e5883af23d41959185069e34541f585dd0bda17cc72c821502ce225c2e5892903f205c43d481d68b97089c0418a2a89a70b2c346823d069e072439089f5230a16cc0ec88f50656345414780c509a61d9c05785ed0be639640b38214815f05840e48387070615dc72c8167042a48cc273813b015e0ac22d9c1c91a2a0e1c1c1866f0ce239644d885ed0aee13fc13a870c89a7072439081d911ea0b2c19587c51e2d07660e4918513ea0d3c68a872107060d348df8f010a02280c5ec85dd0be625b44d88e5917da08545b8823d0d1a0b2c0b385b303920d3c68a89f5230a14041a68bd91cb2059c26980cb01ca3dac82b87c716821eb474681fb03b116ce45b828f018e1d9c3e28f1889a70d349f542d7869a49520eec38b136901764e2838b1341016602e8847020e0724390834f00ae27d48c280ff0212077412689a3016e18f402c8665138e0e2c2458ddc849b0e041c2866708a5077608381c913ea0d3c02b83f107ca0e0400a838309c611f46ee8f410112028c966405d820e072439181dd00ba0474246894f0176266a0eec721069e27d44ab80b5017618f424089a2823b172c4a580b51155017623f926080af0724126805700ba0b5c08e81dd0a8a134c23f913289a707240ee85b300ae047438b84d28b67015c02e811d049a251c05a80bb114e121c4ba4545a3ce26144c1871512f1077608e82d700ba19cc02b8107049a07740e483f307e20f94010865511c216cc26e8545090e17ac7f586990c2a409c0d286a922da2e648e446a9928e02d44534615a28e25fa2f5c201228e390a2d9c8e100ba19cc1c383851ad22384268805d091a195408e8057020e09340ee81c907e20f941c08015003e1b8434c81030b66022453180a5233d16ce0848d55021634ba2a2c8e1023a017402b810707e20f9426e894f090e02d445742d785ae017432a83159b1644b216bc05d00ae041c0ee83f107ca0e0416b848709c60c5402b811d09a7017416b848712b202ec4d242d785ae015c083805d09a645ba18ac3151bcd134e1f883e509c211fc271431583921aac1c08de285af015c08e88b9016a256208ec84700b903f64ec87231375017602b824d039203f402e8d150b66007c08383f11e99017608e805701fa0b5c4b6805d003e041c1f8810303920e042a28eaf11ea039c61b912d0bd6198426942d7823a017416b88c70486198489642d78392007c02b810707e203f4081824d1a2a16cc536411d80ba007c02b810707e203f4081824d03ba07241c3838113020c5468a898305ae379c54886a90d561c7c72c8979023a23941a685010e1618942aa90dc862b09344c0805d1c8644b432e897b0b0e15e47d2405d803e015c08383f101fa040c1268381062a25fc2d9805d049a0c5430a8947130207244c287131b4a260a30ac1c9049a0c544bf85b313022614389914f130516ce02b810703ba0f9400a808f1e52022218ac1c900ae03f40ee838100360e0c8c285b30e3625c44ed82c90402379c18a86150c32355c92f860e8c2b0e1c1c0838522f247cc33b89cb0af2275218ac8c70392007c02b810707e203f40818381062a01722d9c1c9230a0934159805701fa18542f585b309a70e041c2920309a517ae2f580568c2b015c0ee86e50bd7185426884d281fb015c12681dd039203f41598799230a1a642f591ef118e134a3ccc1c9049a03f4159805703ba26044c2871313061a642f591ef1702251a159cba3103103f612681c9070e0e1478d82b301fa27d44c08a89130503f602b810703ba0fc41f28381002a197c26e86e50606023c07e42b3870a0e1c78d8057020e) (ReplayFast.packedGroup 6 0x23fe16e82cb128923ce19382cb06b123be47e82dd11fd23a669f86b11a6d17c61fa85f091c306ec9a544ff868213fa463c5a51d85228e38a8b8a913b28144fc4819839648720c3c269030d204601f9354808707ac02142d585c20b523fbc71515891f2620b8c8482030a94080419382d6064a19ac6550669012620b80488f5b0d0498c420b8d4e082a3d4c013211119be20b8fce8bd74d1c8a8459d894e4062211c1b5084515061e990e88a6306ec9a644a18826128222cc3c50b390f861bf83e085e706a48ec4219841601644c180af13c207dc123821913b1098e1c383831ea90896105889884330d0433a83810042006c1c1822f043208ac2f68179044a47041ea8994844b005400d8ffc841711640e48263041631bc112822f05e5089611281c904c6082c637920508b20fcc01083770a6248b488681a28a630724131820b05e7008400a801b003e225c38f9218844b11640e482630416481463783f107ca007c1129215050e0ddc8c684e11ece0bd410ac103010d082e298848b0cde1164057854111761ea41bb820b05e60bdc4ad80b511b1082e0578459042a150433787a904160ddc099921505ea3b3c46c80e712e1150610a81330a6219bc22c85eb06ee150490a828705ea3b3c44080e710ed150622c866f0a8248da2f5cb730702005400d83830bd50856298866f08b20e0400a801b070608543d68b730bd603fc1bb854105ee4fea3d6c2150a6219bc22c80af00ae23e43d4837716ee05045aa852e842b19bc22c80af00ae005410a88f9067e1ea45578377028e2ddc3d691e311b2149c04347ad815e11641bc82a1122609a413189df07e60f941c192150bb23cec2c089d48f5308bc44d42158cde116410a854127f517ae11785ea8cdf14c422c80af0036276c1a084710cde19ac4d787a903ee1eb44aa82f322ea25ac46980ff047a122c45a8297018e039c47991ed0bba3ee40f48229127a24340b18efe8f5b14c43d6848b11691eb63d685308f8f02e44d047ad817247123d4c459015e098c4ed834124b60de2337c459015e098c4ed83410cde0de413482a1070e0e0c647857313a119be13188970cde11643ccc3f300421e62337c26308b219bc10b88968cdf098c22c80af13b60d041bc8383070e3a8c4e882a1191d14c613185310cde275a3ccc223033d19be29889910cde162c486466f88b202bc4ed834100b226443cc866f06ea0fcc01087f727311e6622c80af13b60d0402c83790cdf162c70c453184c6116405781c9070e0e0c2988b731eaa277c503857f13a914c61318531152219bc48789010d5315fc485466f95223cfc548858b0b0627422a0c3f300424ec434f81a3050e415a298c263015e07244ef8a070b16244a16bca37121223f40aa88fa853b2234442838b110d098e22c8d9304c60a744c88459054a02bc4ed81010ce60d041ba81f7048e2e1455b805d00ad07760ee899a853b123c241826305ae098c29889a084c711640578541053a19bc131848f090622ec05c89a68cdf0a947b68b73045e22141178381002a006c1c190bc8bd701a41ea429d88b20a9414e80af108e256a2a0c459054a0edc2f5829d218a08043398459015e015c1f983f10b66256c32c82f30a810a7622c829d07e600841a08f6d27320dd22f5c3b708b2431405780570cde10ec1c585b316e62a442f5466f88b202bc52a824b076e431415280570cb216cc7b68b73044a28dc4814459815e01644c2845912fe4314548897b12fa15ec02c84590cde229c354894712e6120c32d445980b226040e480af130a1aa44a38d150e3e25e43cc84591bb91e66245847d0cb6229a3b3c3831bdd1aa642380590392345405789850d52199454890dd1cb11aa633a82431fd634545488e5921ba0e0491e445995221162337d0c512f6015c24389750716123c4b9465b817225d231ec63d1146230c05b894a8c7b047446480b91139172e2e3837a842b08546d345778cc6176210ac3f300421a7c17a93b1033d02be02c81c90dd602bc93682150e2626042e581c90e2615dc31e833b12ae0ddc1bc82f70546365a31ec1c90e26255c1f8801f12da15dc1bb820b061a2354081863d06f20cfc47a80e781ce04aa31ec2a3016a22da2e5c0af00b2072410a871313021bac93683f300420a6414e82f3034915de117889685e70a6419d82f306e9151605b88d689ff0fcc1f882790676150210ac0591306072405786eb24da13fc10a854489ff13fc4e980af13ba1604488454580b2260c0e480af0dd649b4150822b031913fe057805913060724375926d070e0e0c2b98215913209d4134822f06f102be3758215015e134e12184fe815f072405784d308fe268479789548a6302e445a44d393b21c544dd40af89a602bc24784831172211c4d280b912b102be86284d3015e2652269d0c50402085437581c90e2a134c4da84ff091a43144a8847f21c9134e0e4871509a6123c2448483115e211c4cd80b9129d134e0e48715042a134c29885451b26266a2a2c47f070e0e0c2c489031eaa15ec4cf4531931611fc4c344d383921c5402b838b09a6262a27fc67307e60fc432d8feb0d4a0bcc91044d380ae0e2c2468847115202e44a442158dd6016402b81c90a8a11fc4ba90c5091225ec1c5897280b3015c0e4834f00b21bac38b8545230a122423f90c5132a03f64d2838b1391)) (q (ReplayFast.packedGroup 6 0x21d423c885c8dcf097c44a806707ca0054044808b129a1ca444d806d11060c6452288970e221724010801f003648643308b1111321b9c43a88870d0e2b0c91a422b8042005400d801f2432225c44d8881045621fc52484d491bb24a4496891f11ba2484148880a96ab0e1ca024ac3865a213c7b4822b0de52aae957897e929b0c6479b488b9512222a12fc25f00ce04c4367c3f324f9178618c8f82857706c4561425f80ce097c15d85e10cbe1b3c3308a3b1a61178615d8c5300ce0fc41f5912d111621dc44d85e104563f0c63045e1870e0e1436185e10c810aee44581c900ce2b143928b5512721c74036894d18a6019c555912d057644cc46c42bb87e60f941c3838507d6090c910912d0c820aec04388d896ab0724033865f15112b160368882955701b40338f6f1e5a0aca4a6c6730cea0aca12fc25f129a29361008894929b008400f8015003648644a68a89039201b444182c300ce0e1c1c286c3225a19cc44d8897065a29341088886951301b444180670e3a22544b8cf2d11352536036888300ce1b3c32a81c90e4a225a12fc06d00ce0fc400f894d04be4284441887712e221fc16d8a630cbe02ec4434a638042007c00a801b2432019c1f88387070a0fac896864111363f0c1158dd692e3008400f80150036486403383f1070e0e141f592390cc2221c8968641097a226c7e1822b196525363e78876867b25dc2758984865f0cbc489421187020e14229406d80ce0844443865f129a21dc19e83e5002a02241f980211f120e1c1c283770bc21344320826500d91346136827906e10cf6033833d09a117861f8801f0d321b0408187ce89a307dc033824712e2197c896889b0bc2134444549bba4c626ea503c655225913460338381070a25c4268920292e3084444349658cbe44b24a6c0670422221c49ec65f11330e041c284d908a51eb61c3838520822cb433b83730cba3c721b9c387070605d42b742118422019c1b987ad1132225249cc655112d226603386930cea05ec1c38385040217b4320888f0caa41aa1b9c89b112a019c1c3838106e621ee32e940286e710ec1b985e11116015c108817b0702005400d838321b20a722fdc057218a122414e45e18392019c38c8335112d0dce033833d8e7e2252115ca070bf5084643d8211112a019c115873f0c2d084643d806707e60e1c010838304223d5439f8f891e89084643d8175067a0844150806707e60084396837284230fcc1c383eb070608ac1088fd0890b276c2f089ce865f298c27788da844b09f41388b7480db09bc1b8406780ce21ec44a80671ce6005400d806900da122c2478225090a1d3c548832e890b019c00a801b1ce601a4036847901be0384247848b113208943888895127a1cd401d8193090a24e41f883eb0a160a5433e884f10a21f043fa896512e22534451895a92cb0fc41f5850b1352270451488ed067e33341b880e5058645ec5b0896501ea23324b8c0bb184e25c44b188cb06760bdc7f449719e2a48ec45188f912e2236407a8ccc890b019c00a801b1ce601a40368485110d29b64e385811385298e27384eb0ca2241251bc9411d42274a515ce250aca38d2484c90f0af22422503c4e709d619444444a0587e60f9489e4a03861a280a49cc939112d280e1f983e50bae2f9a477c8ef122127fe4e4895105ba25ea2fdc4ef10f105d61f9801500360fac00f838302ea33c42fd493980ce24e24fcc387070a090c82f465b914e196c4a3491b92360b7448b49558ce619d43a647c7916a1f1c4aa49ab93ae273c2bc89c4914b0e1c9ff48858cca1a3a033c89500ce2262328c38507060354233429b870e0e0432186450c9a15544e34297852e19f2141c297051e26020c9c6510c8a255a0b5c20b0e2225e44ba84bb1146209c290406783260a0c0b586eb04160fc41f28021002a006c1f5801f00ce1d3c90c848308ee136c44388890a1612ec2758e0280cf05ac1418883065a064c033887504161c4449e83f307ca1d0c23e8897110e48d405b884f10ee02e47b4887f22e20a6c91285dd0bb2184a0c9c16b070e0e0c7aa820103251e36555809c83271bac1f98381002a006c1f58383111e2214739806b03261e34153860510fa178422c8e57077e39823c6c88f0dd60e041c2801b07d60e0c43c901f164a22241d184f31ca60f1473641938ce6064a141c20b070e0e0c7aa87450f1a0a0a3eeca111e62263c2c289d08f1b082c3a48745054205ac3448711070e0e0c7aa82010702008400a801b003e0f54033804b111e225c90c8875052e203442788571ed21d843fb857710f221f435e8a3f111115de2f0917e80cf0e041c1806707a90a0e4478885032715fc44b416b82d6226c1f5801b013602741008675205a39ca0b5c93d13560fac00d809d02d6026c10583810706064c1ea804b11361cbc39985f312d6124c30985b10aee0634141878d114a25dc4d887dd12c5229651f88a7114a1f7445b478d84161c443c2878d0f8221646d989af93020ac44b6457787e60f941c383851e36065c2bb49ab84161cd444d42b18d1a0c9c16582b092d701641c2838301aa119c29592e480b301641058982815f082c05789e092971894384493d927a22541f98021270524f649e8897127339cc00a801b127124f644c820b112a19ec1c383830c1615bc1974939a14601b2483c4ed1365) (q (ReplayFast.packedGroup 6 0x20ac75280671f1a160c83b809111c5160e27383c50a450cce84b893f032e25b210dc21b007508f654887dc84371f6479981671522274403383830b060eec1e2890f045a38920b3c1c90e522034065c57f1522274a01dc21b131600ec4b989910196059c4c987250522072411e8729132a0ccc3ec8f3310190cce01080150036007c479835d1d4a257c16182e311ce1a7c1608a84858f02440cf423d92e6262c0b389930e4a07243a78997065a262c4c9872503920a441008067070e0e041c2835f0fb23ccc8f889870cbe0b1c199867916ea1b0c6de822d0aaa08f2199c7d51ed21f647998993131213ac30d867c858f0ccc163416792e60b4c0b3899685a7080416940cb9322080401d821b0592032c169c72f140e0162065c21b0076264416489731316264c392829103921ca44ca857705a6203442c87630196239c5e982c305ba48e44a440cb8436262c01d897313220b244c9872503921ca44ca85770522203442787c10196019c5a0890103fa07ec48e8935032e0ac44af42d3932626544b9829113161c944c384bb23e2215c415898b070a0e0c29084e705a515de24c89731316264c39281c90e5226541c383850aee0b74165894912be199c78d45779316264c4b9872503921ca44ca806721162c8c2d942c9840225cc4c583870702265c38e832d0392059c4c9874f05220b242bb88a90932197c1ad87d919723ccc5ba82970c8e15544c645779316265c38e81c907e20e1c1c283eb0aee261c237850b131213ac6eb8c610d8515de148871d23e221643b190fe8593262c4cb816713260a4438e820107e20e141f58383058e0ccc4c391f1109e3c541648b1112920b144af8a210a22239c42e85a713110b2616183f107ca008400a801b003e2a1426e82db05be0b244a4891d12be19842e48ade86670b0c01080150036007c49e9239150a0b6c4a442c7870e008400a83850036007c24c865f1972190434c895f05920b1a0b3c71d03921ce44ca816705860b74910894882cf1c740e48739132a059c439876310da1fd43448eb5130e452414784871151059e91887f709ce13ac4738651131100ee10d803b019a059c1a0872d1d8e2644100912d0cbe195424c41678076086c4c5899713221cfc0e48719066a264a066c067042e033201dc995041600ec39a8990819b1e64033403b932a082c10d803b1202059c066898e82cf059c4ca820b0666265c4c5898909d62654344820b0e22264c3a582951d42203449a884f066e4db20b3c995132e1a2410587111316059c4c7833313261d2c14a8ea1101a24d442783371ed21bcc3fb84e70ca2239a199c74506e5059e4ca820b019b41bc3a28990807726544cb868904161c4410d898b02f60a844c882010e8a059c4c98645066600ec4278f690aee1fdc49a86bd11cd00ee26a8297129222a4066803a8667264c105871113120ccc4378f3309aa2844912894886671a24105871100ce15dc19985b3926a0244473421b843626421acc24703ee0de2199c33909e648ba163c8991509086e34989010436264c14a82c70e221d2439e873312e626544cb832d0c8a19f442c876321d626342d98358858f1a4c10d820b132a08ac11ec9931202161c4c6421b9202019c1008387002a0e1400d86730e861234239820b115201bc4c489950526031c3388655225a19044cb86870d32257c11e83330dce25cc163821b044e24d448e816325a63aca163c20b132a19cc1008387070a1954320869912be18642e48b6f123a07f41638dbc8dcf019c1f28015045e0ddc0558311061e023a349c69313261d0c813820b13291a4e0bd81670cf617ec1058995045628422fdc17b02ce019c38887490e7a1ccc4b98995132e0a4432286890cfa213c42c8f690ec648c42bb89350122239c279898908ea11a4454898727b202e41618e69129116ce115899504161d244b981fb126a3a8479c435986b20b8416e891d1292171c110429d8b620dba115c65d16a901b626c89a280cf08ac03685b3053a221c44a820100ce197c8968ac5045628640e445b388fe17ea26cc9930716271a14ec43b0456015c26c806d0b66123443a829c8b67136403686e708e61a4c43a843b158a08ac02b81c9111a16cc1c5871b13251a4e115806d00ce0e141c186931ea521d6562822b0392285444a80670cba25c2373c4d9087608ac03685fb0929136603684890916019c37384d90cba223226ccac5112a08ac0e48067070e0e0426c871b2806271a26cc8950402019c89684d913951b9e1c38381002a006c1c183d500d23d54839888e8af3260486e897b0b0e3e9226cc89516aa019a115c06d00ce1cf444a408984861984320406d80da220c01080150036007c90c808900ce2a2439289388113022403386e709b2221c1c3838503921b34360822b10fe0a142bc82c5110209145108f1b0c8221e444d86790ce6222440588968af3019c04486c10d9a1b542bc46e78112019c1f883e510ee137432f888b03921b54360822b10fe0b6c2bcca4d14c5097e16c89188457019c04486c10d9a1b541c3838504861904136825282e3268c4cf857913390226033801507ca097c0458089063201b41f88021070a006c1f5801f0706220c90c88950b9229144a688970e221ca433586e710fe08ac11d84d50d3228840cb884f1d3621e4288887d1e2a221c91d81711112) (ReplayFast.packedGroup 6 0xe1c1c286410d322dbc5ae8376849b01b43398067049a0b1c057805906820a9408082b1045e2e141ba42c781fe01b433f867307ca0e1c1c1803b25b2471c10890c506260b1c2a6899c849b03fc036867300760f941c38381070609340f392d90cfe471c2aa821106260b1c2a3899c858f0e2c05d8950849b01b401d8067070e0e1410580af00b20d04152810106ea088c55b832301fa196478d40ff853e01b61c38381049a0bf407f81d910f601b20ecc3810c1a0dea036c4f301fe0bf4388824d00da00ec03383f307ca0e1c1c08021002a006c1c184ff0a9e07642e391dd00de4b742b7855b0cc616143a78475058e0ccc19588dd029e41bc4a94585802a006c037820100ce0fc4010838507d60e0c3a4849110ba144419f90f1012205e22c1c11f23c5077617a81dc8a9f2f9c12644ff910a0932279c03b049a0e0c17e8067259a018426cc38509b2125424c852b08ce09ac96d44d98cc61a3a1d1c27904de2dd21acc26f09fd0cce1998902865726044ba8977130a0cac4724333921e241448988db06573c444054327920625d40fd893681ff00ec07f89d685fb01b412680af0cba1a3a158c26504de0d62143c8d911aa1c6c46242859376276a12acaab0ea60722126c03b047b0e1c1c1917714221f747988f550b0a243a10dc21b1382241c47c421b843623b427588ea843713bc27989a883bb0bdc04741d583b200ea0c9c9c912f6271c45888cf05220b8c5384089870e0e140444167810e0c4a036c06d007603fc03689d681ff0e1c1c1858b0afe03fc486415384960b9c48d40ff9eaa273a073c7370416019c1a08223242a0bd455788d701fe25bc07393e911ed032e1f8828480db00ec100806d0e6a082c0658a9106ba274c2bf89dc819701b439a820b0076032c4ee85851391032e033806d050e0fcc0109161033d01b6100803b01961ccc02c896506ba08f403640cb8d7a032c0a982dd0596059c4ab833312d9059e01d80cb0d7a054c16e82e1043608042c181c90e520e1c1c1816711fe245c0cb892f03f623bc7aa82b082cf00ec11e8675070248f44fc4153819600ec10086bd0b060724394821b03aa064c0a982550522059c466894f03ba31741268c4107e21fd435a854f136a0a1633185c4849b31741008675070e0e14343869283bb135405d88510fea07720b3c03b04021af42c1821b019607540a9825505220fc40e4872902ce12fc25d88c90c8e17120b3c16710a21fd40c981c90e52080433a838707020e1435b86b90d0e1a2c2d88641049a10ec1bd866884ab0fc41f282010b06072439484e103260e0c4de88d512ae12fc142825517a60d6c47a832912d624fc4d88ea113a20e8c98b8e4884ab1f5c3fa80bb03bb1adc35c868b0499054e06581d5032600ec10086bd0b06086c0fb867500ce0e1c1c281dd04aa255c17e896d1e36198c4e3832702a605542a789290d720c0425c8e98864f271c34f803b04021af42c181c90e520f9419588f50582205c9f642fd864e1a3417e89c702a6153c35a415380ce219c3b186f902a622dc54e890e85fb08041c38381070a198c91e864084ab032c0ea81930076080435e8583052219f40ee80cb03aa064c01d82010d7a160c33a838707020e1442887f50b4e198c32086870d6e12e4229424da2463c1496441dd819607540c9803b04021af42c181c90e520e1c1c2824d0716095433481dd09b23a7c78d84bb02ce18bc379425584361af40ea824d007608042c181f700ce09544328f3305fa02e426a88b717ce2a742e387ab121d0d7e04189ea85fb253c4ab829102cd095601d82010d7a160c065824d1522095435c85b117cd0ac62bf895284ab12ec1af89bc849b00ec4d18a910afe267a0eac0cb0076080435e858304aa1b9c12681dd05fa268c14886450cfa213c42c87c10ec60ac4379869f03a90bf601d84d90c920a4433e884f10a221643e087f50ec60ac475a86f30d0e075617e82c117a60752379c9610716259a126c675070e0e143338f1b0c82093434384b90de60a4452f46f3849a12e44e3864d0d6e1bcc42f46f985060d6a373c2550076080435e858303921ca41f883e509c21b9c26c824d13451b9e01d825504790c4e464838b119d0956065803b04021af42c181c90e5219d41f883e5152227e434386f90d3e09542708313052219141af816710a21fd475a86b7097e09344644313937a23544b684bf064e1cb44e8838500360fac59289b107461d9a12ac03b04021af42c1867513f21a7c33280cb04361b9c3cc8255244a0c4c48781fd12511e664b683270e5b22dc141835b0faa1bce3e089ae8dcf19d44fc8687007608042c182910c8a19f442887f50d6a16c411040cb8076080435e858303921ca406589dc8d7b1af401d421b8076086c35ec981152215fc4be46938c82191e331823c8c37020c16b45b380de05e487845a7807608f62c5823c8b0727d489689650cba4a241c5899b0e4a268a10dc03b043626f4548835f8afe26da1aec65d2259086e100821b13ea1c94896865f0cba01b210dc1c90e52086c1488283050a277445b8957066625b434682cb06ba1f5c3fa8eb5239e268a199c675070e0e1434f8f1b13f2199c036421b83921ca410d835d1d4a0d7c1618329064e0ccc4a088df12620b8c34f82c111810cce01d81c90e52086c1ae835f06520c9c199816710ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be0478101015202bc073c7351522082c48889dd0b02274a057c08f02020d0405483f307e20f942e885d7015e136c1f88387003e0e0c820857304d20dc450182f5042a234a057c73701ce0dda047c0a900ce02bc04787470e9201b472283732081023e02e806707020e0c04780fd80c60f52047c38107060f5405483f101fa475403380af0e9608bc10083f3011e04747f586a50152019c1f983e505ea054c4f5868f0bb1047605483f107ca136c04780671e560592047c067015202bc1f280fd0e9608bc1f98015023a199414c816706120c1c04785d913d5059e03380af0e9608bc1f8838507d60e0c1b88277067e14449d1411d80ce02a41f883e509b604740b2c0a3147604c4698411d81520fc41f284db01fa0e0c057874b0cd2124c3118067045e0c4c100836b023a27ac2e386072046059404892071dda0bdc04388bd1186053c45f41658042006c1f580a102f2050c328411d815219a40a9920717cd03f605480af0cfe02a405783150e8a019c03284d301fa0a9433983f307e20d641b882bd0e5627ac0a986a51fd6328c493830d023a14220a9c3e5002a077207ec0a900ce0fcc1f282230bae2adc16b40cd870e0e0c4d58f55165902a603380fd015203340a981c90566185481390c5108e059c16b4153819a084405480fd00ba0edc033816504aa4d1c142828702a61b4435f8b750112062c6e98c9f04be020c8468c2a82a702a407e80cd02ca0954143821107e600840d1806707e600840a981d4850f091434c82be850b1b3c108416584220fcc01085e100ba059418a4265844e0d7a12bc1e7065e094e53685870afa27420f3c9b523c226f20b2c05d18da0c4c1008b750b92170c136825305ad0336108806706220594066873f03cd0596108831100ce08a41508b7706ee0e8c1b840cd84220c4406681f706ee134412b83a302ca2dd212bc211062203340fb83770e760b82066c2110622091c066837709a21cec5ba82e08477042c0954211842201746368314842301741f28387002a0e0c1088201062617242e1808f0476095c36886d30c0e2dd42b78c431501095e11d805d04220c4c2e485c3015203f40e482b31e7a0b5a11dc05d04220c4c2e485c30e72211c16b4211815203f4108823b0392314c1638614847719cc6298b74842302a407e8255050a072436886d3074605945ba84d1248a310c469416584ca091c0fb8370815302a40b2805d01fa08ec1438f3d0cc2090c1c38385053e096412b8d7504da0842143c48b08fa3cf439e848903920a1c17e831b0e3618e218dc0b711750c4e7228066847702a40b2805d091611f479e88a7118a02dc4ba41658152198418b825881ff161c4e540a9870201741c183d500ba019c032831309ae122c07e848908fa11c407f81650e820c441bb80a9026105960b2894712b60cac4ab416584760c6c4278165017222ec45b88a706571c6c0e4873d0f5905964d388ab12ea240c4cc82fd0cda0cb414180c703921edc39e816506e6267a18dc32b017222ec45b831b114d0cae4d182fd09a90c6e38d84d486270174245831308fa34c218ac38107060f52189c05d08fa047217ec9a713461c6c4ba42e1841a2cb215fc6730caa3faa12fceeb12ba097c4a242118d860722106c387070215720f3c22f06ed075e4a388fd03f624ba0eac06706323a5a07ec06707e6008407e872922c2067c0b3c5c91e5103f602e80671c8a03f407f835d165903fe00a801b003e0e0c138820119e2410207ec6550e4e0c5202ec06d00ce03fc105805d015e0164080822f13b10176036865500ba03fc00a801b0d0a01bc0ea405d81fe01b401d848701fa059c0eb85cf0b9201720ebc067015e0164111810082cf03f403683f307ca059c32a86570bb103f607f806d03ae03f402c865502cd03f60368487041619cc01d8387070a0ac43208ab70caa03f20ebc62502cf01b415580ff1ea1054e10681a481ff01b486280fe8207040c4c18153128d040e081895905b224aa081c2e1123503fe1c1803b00da4b64339810316ea0e1c1c2867f0c8203fc03383f307e20f942ec85d101061cbc3528301057e049a081c06d0ce60e0c01d92d9070e0e1433f8641259a03fc03383810042005400d81e70aaa040c0b3872f0dee1bec493856f010627ac10f820d0b65059e1c3806d0cfe0e042aa868301fe019c1f983eb02ce08444f586130106075c131824da10218120ebc1d700d908460368067044e08b40ebc29f05ad059e081838700da00ec1c1867f070215540f392cd01fe019c00a801b02ea0dcc4938459010612144f58223043e08343a8806f0902075a081c38300760e1c036867f0ce64b641c2864101fe1b0c34c86c10262019c1f980211efd03fe036867300760e1c1c083850706093432a80ff0e724b643208b750d8208442aa805c81ff314c189806d049a195407f867300ce0fc41c38385003e1904896869902060bf43648ab702ce0cac18d822716ed0cae0e4806d02ce185423f84e482cf01b432a803b07ca0054187808f0422059a17ec06d049a0cd4126806d0caa44b40e480ff06560bf2272c05d00750cae126831300da195407f803b00ce0cac79484e486570e0c6e983b91ba10c4e036824d0caa03fc62983130d0a170c2e482d686270724036824d0caa03fc89682c705fb1854246847f023a234a163c6730caa) (ReplayFast.packedGroup 6 0x17601d805d00ad023e01d805707020e1432f84530d823faa036c03b0702378202ec6f702e900ee033803b00da019402e406d862a017202cc2131a3500ee08e806d015e00ec02c848916590166054808f00b201b44aa811d070e0e0c3aa87510cfe030c2b9856f04e21bdc7f540c3938a463c4e740af876e0172036c06d02f2030c047806d05a619cc100811d01520164388867f1fd61a1c06380cb015e269c4ce8903134a25d4464864d051a035a057c08f015e031c06580a900b201b4100867300ba19fc7f5868705a611dc38885450c9e03344bb89b311960a3c06bc2e314a1033606580c7040201b433980a9011e016402e8381070619fc7f5868707aa012c23b80af0e860b4c38880cd130a0cf40b540cd851e28fc3c2878711461fd446c82e31d69032e054808f00b201b43a180c71ab202ba063c0a907e60fc4047806d05a60804339805900ba0e041c1867f1fd61a943a1847707aa0f9426d87110196031c0b389c1137e26a451488ec818f02a40478059070e0e0c03682d30e8602bc1f883e509b60e0402e83d507d611dc28583f3040219cc33f8feb0d4a032c06680d70ade182c2b981612306086c0618711134e240c4ba8999064e24dc336828d018e31dc2af41678152023c02c8387070601b4169874307e20f9426d838100ba0f541f584770a160fcc10086730cfe3fac35280cb019a035c2b7860b0bba460c10d868701861c440b386ef130a27844898943097607ec71b416790e220ac21f852081af23c44e989d5133e29844db40cd815201741c0838300da11dc04780590e860b4c1f883e509b60f541f982010ce619fc7f586a50196086c00f801b015e036406b85610152023c02c806d0e860fc416983eb00ba0e0c23b850b0d0619cc10083f31be2159470681f30c09032e08e80a900ce0fcc1f280f500be028c5bb812d06021762061c31300b902be054808f00b201b43a182d3023a1c4402e848f08ee120c45c88af117622c445688ab0c9e12ec451868910be151c359406d823a019c1c0838300da0c4c1ea80630326023c08e857900da0c4c066808f015201643a78a91015e01b408e80c308d605c2061c08f050601b41c0838307aa012c0338063018602a402c874f019604740ec40cb8152023c02c8711019629c442b82c305960b8c3b08a3f0d2e258c46588eb0d3e0b02061c11d0152059a057c06d00ce0e041c183d500c6023c05480590e9e10ec05784930096047438881c90506030c42b923503b3094c48740c390561d84054808f00b21c441c2838301ba030c062843f08ce23b42738520839301b4033838107060f54031811d03250336036806707020e0c1ea8063062604740668193916e22c42c3889e819b01b40548313023a03340b3c91103922772066c06d08fa0c4c08e80cd133a268c2c38902819b023c033806d07020e0c1ea80a900b214b408e83f307ca03340b380b912ae28e40ee4167816e2352066c06d07020e0c03383d500c611f40b38851016e1fd4054808f00b2012c189811d0e2210fc0ec80cd03250766033806d07020e0c1ea80a9011e0164296811d0e220fcc1f281d903bb176463641d984ca3a642d882c30d71059e054808f00b21c4491a80cb13490476054808f00b20e1c1c090c50ab601b43318665023a1d5424587c6823b431403683b7070e0e042ad86650cc60dec29f80a9011e016403383f107ca0e0c0ec83130c0e171c86f83d52046040c031811d0fbe059c18e832520ee1d3c238865b03ce4aac0ee41e780ce008407a809115ee04a20eec0a9011e01643888383066623740fe8a2b029e254a0b3d2ab1ba50476862806d00ce02a4047805907020e1c2ad866307060f54031852b09261184311862b0cca0c4c156874f0e0202bc1f58fdc819702a404780590e22191414b867d0522229a047c3870702023c06586630ab5032e065806702ce082c3a2806d06260edc39a811d011e10ec1f883eb08d6142c0ee8107243e21ac0f382150c3635e210ac1e7011e10ec0b3820b01961d1403683b700ce0774083886b243e04741f8873507d611ac285831305ae4a9413280830c0e36220f3c0cb02ce082c3a2806d06261cd408e81e683bb059c10580cb0e8a01b408e83130e6a07740f3c25702ce082c065838300ce08bc1c3856f0c0e2dda0eec11d07e202a41f284e103ba0e0c0b3820b01961d14036811d07e21cd41f5808f08d6142c73a8f7b1cf9077608e81670416032c3a2806d0626008400a801b003e079c25f88d5158203362c388bc819701740ee80cd011e047402e8067019602a40b3820b03ba1d2c1a08383042a088c186821d06e209a479d9040842b0fcc1f283870702175c1b740cb811e047405480cb00ba07740664211861a3a5a0eec483011d059e04780a902ce27740bcc48300b9059e054808f0cf601b4189891102ce05e40e4c587139105e61c083852099059e04780a90cf601b41898911070e0e0422685870ab6272208ec08f08fe11f40364101861a3a62057c493193a1942047c0af011e02a40808737041604744ec415382a6269446b84bd137d040604780af02021cc439a816597ce03320a9cc5d201a2322080c3410152072408e8c6f0202295410c894a823b48ac03340af815202bc073c06707e60f9411782230bad02be04780a907e60f94080806d062602bc0e380e70bad)) (q (ReplayFast.packedGroup 6 0x39e03680350076015c1c383830c0e15ba064c06d018e023c01d80570eaa2a443a7406d818e023c03680610076015c388806707020e0c4e889d312fa191414883d50cfa012c031885711661d8434b8a3f11e225ac4d640c7811e00d403680a9018e25f40648243048a254c1628968819301b406380c9136e00d401d80570d960fc41c083eb16ea44b433c8fc313aa26b42758c8a819301b4063803b00ae1cf44e740c7806a00ec02b82251149023e01a803b00ae0e0c047873f044a031c1318f3b1659031e01d8057011e1cfc03689ce811f00d4030803b00ae019c07380c70e6a023c8ed9040811f031c1f283f3006a00ec02b8735011e175c39b867500c2019c1c380150036007c1c1856f19e21bdc13d827104d23fac0b5816117fe18f2063c06100ce0e041c180fd006a00ec02b83870706031c2b7860706e5031e06380350b6201b401d80570e22019c4e889d313aa22cc4a986450d120a5c05a885111a21fd435a86b305860b9c25c8e991249031e1c1803501ce16c4036803b00ae1c441c38299011e181c3a4856f13a2274c4ea88b3136e19143448297109e21447b487f50fee1ad447882c3067e0dc2047c29907e60f942eb8307140900d6030803b00ae019c1c38381070605941ea80630192023c115822106de00d43a481610c7900d61c0816500c200d4047838706de08841158067062600ec1c183d500ae15bc305815100c617745488ea10e22031c0eb832709aa213c05c8f6911720474450408f81920594030806700760e041c1803507aa015c1c3856f0c16018c33b820101fe054c0ea808f0c79054e0b280350cee03fc75083f300423fbc04440ff80da0594030831300760e0c01a8057070e15bc305815101fe058c0a98a3682c7031c0b28061062600ec1c1803500ae0e1c2b7860b02a217745488ea10e220a6c0b1886f1e6619f4148857882c700ec02b8711023a250c499832d22e1047601d80570e220474344917e818f0594030831300760e0c01a8057070e15bc30581511d42031a07fc0c900c2019c1c0838302ca00d41ea80630096005400f801b19e209d4134803b00ae0e1c2b7860b0bba2a4475083130e2203fc48789dd116e277c49f82930d1245fc43787890d2e23d497c8e671b3103fe030831301fe27242c3891081ff0184033838107060f54031803b00ae0c4c388864501fe19f414b8295113d03fe0b280351d4201841c1806d00ce0e041ea83870ade018c02585dd1522058c07f90ca82c7215c3b0884f1ed200ec02b87110d1245c48bf825b04c2037445040c982ca00d4750806100da0c4c0648be7215223ec2c3892282a300ec1c08dbe806b00ec1c0816500c2019c03683b7070605444928227006a386c70e83c119ce028c56c8d48806b01b44e8816713a619140b2815100c20c4c48582950cd600ec1c083b700ae1c441f883e5070605c41a787490e6a26dc4ea817911a2138425f8e511cb6321c204842710061fec3da87ed040a0ea433e8163066e00d43df417980ce05444928227042105c6036816700ce05940a88925044e0184189890b12fa07ec49d81710be6184a0b8c06d12fa274c4e889d5065a05c4171901c82e301840338925076e00ec1c0838311a2020c6f08ddf1eea34e20b3c16500da0184189890b0456094a0a8c0610626242c5f38151138503d67b9808080db059c07a806d0ac201840b883130b8e40020b8c06100ce324c647821f23b505ae1f983e50cbe198c2e8416797ce03d20b0c06707e20f9426d810082a724440fd8982823b244c0fd898480db01b407a4103836e2bfa07ac56100c2094c189890880db0e1c1c0806d01ea156c332814f12ad03d62c0806c815300ec02b86d3070231e463d8b7480db0184033838707020e0c18983d500c6227c2ad86630cca240c05c88fc80c302a401d805700c201b407a87450e860b2207ac0a9070e0e0c07a8f5502f61f7411580f5015201844c9803b00ae17ec030899301ea05ec054838707063d543ee83810b9622144a4828b123a2654173864500da265c3448067045a00ec02b87110cfa21443fa8a9d0d6a0a7424c406d80c202a407a8067045a00ec02b87350e5e1ccc54e857680c302a41c3838301ea3d540bd806d0076015c0338381070a47041df8061023a1cd439787330e521f7424c85cb0cc6221478d8103063a390208ec0a900ce03d41168383070e3d541f983eb023a0aa40a9824d0c25054e0a9803b00ae02a408e873907e60fc41008381070601b41df8c830cfe3fac352874501ea0f942ec816105f648820b0c03b07060e0464183871eaa05ec0b0889d1c8105864ff857b13a6254c16e8fa482a7431408ec38101ea02a40bd838707063d543ee803b00ce4704030822d09b2015a07ac0f502a604740b0858b20de27420b0c6a9121d054e01d838300ae02a408e823d2046181c5f3411d815200ec02b8711070624044c9906f0b0e263c4c68ea11522408c49a89970bba181c19b820d044226544a491711b2221ba07ac0a90076015c3a282d30e860b2401d805701521d0c3a282d30e7219cc036820107e60fc41f28381002a006c1f5838323820efc037867f090e11ec7f590df0a161a947288e5302a6086c07a8b7a81af02e44a940cd8cfe3faa065c1bb0101031e487893f03f62602057c67917a902a64c8803b07060e046ef83bf00d9) (ReplayFast.packedGroup 6 0x2ddc0ba8db5000e377c6df8de919aa0dfc2cc80250072022c6f1840123d2445c97790091b9e04ac0d38107015a01dc12781991bca128c30f87f922a61ebc3bf8797017a400c87180d9059604cc03482ed1fe9066600a840125de107425281991f1d022e1bf808b02564e2c7f28de51b9e127497e92471069022e012859900ee421c24f88350ff228bc3cb8dcf0386022c1f191fd1fa5064e0ba8193005242240218df31c22184c2ba92708327064c5768c6d1bcd064e6da8007263633520bcc49f093a04ac9c58df082eb001c0518cd119c2335c0ba8cdf278a33540bc8cdb26ca001c051802919ae05e466d91e919a606c48b587fd1ee243cc29f901a82f30dfc42a85990ffa1fec7b89087145e04ac0bbcfe519a505d605181c70b4a2cdc003840319a2338466b8575031e060442a8565077e200c5748b2b0eba06a430b858f19a614fc36985d882e7070c9dc417183e21ea457b416f87be179a0b5c677269d059e9148aa1215505966408d3e800f452c00341638286363a0a8c607273904761ab820881fb458c6e34007800e0f2c07e8df323fe06fc69d40fd82a237bc0c183cb01fa001c2cf860918b2374408e8d3b036a47ec84c877b000a1e94983411d823a377c0038153839a459208ec1511bde060c07e80070a9a2d9c08e8d3b22ba06d46f98ab91ba1054600a8183079603f40038c4f0316054469d91ff1be618240a98ddf07f607a420f8edd02c244fc0d3807d21321dd401687fd0142458c2828df082c300541fd9071185207a420f92291dba2fec34a8f3b220a09ec13482750966015a0a9c3cb02a2423469d4151837e001a08fc80522c5047607e800720c21fac92f8771005a317a080c11b1ff503f600380fd1be9001e1e5800681ff04cc0a0802fa0aa04aa003cdc102fe012c0038df3035a44d46ef802f1a7600c605590991df203fc849402f802a37046f981ad00520ff42a4802f083e07c42d583f7031e00c48f48dd100fe109c3fe88031ee21e843da80eb8b76057c16e8208806337cc6e081ad005e37bc01881c31ba201fc3589311084d00c62d5851303422b9c0cf86a301ee14dc5508557272a18a425b402f9b6a37d41b68426800f37040bf804b000e00bc69d80ab035642640168f8a805f00540038dc1189e012c0c58403031e00bc6ef803101b7112c53c85530aa23fc476e4031805e377c0bf8def0062069c0e78dd101b637dc3038a0d0106046454140dba63e0d5c7e34031989e062c20f84030b3e07c459786f515ee177c93d8c0b05722a8453c860517f61c2a017c17f00960e24830854d278e0f543f48b0f16161d7430385c30b2a37dc38f8b12800f37040bf804b1b6a37d42d292851a76071c0c7931b1bbe00a482e80071bde4e446e882590352303a003d2851a76071c98d8ddf0a2605fc8b587fd0ff61ffc3c887a10eda3b8402a80050002000c003802f0062036c0d4930681b7041c6268c491ba2047c09580db093e03ac80387b906621a42047c499011e125a07fc1d3080e3dda07ec1bf0bba292c0ca83cb01fa47fc6f940fd8bba292c50987fd0eea01ec07e8195036a3744177939a81fb17745208a4a81cf1dd43fe8a1281af156485540cd80be4e1467040c98b4a0692063c16f1e75030e3c192d4815334e47d38de4811f198c374408988de4f6a036c1c31df9019e00a910d1fb23c82032c01502e605dc011406384ea01243874061802a2b449ea870a80bb1524118885480b3195c2278bb080af051c6c7403b9efa04aa01acc650ea9008602291730832074c31983b4803f0f3c553401ba16e067a00ac03b00ae018401a801b0e72120c8628015003e272432989a4803f0054327864d1339006e00a8643006a19cc030803b00ae0e048ad8feb0036271439586bf0906276432789a08037005401a80610ca6120c4d04015806a00ec02b801b002a1cec39c897e802b006c01a80610076015c03383f307e20f941c08383003e008402c87470e6205d424184db09a618f408085d7156e00544938e55179239aa02cc01b1306008401a867300c200ec02b83f107ca0e1c1c083850706120c244867f08ee136c4ba89790ea225dc21684bb1e3619c42218e511912321c4ae88071fd61a343b2805d0ac615bc4be4021806a018401d805707e20f941c083eb09121d1439789791306120c23b84db12ea0cf428584bb1cc9007e01a848f00c1006e00d8035050e018403383f300420164032801e80b300d401d80570e4e1ce41b9834f018600d432a82870ce600ec02b872b0d7e02a42e7808904bd006e00d829f0069007e02c81a4803700d4030806700360c4c241806300da089c00f90da80c700d401d805707e60fc439782010ce619fc7cf8fea803f018401a806709060c540318313070e01b400f918323d607ec0a8406d806a431416b401f80c200d4241806700760c54031831303f244242be89d312a60b7470a401b806a0184241848f0f8d005600a801b003e018401a86250e5600ec03383810706120c24780c300ca342468088b51342159406b401f8076015c1f983eb27a5006e01a867300c200ec02b8067070219fc3958feb183201940614015806a19cc01d8057070e005400d801f07060dcc678856f04e21bdc066403580c20324063808f0076015c073874d070601b41f283f3006a174423e867720461bdc24589f90f8d))) (q (q (ReplayFast.packedGroup 6 0x1694198433380322a2a198c1c517250cbe8828396865b02ac50641f387f6167c0f940f187f603c20e4c3ff0b3e18240f181c11d5a493c61484370cba2a840a681c88657043c6eb432981d20422193c52d236907260f193f7039217f218dc6d51b410c5655085fe86273cec302410b815a042c0604309887633f2183c6eb227d0bf6353881509850bee35893211f290bd62518b3b1ada3e9a147c80f051e20da176c1d1143d0b9e8348396820b02c408242e39cd227a2170c7050c010b7624e85191fae2eda16bc0a523390b4e09287f085931754163c5d90da6185a15fcbfb20e10af608c81a9049e055c0d4824f20850ad61d080008567099c128429d860a205a14dc3d514110a5e0d68b44852b12bc06d4293883a30c2148c5f90e990a3e09986eb09f5084620f8210851712ac145428d8b4a07149bf428b8246231a143c59f20fd0a1636894091cdd0a0e252841d01b509de38b8a5c84cb453426d42638dae4eaa130c6dd039e04949c6425f856e2e4c0d180912751097601c878c82d707a40b541c98836082c0e4425b880607340528fbe84af14fc12942558266420a129c4030b4a3b62121c55303b908f60098a8a8393106c8dd8ed501b503360d4824f0d5e0bc2003c60b26d50006000800719ae017602f805c80d3106c0bb405d8002001c66b805d18da377c0e48001000e335c02e8c6d1bbe37cc6e080cd04860f6c2058df1000e000466b83d300d234ec0d58f8710961dec3b98df71f0a3afc29586fd0b6e14fc11e902884870004066800719ae01746f9803900d234ec6e08f8718c61dcc28c8ebf048637c2066c00100ba37cc0348d3b18ce37d202ec0011b8201a469d81ab000e335c02e8def04a607546f8840b0199094e03480011a7606ac0038cd71b6a033690090131bbd017603480011a7601746ef83c5211901761fd80070002335c01380691a76313c0c583d320520e6421d8447109a01746f840018002017c0664193838210da066c007077e01a465b91ff19be00040668c130326062c9968160819b001c0668000849b02b40998b3c848b0ae40d140018002064c003824519a2404c60a8dc4848b4f24000424381fe20da11ec0ff07cd005600a85c084630054696422f802a2f3a115c01520a1089600a8a4284430054564416d802a05b210ec0151db9086e00a854a843300546284215802a43b2109c0151719084600a87e4841b00547cb420b802a1a520edc01518f905de00a910281d7005476f40db802a0fda011c0150045017620e89fa8003000403480db0bba34d40d683bf0a92060442a817700ba1ff440185671ee21e843da875d02be03ac10182090b2a0a2c194872106b61f6c0ed400181b601a46a28599000e32dc0c9840906fe0efc2b288550fde1ff440187fb00020f8442187ed0bca178c86481d309e2350482c81410256421c0fdd0131a7d07e615a81ed034107669ad8fd513d9036e0348d4301b6167c0348007196e064c1fd8027184a062c0ec81f3838a41740eec015038a302c2cf841f1dba07c493d86f5249e0ae40a68aa10c821814256806083b301a40038cb70326036c1fd81d7802a167c01c841f1dba07c441b90531f9a2a842ff86050c0e0d34282806081b701a469a8d45000e32dc0c983fb01b50666005812a8327064c70b81dc8327001c0c981d7000e066466a805f032506660ee81930332017c0ec41e798d638220ecc3b9000e0764304859f18b2423466d419383ba06640c98de714fa4f2a0c9c069033207741df840903261b740f392851b7d079e0f381a72795079e1c687fd04b9064e20481e71b7e06ac0c941e7a65e401408b8dc483bb01a47bd8d3883b3001c0664199800e06647bd8c9083af017c66f41d5802a3f620ccc069077e06640ea84091ef6064a0eac1b5035234d20cccd371b7a373c0d593ca8327424c69c41798c164a620bbc8550a924c420bad0131b7d036e1df916b0302200c3ae88390a7e03c2045c43f098902169f881a280d306fc034808b07fa02140b98efc810b022c00380a3010a05d406d8cd282eb00a48f440db800e028c66b8409011602149b2818b00d2304c06d8cdf19a2109c40187b50ffa1e847b88171836203ae2a4818101d5036e00a83fd01b5021600380a319ae022c0348175025605dc00a800700d2022c0518cd702ea04ac66d8cd107fa107c0bc8cdf0d6206c43f280850936337428c8bb70ffa20547b88171098505e600a800700d2022c0518cd702ea04ac66d8c1300520ff40c58edd1da612cc25a8cdd220a0e7c1df843b023229ba0baccdb02ea16ac0e181f103420abc8038795100221520baccdb093e10246698113165e337c08186b110360edc21387fd102a3dc4264817190d216ea045c06923ea022c034800719aa05c45bb408b800e028c66b8f7b19a901a60ba819300d23bf40e1808b033237440bc81c9a02637ba0bccf0b020e3bf40d381790d620f4c40d4199811601a4809837f011605d40348efd03863c2c08381a7032606640e48dc51b7a1ac497d88351076421c772812b2716279c9328dc68393064c0ba80691dfa070c0458199034e0efc2b281810a92163c42290f283333c2c0838efd034e381c6ed86b124de4e2c706849d0a32206c26383b7264d022e0ba80690052010c0c985b1000e33446708cd70c26063c2ba856503022caa034c1930b62) (ReplayFast.packedGroup 6 0x167c69e81ab18a637841fd924d2506429c22391050d3a0ea4407408980be370a02ec02f019a37b2017caed00ba446401781fb1ec6022207ec5db013502a61db9162811300bc0fd805d254603f40c5803900be107c2cf83d1208a3d7402484630256371c1e2907d0fd63c0c3be87ff0f463b046de8dcd0c0e1b4c4168281028e0dac3418291184500ee2a683c5106500be02e911903f6017407e802f035600e402f8fa103a63bc4099812b07a23d740248463028e099c0c680a907f60224926402f805e017c0ba8dc4805f07ec02e80fd007642543b98ebf1f42074c7788133005d00ee25c805f02560584211803b13ce127c3bc83fb249a3b9480841fb80ba446402e80fd03f628046a041fb87ca07ec69c43e58972350469c83fb249a10ec04393a681fb0a6c20f859f00020fcc9e6805f08460f941e28c3d0fd63c0c3be87ff212a03f46e243e587ca34fa211cde31b7e34e4207cde508134ae484a4407882e064e0c983a287ef141c30243f3807e0fec5ad83f3214d0c1620181cf23c6167c5328417070e2ecc2ec820b060a12dc21a83b50bde4fca1f9d283079e0eb488343f18a5a17aa1f5c40b25650f9e61e8f5b23f50f966a083e1878a2ff2059c0b300450f0e0128582878340c43f3808a877f15348674347822e0d1a1dcc11b25650e8e30481c127ee3c847f04157849e04540ab43a1836a06ac6de4373804e0f4c2238cfc868f146c24e91948187093c8fd842301861dda122c1c504890cce0c081a91dad0a6e1ff829a85e710fc127815782ae0302066c2f301990c4e65385d281db167c7c581c50665033607680cc853712ac10e41d787fe096433386d709c503b614d82b501da076c6a640ed8536075c07681db8b3e07c48698b2e81db0ffc15a859f1982076c6bc83c301da103c3b487ed16a2084e2b08067883e167c0f886050bfe181c0338213069a0f5a0ebc3a1083e0ffc2cf81d703e20714605828d24f62cdc1098312866f073c90d429b8536033419b82b52026378219bd0bb056a370a14dc2b51b860ad466c8079015606ac06683a102fe063c14d803307fe0ad422583c300a61dac3ba808126a21b7493f81088537470414d411d8f7a047218ac43d088214a2183c51b1afd047620f813301220c1c27c40cd856a047406682f31c5d05868c4812a825f47ec9468dd2823b0c5408e80cd048e0e840e08160823b033415a85b1025e3ef43bb876d023a3ffc675411d862a0e8408e43158b6204bc15a8de10776423208ed1f90239033618a8373019a16c409782b507860cdc1a38d1686e70dcc18ac3a3066e03342d8812f056a0e8418a83471d56345a1a3c3fb043a167c20f83a1056a07dc1b7818f101e07c434e85ff15422a2c0d281c5068e1e7c6e980f702362a0a19bc0cd0742009c1e980f119fa111c1fd859f083e08748fc91bb17e21a748929107096d0c5620f859f034e07c418a924e823b009c1fd8336819b04742d8812f0786181c10082b507420dcc0d583a91842345c0668fa11ba6074c0f981c520650ea6078853f0b8e06047d08ebb03a64e1a1b9c3bb056a378208ec5b1025e0e8c1d482b503ee0dbc30381ab06e6374c0668d171d06093c3d9811c819b0ad475580cd1a390dce0e282b5074208040d583b90b3e0dca1dcceab18410ea61d185b1025e06ac20f80f10b8e0f4c10083a9201615021d4c079258a4caa1d1c5b1025e0ad48638de0870f48f49f784b70c52156a1c2d3ef01b50af63c087a1057903360c08119023a0d5c57d80cc870715340c191388703441c06d412f825e0ad46fe43719ba61d7c6e1412f825e0bce1d08166825f0bcc097436f8306060467542f3965e0e840eec1cf070104be1b782f307f604bc0ee8243838a0cfa0eec12f07f60e840e281d6825f0ad46a681810b3e107c85383fb1aee30ac61681dd1ba604641278243031e29dc571812f04b2441c85a4243804e417412c8131150d077615a83fb185630b42cf83a10486176436c81dc84870fec6158c2d04850bce15a8d771a9a167c1d08d5f259641ec3f487a51d9a153417981491ba60714545436f834e0ad41d0836f06e247dc8b28d7b02c348a433b816086e30dbc15a83a100be0dc41bd8383014a0f548e08e5f0a9a28c21c1ccc71e6a35921b8c2b504b634f21b7c37106de0ad41c18e330706069c15a8e7f0b5607c407682970dea2e4c3b582af1ae236da1c1c1a707420e0c1c082b51a990e0e0d382b507420e042cf81a7185a30ac0d48dd306e72a2c00981f286df0dc415a83a1034e0e0c1b9836e8707069c6bd83fd25de34621b9c1a7070233046168c2b004e06a40f98dd286e30ad41b9804b031e00cc0d382b507420f548e083711b8606145048381278a397a1c0c403043a167c20f81f1188a2cbc8058a8b03ba2e4c00c8aa10c52189425b88370a0a18121b9c1a707420dbc1b983811a3231b472f4381834e100c977818f1a060f548e08c21183e345c0d481810a9a10fc6e98b0b1612198c0ee4373834e35ec6af8cc11aee167c2a68039035220dc6e981f102662e4c8258d3286e335346af8d77087e41b21b7ce3319d635341b6c40325dd0c6e296831a86bf168c7a7435d836636721adc1a70a7e43e21acc10914d10d061ff929e867f02ac9dc433d8e0616a2143c3ff0c0e0a1a14ac5a3052901960328cf0866f402c0f981d68663)) (q (ReplayFast.packedGroup 6 0x4a041d1412d8a9a05fc0d48b66823f00bc66840ed808a465c23883b4819b336c66a83e119b902d605a8afc80cf071c95d402d965e000a002c34d19c9000e0018005005e00b40668d6b1a1a38940d5807d0eee3c0c8308e4f192e32542cf806703e6071411e4067819a35ac6868e25035601f43bb8f0320c2393c1fd833e805b059c002c005005a31141ff821d094e12a49518066805b00b40018de0816b2c7c38b8b20800b001422c403b86de063c1964005805a000c0028d5f082e167c30491bb016a00ec1fd81f7048e047a05ac02d000600146af83fb082e167c30481f7048e01140f480ec800b00b4001802f000a340c1fd81f7048e182420b859f008a07a405a80ed9d5244fc1a68290800b000c0168183000a069c0da8dd30c12105c91481e90ada15a4778913f026604b405a80ed0a0e0fec5538e5b076e0fca096c34d0c1200bc65385d3185248fc312870b251a4dac0a3826b032100160168004807707dc12381fa800b105c2cf8609237607dc1238003245207a42b48ef1227e0d3400283b7154e141c06a81471bc20b9c8534005800600ec304841703d244fc778834d026648a42b480451f72060c1f9800508a6396a01dc609082e07a489f8ef1069a48a42b480451f7203b4002c18300fa1ddc3b68ee1000a3aec29f803a81db07a477880b502820fec6d4403b8c1200ec0e583128077167c30491bb03ee091c6e992c31bc20fec853806120e21744365821f02ba04b4541402d800600bc076802d082e064c6a68151035200ec6e9415199820f241c1412f8a9a44e2016c02f005a000c076812f19d606ac1b7854d07fe167c75d814904862a2a097cc1f043100b60768eef0a9a0f2401640ed800634f4017800301da421468b40ed81da000c2a690610fd61df484a928b1c5d03b6001854d20c20f243f590c10efa04bc0b0864a805b04248604003805e033401680ed197e3074001818b050e33a484a87770eea3c0c3fe81d5187a4514680842902a2343a143c47b01db00bc076802d196d084e5008cc4839312a4253806681db105c07680030426139c0e48eef005e0edc553804508c602ac07e4213805e03b41db8003005a062c1e28417075a0ffc10e8b9d03aa12a42538ff11a0e441422883968393101c001419383aa064a076c0031dde00b41ff818b005e4a8c10e821903aa126c25484a701da0724205818b250a339c88282871b9a14741ac41c9800600bc0c58219005a3bbc0ea83ff043a126c98e80ed99de333c7d081d31de204cc5a3402d805a000201dc0ab01d900b600192a303160ffc10e84a9094e019c0168d39140200b400183ff03164a8c10e81d50952129c01d80671ac500ee1098862805b0f2c01d800307fe0334016840b08c2072410e818b212604740d383a118e2386c14dc6dd185d00b601d800309020ffc066821d0536075424d8daf1c5242547d08fb10ee6074c0168ebf211e3aa2240c03b08f7000c0e4c18b039100ee001840700760f2c20583ff043a062c951847b023a424c0d383a10dba30bc6df447b8816167c23d81a707422f8c9bf447b88162b1a01dc00307fe087425384a903aa062c95184070b3e060c01d8481079611ea240c1a703560e84710910526fd11ee0018407030645a429f828d000600bc1ff833e80cf4414783403b80ce158401d440783aa101a10cc4170b3e18248dd83ff008a48a40f4821d1f7215a477884a70432391c848866f0cae175c111852d0069119e8d2921080bb06142c74003805e000c02e8cda88a70fec05ac609082e114a02ec05d016a1184205811d03060f2c0018001005e119c0c783e51c3d119e02e80b508c2060c1e580030002182427384170b3e01140f48fb91de244fc1a68de307f6018440c8dd5079a06d494e8131151a087c53d446187964c7205ac05d0006000405a800108b300bc78440b5816a380c30484170b3e07a4778913f0a0a429c6f1445383d208747788505227d000e02e93df0005056e2058bba80070174000802f0006056c78444379f42108e0e9911c82b733740f48ef1082e182489f859f0eae14140a08507214e058455387770eea0edc78187fd20fa4c7c68540038002017401780030a3e056c78443f38222127c7dd415b882e062c2cf860903d248a489f8ef10ad202d40ad87570a0a429c6f5415ba546105c2cf8e0f1bca0f3437b90a7154e0b9c9d2400380ba00040178f0903060f2c20b859f0c1207a489f8ef1069a000c1fd90a70936141456888191bae046c0da881d21321a9c00290f70ba1000e0f48ef10266060c1e580b51bca1d5c0a081610ee61ddc3ba8ebf0eda1ff4029931f000646ac6d540b583060f2c830854d204a1fa43f590c1000a1e943b8815b016a2ca202ec05d1a7d0a46148806085cf0fec1c084b505cd0ea622a84f480bb0004017805d07510f9605583cd1411017678484170b3e18240f4922900ba3bc4300856107ca218c69c43e5a14e14146a043a9805e32da15fc1c507f6177c927801307310a4640c81fb87f6167c30491bb1fc207049fb8ead0702369a08fc1cb057d04761e592848113102c921405d893a146420581e90c1201741e5802d22c63ee4754811d0ff5017662f83cb023d00be576802f00ba0a6c0ea8d3d1bf604ac02f8dc3035609547d3405d805e022402e8d3d03560efc6fc405d805e017404492a3083e) (q (ReplayFast.packedGroup 6 0x14bc4dc81111bae0ddc0ae41118036380c38882871bca043c20181cf03b60f0c0b4812b020e127c409410f803637ec046801b000635047068dc71bca06ac2069200811b043c08881cd07fe07dc123801b0e22000c7068c61066e0232087c01b1bf6043c088801b000635047068de518c2064495b8dd6832307dc12381cb0321043e08881f7048e006c001810e85970f1c95541df8dba08743398264821f35047068de518c204ac20681df0a2e09946eb810f04f34a4c03d426587fe1b740e58c59255a09920efc44906564aca088c711050e14bc1ad811083b7006c0018e0d1bf6380c6f283b919b90446088801b000635047068dfb1c0610341ac82ef1bad0446001801b0e220a1c6a08e0d1bf6380c095840d0221075e36e82eb066e19cc388826d04f219d41bc8f0c83230ffc36e83410246486c2e9859d0cc642fa090d1291cf101a638883a317f20d3c7a192331952388c119401b80d21c440018dff0dda0b2c1ff801b1b8630cc6e9837706e22f0438690772612076a00dc06905960ffc0018dff0dda1c446198dd30322073450e842b07fe07342d285d70d8a094c32e801b195a077c84d879f02422b340eb82e483231c440018dff0dda0b2c6198d3d038202966e983ff000606d4215408d832a0294166808d008a04840c842cb8e2214bc14380031bfe1bb41d18bf90e1a41dc7a19233174a2fdc165927b1ba50d1e9518c9a80d31474000845100d1095e98487070d3a036a034c3f1068e07dc205851d03161c440018de918d201a419b83771bb60d5c51680a304ae3382034c0030a5e381c2058429148e1ff405187e300d23382229c15d1bb50fc61a380030a3a00041f8845187522e5a1f8c40b0a3a312c6a2419180be10648b98e7901fa07943e6826b032208e219bc337024a073c8a684c0868f0d1c00183f10006114a1f8c40b0a3a00041f88ab286b70294523434780060d1c228835b08a7114c6e5435b8a3a000c02f845306b50fc621483a988320114376840b0a3a0ea21adc40b19c20f1c1f8835b2555114e376840b0a3a0004022841908520ea63fd83a90bd21ef40e985611de246c41da4449839610a495987fd020e1f8c2244451868e1474619840b1b9e4ad42144449a15e489c26043478a3a1c44001852f068e1bb421acbf924a63d0c218c2e119510d1e0018de900060f141a38e068223044495941db9e86099c89e81da85b30b646e943a98832011428e84130dda200c3fd85e910861ef42b08ca1076a0f7c1d4442b943a2daa20dc11905b9101e08d82dc87e30f1c7bc43c9a3f63bcc58643b9878e2e8212bc3c704ae4aaa1d1cbf924a62ee21c1ceb902bd0b6635782d886b3147c1dc42e585ca2e521a4cb8f029e2c7202cc05914a90cfe1fd81cb25290cf60f9925304b50cb602e832d0e4a1c74602432d80ba2f0438c8bbc86472eb45ee871b17bd086650f821914590c86740851b1d0d059e0b392b107690b86386870704ce18947a841f5883e07d41704317948e296438c8a5c820707dc081431388360cf2142c52d050906262088188860f18fc18342778e2209da08fc675023d02161fa808485d30ffc6d8427184e20ba2076c41901d909162d7824484c70ffc131405987a60162183c63117b50c161fa844885ff000c9ca42258006429201ec03d04490ba613d89f0805f375c0178dd285b3046c40e42d58c4e18d437142d189ae14ba166c0011bd9076e1ab81da857f19d434e8641086a10c424a429187a20fc2143c29104ee0a1c6fd429d882e00fc0b383d1009249d210ecbf5043a2fda0fecbb916c607f458e4047882e01241d680468523079c70042878a3637e213bcc6b0a3a380a12dca5914ba1c4c52d424397f22fdc38b8bb8808f011c8908280847b28b413b8a5a843b1c4c5fc421985b2289a0fdca2d14b21c6c52e41f394b629643908a2c83bb36f40c28cd283b72e6c5c182d1177d0346068802282a3105c0a892e083ab2a8c5498a9f05962a520c9c34d00c1059e33c862c82bb0d5c5dc4155808a469a0a8c34d0692180208fc65f1e3903666bb83071af103361e583c519e901765fc8bf50e362ee202ac05516860b545c382cd173d01561a78b79168500be28c8dd480070334001815c805b0c8c19082990f15000e00181db000600b4022802f25ce0552017c0d9008a000c0169281039e0154017805d06de063c201909d0b3e2a2c0f88837002605349f9813323c60c14510829d05ee141428184fd0ab6195c55382e9076e3a0c7318fab1b7103660018fe5005903360ed800280ab000c0ed805480d30f2c83d405582ba00bc001802d019a062c02a825b039e100c2cf841b01b612b40349281008a4a8c97f88251f9215842b4811f0c821b6495d853f0856200c3ae81810b1d0156066925900a9017612d800280ab00bc001802d019a096c0c784030b3e106c06d84ad00d24a040e7818b008a4a8c97192ff0ac215a432086d90bae4aec2f785ed0a7e413432b8ef10a0613f47ae83b70306124c06c8ec700aa0ba43b78dcd0eba0172066c001005e00b40c5815102aa03320a8c15102bb000c0ee802c82a300b40c5815102ab0f34951859f03e20afa0a8c1511bc628047014151800600b4940802f0a5e4a046358151080642742cf818f030605547f2838682ab073c57284030bb22c6c0aa8af3062e0bfc8dc4151882e) (ReplayFast.packedGroup 6 0x404c81181db83be37fc0d6859921e6077441a811703b5077e6bb8c671d0107760d6859921e620d441f877d0102076e6b58565139a495a0e6d00b1c02314c0e641d7850e291a061c115018500260048eba839b4e5c8344035806a371a0b4c1810399011e1e984170b561f240238fa30dfe3e4201ace0b02d200d45bb8d07030a07361bd818f041d00d601a81691bf6009415a8b770146446c72941699bf600d40b4800119ba066e1e6818507963eca0cbc3cd03233a9c16791970a66411a0c3c19b032e33ec06d41698eb200020a8c46908de29ca01ace0b1bf60ad401a8151015603b40d98af91ca63bdc6834151806a37ec15a81511ac635bc1e289eb07a228d20a8cdfb006a05420aec3d10daa0a441b58365008d054657c8de4823f216c7834035806a0296055818f183501261e6925c806b37ec80980350092383463380a4809301240d68c4b1b1215249d6404987b63af47a340359bf60f4c01390130002105c822803f1eba118c22e83ad0f9201240c585ad02a20a7402390f105520a840ae8d4103163e8462581d30a2e0a1c30083ab023e00d20aec3db1d7a35020a9c1b30302459a0a7d3130f4e057a076cb771ac5036610584690e961a6c15f80da814b32046c0405d879a2a9a00ac01500361c44001805d029e036437680a51e86404c0c7836f166902960018711042e006c1fd80ed0e0e1a7413940698e322c0419a8b3080bb006c0a980030e2201747a180150036053c36e80690dda34f4052901314ba087c66c81831669053e001871101b21bb4143821681b30054034c0031bfd017600d81f7048e00541fd8711000601740e685d700d20a1c62b830480d3174c2a983fb0e2228740c88a550439017600d81f7048e000c02e86ed01b2085c076867500d103b63888c070e461c7c5e082e51809036602e86ed003600541fd87110006085c06c833f1ba606d40ae405d80060054655801b03ee091c02e806988960fec5a78c3e80bb00540018d7d1d020c8424e805d03960b6202ec16900350056034801b0e22017400a80ed0b9e0b4428940ed80524a1c23e8ea6802b0174001871100d23d0c00a801b07f614bc36e901306ee063c05581fb141a211c0ed81dd0b9e086202ec0030e2201a47a180150a3a006c10b86ed01da053c014851d039e478c5b1831100b903b6001851d042e1bb4523871100d23d0c00a801b015600e4076814f86ee114c6e540ed8e2203b4196830b061e2e3c5b1814f163a0a840c3818c81db3d2478f82ab1b3d02361b9910501e101a6001851d00d21bb410b801500360fec388808d03ae0ddc29780ed089602ec7868a1d04ae020c51e41d780361c4400183770a5e03b480980aa811b000c28e80690dda085c00d8711011a00a49c8852e811b000c28e80690dda085c00a801b0e2214bc80981df01560cf202cc711042e06443758059043901a600a851d00361c440018069011a0ddc297901301da02ac088c02922020002076c71103e60b8411e40bb88fe1224167408d8e220ddc0c840698a3a006c1fd8711000601a401481cf272228742e9852f0486023410e4069856a0054205801b000602ec80980690156063c1e68a0d146a06041e58cf28177005428e801b0e22000c2978bf7042e06445238713015601645fa40699c5a344c08e8d72802b01a428e801b0e22000c08886ed042e14bc22580ed1e86133426b8beb159a075c00a8f3d01762e5200ac0030e223d0c00d81f707f600540aec1c1085500565e082df20260fec15a8015072a33dc1e58322802b3c1c20c801481db006c38883fb00060574386930904ea174483a80ed0001057600d871107f6000c0ef8a5d05d63c32088c06900361c44001815d1e86044429784cd01d6106400041d787f63d2419a823903b6173c00a80950465044628e8a4703ae044438888471e3e2e3c155844b14e602e45f241d78a3a291c0c5871103ae0446196822304522d8c58e8f3d0221075e16a8b5f0ce6211c32a83350c822e3c5dc8699174a0b146ed415d8006006c15a840b0a3a0fec388815d0a5e075c3869309143a09d42e881a7039a41d490580ed1ae5075e388851d081605740eb8f0d07f6096c175c2232529075e225818b07f619cc0ed8473091215442a982cf07323fc47a8800f09c609a415a810720ea4acc1d98d7282bb1c4410b81910dd6087415281d702b90b966c98a550aa630fa11cc3fb1e920cd411c85cf03b5085e388843483bf0b84423848d08fe2e5453a80b917d5076e23f8489072d0646388819083af1c445238223032310c4121416987f64a52034c51d0b62062c00d83fb07121c4400182c3039628740b486ed00d214bc25c86dd18b242bc22592ad180e154c260819117d6193c786850f05ee2e545d3868d0d7621943e980b9088629d4216847517dd05a600d83fb0e22000c0e58a1d0a3a062c15a81690dba316485781df255a30ec2a9844b06820644786825b06c60da410b8347217e363c8a0940c832319cc2398489217e10e40088cfc82d3006c1fd87110006072c50e852f0a3a291c0e58b630e2201741b4821702ba087417c93f282bb295478f85530ba5017628e8711048601747a48847069104460a78b8e811b154c52a401b803637ec087808d00361c440018e0d1b8e103408881d71bae0ddc1ab8dd7038e06a45a94111811a006c6e38711050e))))) (q (q (q (ReplayFast.packedGroup 6 0x350a12ec7fb0f7a0f34069425383d200047de877701521db412e92590006094c6dd425d9de2000c0a08e0a8153146420587730eea1ef43fe80a901a5094e1e5818318be48241f9425188161464948408f8376023a10fc1bf043d08fe20c804508c6117c07e422981ae4bfa10fcd3919aa087c11480e79b9e039c8fd421f8452373c6f481b50006379c10f92a8845333541148239142608f63fe877523120bbc095423998ce379a114c223000637a2111d3c31bcd087e3588f9a843b1a8c06d4219880607142d282530bb21b4c068420fa71612c412f41d781a214bc0eb4203830215248c841ff8b7616e429f83df1fc60e720bbc41502ed07ee08d81af01021dec3bc8f851dca046c989912f05f505a629f816883634a946a9417d84b2488412882990c4a31ca0bac24f022a02f20adc1b1049e06042a4814e81a31864001861681831dec7c29014817f127c0569055200e132405f80c106c20a243e287890d2d02961d7906701a1016e1aa817d03fd011e7a3931a806b0eec61c401f803e37240238035014a065c0004035806a007c0ba805a808f007c69a8035014a011c00f8dcd02b602ac00081fb0daa14b40ba83f908960f348808f0721be003c5f083ed07620ebc817846307561d541b580e282eb102c0ba41fb83f60f3492e8cd083f736fc6e28cd1078e499a0adc0a5006a007c0fd901313ce056c6e241fb96ee36fa0bacb891b7d057615a8d4a814b007c6e140098372002459e405b96ee3872023c01f006a36f45bb804702ea02ac0db82ec808f370c69a8dbd1b8a1ac4203401f803e2ddc6f3805b008d01c69518c8280b701c45bb805b003e00d405280a308023b1480492ef024a069c9dc80a31122224c205812b1bd2128c9f387ba814b01c45bb805b003e00d405281fb031606b46f580011a7205746f493e71b2a43820fdc0a5035a102c8ef801109560adc7d68123031637ac62380011a7207ec36a84192126145c81c83b707d209740488bae83f7312c69c41ef853e0c7a052c1030a9202920b4c43b018502961bd81d116c9016e00f805b16ee379a02dc01f014a016c6f14165804a4f82029c185230e014a02dc03500e2029400f805b02d22edc3fd82b5004a12740518893112246cc88d91f51cad0296038930f0069016e038805b003e00d45bb80a5056a3572052c40b056a1644728407196ee007c6f0405b814a01c402d801f07a20dec5e840a580e2016c01a801f014a06b46b08bb70ff61ef43fe8f71093a146401f840b047e13a46b340a580b600d400f93df1bc501c65bb805b003e00d40388d61197a06b40bf8bb710061ed4211820280e3102c6258519023a341202dc01f008e2ddc2028d5f06f601c40a98c671d7a15247d081491cc2165c52781d3210607bc532805b234608ac0a34047803e05a201dc37b00e1007e00f80010075007e00f80a5079a0b3c753866300520ff40238e12814b059480980a483bf14647024165803e350c00f8e050076102401a40498816312a00fc03b0002065c01d80010092009c8808049041e077c01d80350816007c22a8165233610a43fd87bd10061ed43fe8f7113c610640c581fb1fb604cc27b83df1d6d083e01a803b0a3201241e7818b08162edc40187fb0f6a1ef406981ad03f7007c23181d32546080c0bd911327b5077e01d800100920f3c8cb856103663ac43d8882f212a1dec3d28f85036606047d08549259d0736591858c82db06042a493bc809300ec0b680ab0002012465b416d8076000401a803b015605b41e68a350796338a0b6c0010366287c0c583cd03a201240b68f070a5a0c6c36a853f020e0c342f590e119c105b62058c4b01c3146466d40d98a9244da069caa7264a3bc2067c6b1083502de05180b6818f00fc219842f1022008a01dc03b1bf9011e9518249008d023e08d808e817300f453c408f9802040201ec629277d00ee01d803d079a0b3c2278ea707fa380462b8c53008f10640228aa7232e03cc234846f0a660364047403d807a00ec01a8e0119b206140678df92492112c2968b3f008e3c2c77e818f163a2c5c29280c7105229ac79980b9246a2bd49398b30808f37e422592491bf238042968b3f19b206140c78b1d035a031c02340cf859a33640c2818f035a3ffc2a48aeb0ed63dc40e193131ba5031e23c8b1909d613b459a8ad7069a034a01ec03b0eb200f205bc3d316fe3c2c01480391cf64ed476491a102da033c9fc40718a92479201ec03b16fe00a41e98ea70146031c52980b7090e11b423f904900e2173401e818c816f28d42bf8a58808f2c5c5358aeb016e020c541403b808e00ea032c5f70769011e69e9013008e10ec0d98065006a38046298df9093a045c03e91a90ef2145c77292510d4e0f3c01f8419003e465c079846f08c64b7c3aa91cd27b5011e03281b3006a38046fc83cf007e49341f183af08aa3e8c013839d0a7e3e6408b807d10c21dcc1ed85990f7a37fc023828f205e038488f406580ca34f405581cd1a1a07760c2818f141907360d98eab19b101960ef80270072019469e81cd0046076e0a48152839b07340f88fdf106d0196507901307a6009c01a81dd20520f8c032854903b5019601c86770ade4cec032825d1fbe3f6a063cf3b018e27ba0efc03500720f4c013839907d20f8c0ef81f1184617fc55090c300c9077e7c081dd8a7e) (ReplayFast.packedGroup 6 0x3612088d2a5001501c62068b7c80c7002c8ae83c7046a3512005c07100c6002c6768ce7037a00a408841bd80c601c415a8ce91e12018c03882b519d2339c00581e519d9044615a910119d101c60318dbf00e2044403181bd0006002c03882b5032e389a0dec071022206f20ebc029272216940e3825101d641748e98084837b01c4031800b056a389c20c804500520ff412381bd1c720f341448ea70113022405241bd856a389c0aec5b1032d01c603180711e12000c0ae82b503ad0576784815c80e301c403181bd03ca0ad46a58e2d1c5610341e5914321261ff41d087750516368c03d41e5823e44720dec2b5037a352c6338e2c837b49641e585b10c26007c0f28549037907968ff8d52837b45ac7af81b9043d01c6031800b1a9e01c400193c31c7101c6031800b1c7601c471c840d1a9e0ad4713841918ea091c1e58a132126069c1d08b3708ae079471b83a91b9a1b4c95d9075144501c6031800b18ce353a031c06300e23352073c2c1254208da031c00100e2002c66d8265048e002c0388cdb037a0fe41e6844b1e0e4cd429f9197154e3a74231811f20ea14cc8178f0f1de209a413a806321de051c255927f156a437c1ba85170c1e08cc78681a71a564eb46944071837e01c414880e70006088a073c0710522002c000800304ce4f0c0738e0484cf0f34553846308aa07a47788133083e01141d892590006051c13393c31c0a112c78380e3205e126428b8e0b0256102c410429f87f20842148c071001634e469f800104cb0fe40f48ef12202004c0f4821126b23f348e5909a81cf0fe4255821080e3002c12382911a72378c0008de9056a01c4154829f01ce09941634237883201149b790ab05de4e042ac8237028d0b1e2068de51bd60ea48a142658c1a14b413242c188324dbc1a1905301d50a7e1ff8419053d0aa6160840d22861ff43ba80e905510b062068de71b9e06ec95442a99b2a01ea14fc4a5052a036c2d0852708be3d3c55285f08537149c54c42918002002c1238291053e496414d81bd05510afe13d92f685530fe415083cd1e0e112c08f9197154e40bc2998ef120ea118c877826904ea4da40a3849924fe145c54d92b285431034749429b848e350c0ded2a3083203ac0de81c105350a7e14893c3053d008655383b726c2008214fd2590b620fe40f0936f22020f34783844b0026465c553853f1e1e14cc81790ef20ea03548ac826904ea038c0a38499095603a428b852d21aa0b041ba860f033a3c340d393ad1b19047e1e6811e85230a7c92c82911c090a76306905a85230fec20c804526de06f4148829c853f34fc92c8e91258d0a661e683fb072e176494b83ad216102be2a8855308960fec0578c172209013e0ef8e8e8017002c668804f0001075e9e18e2a809f013c0058dbe809f002c25c804f00060f3492c91970322000c05591730bde075a129c0d10bda1a0c8e8421f9aa60ea46a8404f809e0542089c1130255054620c8045079a2a9c11f80ab00520292027d2590972279c10f82530c26007c388852f079a465c5538ea7059e2f2c74e8151009e2c7212ec2731d4d094e12392a30832087c128c02921a2071c2d2822120ba3b6a10fc4b90156447412883fb043e0f348cb808f838a023a128c61303af007c38881d6843f447405584b913ce0f348cb8aa7026228ec017846913e507961fd85a5038a115c9f29125058d06660e2808f0a79033e1fd85a321620cba060c45727de12dc8c086a30191023e2fb8efb0591002e00081bf043e002c0679259011e32dc25c8f5726020fac66e408fa51a000c0f480451d5205040cc84b9011e0f640608cf8811f4c04001808e83334c04662840b04ba2eda047ccd3011e337a067c21f0016033c6709259196e12e47ab9301033106f620c829926dd033e10f800b019e4454670840d260207840de8fe7020e4acc65b40cf99c2079488a80ce83cb334c5d58cb6819f10640f0936f0532348c66380a91f790306067811b03ca06ec35880c1010107962c88d22819f331c0678cc4833310349594089875a09ca005c1bf043e0224000800b03ca16641e68aa708aa465c92c840d0bba0afc0998251022e3ef43b981990ab22b6a128cc811a822e5c0f3cf5904a1079692c85dd0972079c0f28d4304a6077c705421d8d4208720f2c3cd154e118c8cb92590832072c15483cd232e442c77881e5053d079e12383cd154e117492c8419254612e4150851f0a32079c705827315e10a861238253079a2a9c22e925908324a8c2068c811a860fec0e58273072e10ec8588429214e17643fe849b05f90a7614e9381028d00be1fd8b4c8017103425c82a10b320f3492c9197057e28ec0058b9719022eac017400b8ffa1fec3ba800a857f158477881d32652210c4018a12801704cc25c807b001623a409582dd25e50a8625c83cd24b22a9c22a8a3b26de04cc1508a130ffa1fec3ba87bd00f609446c342a9828e09d42b8906527de429a150c419053109ce1fd855304e50a7e1fd907520ca175214ec27b01aa0ed42b8906507090a661a1905308ad0a461a180fb81f6115a147c14d033d0a261e693ba84e742fc1c04253881a2eea044c21f04a60004559925901123832129c21f04a600049e1804524be09cc92c8d4084e70f34553845503d23bc40998251104620049e8425380060004022925f04a6)) (q (ReplayFast.packedGroup 6 0xbe017818b00fa000c014808880fb01c4077402f831601c40178cc7000e002c0fb8436805f03bc20c92a308ae0724077841908ae16941fd8003008a4a8c003800b03ee49641e69197154e118c22e818f20ce030488e910705ce074c01788490c4e0664079846f04b20ab41a7810f034e001c00582050f621ed43ba880300fa330c5db8cc4821f0a645d9873f05a903be0038cd481130f34553845d07f6011420c8089073501c60778071032e043a088c419030d043e0038de701df01c40e38003000e002c0c581f7254610640228b37044203bc09781d720ea06148cb8155076a11c408781250dba137a087d2a3166e000c83a9197008a10641da846308ee11e4003800b03ee063c29f84ab021e02140e988490292474c33282ad069e081c3d887a102220562077c07125461064001818b000e002c0fb80ef04a20542077c007001607dc0778179079605da0bcc41904423f941c3821882ef001c0018bb5001606140fb810f03a63f14088c1a91b9d03be20c8403038e16940018007001607dc97f817724d608ac0774071800e002c0fb811100e20474309819a825b07dc0ee411d800e002c0fb8f0880e3001c00581f71e1204440038d65001601c473541118222001c00581850796001c005811b83ee063c1f241118222001c69c41118006001c6f48007001601c6206811c80cf0d5c8ab400780e24d7c08882b5000e019c038811a800f01c49af800681c303849808d1e82270f149424071a54a01c40018ce081df1564077408f838a0e3c146407180024a9403883c70006023c096811304c23c0c3ff8427027b102c706412d843601c2047c08f00e2001c0fb83c7043604bc29f92ab08160ccc6eb408f811e4a940018d5b025a001a097c5a5038e0892038d2a500e2000c7034071a54a01c4003811303ee000c10c853f196a08ac7064113a54a04ba038c0710226001c00181a91bb504be04780031a8901c6003811300e206a46ea4113800e0f1c0bf812e821f10648b98ef10156071c110905327e5023e0878007056a0f1c001808f022606bc09e8e4d051a086c29f87df255504f60d381f7081a0b2c29f85a50449044e087800302261f7c56341138436023e0878007056a0f1c001808f211a39da087c007035601e400380fd83ee2bba047c3c72671019e033808f000e002c07e8cb702f232dc36e81cb078a000c670838d027903f607e8067011e001c00581130362330c66293010816043a0d8c00b000e023c03380fd022605e69a18cde822732dc1e2800319b608f40db40fd811e001c00583c501fa06c465b40fd80060792066c1411cf102a68e5860280cf023c0df82b5000e002c0548003023602a40018067011e001c0058389019a078c022829302f102a600080a9011e001c0058ce125da0b0466f4067811e06fc04780070016019c07e8003071205e4066c0cd022505e61f3821281fb000c15a80fd023732fc9b38d1081fb000c02288250226000c07e4113964e32ea07ecc8d02f1019e054808f000e002c033800106fa0b0465b807519c2334c0958cdf19ba10342cc84a3216646da033c00719a602a4003821b196e045403d87750ffa00040038cb70016019c69340a9811e06fc0038cdb01fa023c00381e1196e334c000811b26de0504054406780ce20c207ec007011e03f40df811319b60784054ccb700023374054807a836f4c048b193230849044e66d811319a503f604781bf011e001c00583c501fa06c465d817982f2331a0d8c83119bd03f63e781c1000642ac59b8019029a0ad407e9111197d03f600180fc82f306dc9748ee319921fa40bc8f852692332a088c1bf011d043e1e29269198d03f643582791a41023e0058b77000e000c0888cf280cf0edc8d640658c26007a003c00700162ddc03281b10006001c00583891b9a185c00d40658016001c00181b10446019404782cb0a7e0f1c8c5843b0da2019c533408f8002001c00181b10446019400583c70156043c999852d0da245cc022841907fe000c55a832701fa08fc093808f1d2906c610d8065800e002c5bb80070452001c005806513ce0f1c001822308cd01960d880070002100c119814124d61074022845f00ca3bc2119c0010006011420e845f076a15642018295038e1694077822b838e2cdc20e8003008a117c1da9075043108a600580030455043e6e683890006185c0874223881a102c71f41b18446000c003800b036208a4115d2a51c7506c600181b1001508a69e0800a8447001c5bb800a800f06fc00341bd8c1a1b4452b852d0bae4ab4a0484db0a6a0d7a003c007037a0004073c00301cd06f60058007037a08a41e383891a864f9c11190c084534574119422386522a6a0dec00b261a0002003c1bf000d018e0228e79047e03f41da85590455001e0058063000e4f048ae80031c09001e005806300060f1c00382291902088c0de4233a61e3502114c0031b064c3c6c040078006350c0008d3f083e07a41e392ff0ac23fe45c485471c9620f43f483db257e069c0bd8f850a3e16d46a3800711d1088e1e39314837b2ff46c3406380c6002c1e38247037a42347028e070002079420c8045081a0ad464c936f068642ac11b81c1166e0d142ac9067076a118c23b8471053a0a1c51d92b2837b018c00581bd1a864a9411183e11b11088e15a8d7303cb106411441bda54a) (q (ReplayFast.packedGroup 6 0x36a0edc1c1005d076605390b90bb1075e7ce828f0c81073616680071da202220e5c6e50c1e296a0e4c263217d07065e482cc837b166461a40fb88320d0c07d936e83774f5c177811c836f046c0ca82cc81ab4a8c20c834321564dbc1a2814704d603542ac8d9a836b073c1b641b186022b4c094419b8b4a0714547820f025106664fb831914b5065e00180ed251a0adc00381db1f99062e9468549037204748078183049e0e0a080c13114760ddc55640cd823a1b941bb83dd0d5a1ac406640cb8d6206ec0658f930ef20f7c7728100830f12ac06d40098a92002205fc10d017d018e20c806282f30464179412d809604b20abc1b502ad01ce20e807280b706a402d40218a5a008200ac4e7002902de02f80b682ef18dc183414b829643320b8c26904e1058e20e816282bb082c36f41559e861c1c34e84da82a715942c94151851a0472005c00b0a190006000836e829f00041b8413d80021872097c00126a1047e0008ca4823b00046e9411b800237fa089c00118a904460008d3c821f00046584103800232aa07ec00118ad03e6000852281e7000474240ef80023a2a076c0011bf903ae0008e3281c3000471a40d9800235da069c0011cfd03360008e82819300046fd40c78002397a060c0011c9d023e0008e5c811300046f0408580023982038c0011d01014e0008e30809f00047004049800237e2023c0011b5900fe0008e6c8063000464b402f80023362011c0011859002e789850a800f370c000c031000e008c02f800b000e00bc00180011b9606ac900840b22323832005c031005e000c0058de88047001c0118031005e000c15a803f02ca4464023403f805e000c0038aed1ae500c601f840d0062044c01f8031000e00bc001800122320f4420c90670092002c2078de28093000400383d1232e00bc1ff8419000603ac0478fa1095602140e98111019100c69528030807f4a94011403b87fe06f2017c00718da00bc0058de6805f00bc9a18031005e002c00390950ef61d743d287b51f0a00041e8803908320ec42b081b327ce16ec7d0818102e2073410440318016001c02f8dbe805f008c63680068047008c00381650001008e0058d3880431134982400b801600bc25c800300e200840118e0b081600c2017c00b000601c401780070042008c8098e8f009e0122017c007007200bc15a80710046002c0018e2b1c7a0f3c7ae901308aa38e412a81e7176d008e0038001007e0f3c0058f5d0006118c01d80530042009c0a98fa10292074c011913b01f23bc2029c02f00e2008400390131b8a2af46e34021800e00043ac805300e2320400583cf00423502038c00722320002029c0070002404c3ac8d3e80770f3c013803d018e2ec2010c40b176e1fec3de81f101a5002e00390130002001c013818b0112002c0108e048017062c0038027011200ec00580211c160a84018403b8316001c01380890042001c3ac8d428063077c5dd402f80be001a010c0210b62001c02f87590016088c30989e70852007c10f800700be279c63f84288043002c010840d0279008600585b103ee184c00f827708521ff43ba8f870016001c3ac8d3f035a07dc2d8802103b20192010c0070eb23512005d119000f002c003803119a9002e00583db00763af4017400b80020084003800b007600bc03c81f70b620f3420b83ad00a60fe4880844b1e0e4cd40078be11eba0ec463184630ad240bc28b90ef0aae12646d08ab50c5602ac07181270546094c0f9801e80a701c4018925901c10086010840d00a5008615a803119ae00ec03c8007001607dc05580530182145c018802122e6047c0704021883a062c01d8079000e002c0fb80ab006200bc95191731cf2008406681d30a06119406c81071eae0fe4887917c81b3001c005802f03660d7404083b70ef6465c421863280a700c4003800b056a344c06081f7005e16c492c80531a4903060188071081a102c93b92591a4901c6003800b005e318c01dc03b0001014e28e806480774964060811d00623314003800b03ee00bc2d8861300e23322018c02f000e002c0fb82b5007603cc0298d5d238206cc0c2803080a700bc003800b00a606cc01d80fc80a700ec07980070796002c017805301da03bc06c8d6281df106401d8007001607dc88e92ff0bf20a6a076c03b01e6001c1e5800b03ee00bc2d886131ace03b40388d6281db106401d8007001600bc0fb810280a703cc01d80071ac2014c0778d6680a7106401d80f3000e0f2c005802f03ee16c402980ed0207447497f81d30ac24d8a079c03b000e002c01781f7030a0f2c07981b30061014e24e83cb000e002c017840b084e1ffc3b680530ff503ce079803b056a34ea079c3cb000e002c0c2803b023503be003800b03ee3c2401dc03b000101f62d581f105fe2a843c7403b80fa03041e58007001600ec01780ef01b2001c6f240d98816036421340ef880201142fa407d818203bc003800b030a00bc0fb85b1031e0dec0818dcf0a92378c3588a0b15ce01f4101808305b629fa077c0c1000e002c0c2802f03ee16c40c7837b0a9206b40e18ae681b31ffc3b687fd0f4206140d680d8807700ec00040c182ba00ba038c071003d00ee01785b1000e002c0fb81970c26063c2d8803a80fb06b40a740738b5607c41fb883680e310341d48072805f0004017807119bd) (ReplayFast.packedGroup 6 0x22200bc01707f206fc074811d0076106407d81870222038c2cb88e101d900ee00b84ab07f208440db4017802e000c02f802f01f602a200bc0e9037e00ec0658517050e28940a08ff3221a20dc00b81311f95032e0df80e9023a03b4090811101960122090d3d7022103a694680e9084200ec297828705de183c07180c9042e1bb408d40e38076013a067cca9019e1c8c38f8bbc819f2efc3928c02807706fc067852d00be00ec044844b01c600ec04480cf02421b3436081f7048e04ec1e68f231e0e449c8cb413b836e033c255803b053e0222090c0cf09560484044803b807604de02f802f02224d5c076412188960fe486f403b819e12ac0fb82470122183401d8a67050a0ba40d3843b089614fc083808907220442067c1bf0222033c044812100be00bc09a90ad01a504d602f802f0376418a090c0cf037e017c017808926ae0442067c1bf0242033c088805f031600ba090c0cf020b000c07640cf837e033c08881b708320f3483380ed023601245d58adb0239033e09a803103ee091c06781b707f610641e6805d08ba11a41398396819f04d401883fb026e07dc12381b708320f3402e919708c6117406782730baa429c1cb8121096a41a409f856b020904de92c81b6826b182c09a81b70832439a09ac11d0c1606fc09a811100922eac08d41358c1a03b2018c031032a05ac081411394f2120c753410585020d9c341907881e31abc3558dd881d73c2c9ee8efc81c32b4c1d2880881bb1e3c181913a818b050408240c38cba0e7a05bc2b302f902ce3768b58815f07c47c585ab02e644aa04fc0c50275025e523871514b9014e0ee805280ab015418e811c812b025c391871d1671023622580af072d01060f88f8b013e006402091cb2346051a029c709028a03aa01acacb177e48545b44009883a002404a841f083206dc0324009816e106420e8091059a00245f480528013044405b84190006046c059802f001210ec01a8c53035603f4078808d0a7e045c0c0924101861dec08e87a5206a091205bc419000606da04ac41d0e2212e4143409180020b0c0df81c70b4a2bb420181a9000d00b60bf8006801f00a42018003001e0a2420c92a3079a092412e80a4801f02dc06e802e80030004014811d036a160c00180a5015200ba000c001001e047420186c70b46073c2ec853f00060114312802d0832036c3518cac808b107414a402d836a00bc7f280e0801f000408e81cf1692004c1224001808a04740e78b490f26004c00782150001003e1f78095033d0006022811d039e2d24009800f08060b4c16b81250f260474146811d1866022436e8003097216c42de802d20ee067c04893b7031e0004068871102264b341ea8b1315aa2c5435c86890672217c7b481db0de1044e1da919708d60c9a085d1590e1e03ae1a5809e808b1694022811c81c31f7c0248089027a04ac16680c9021a412c21f8033077a0f0427683a6808b06d401780451fca100c06e8419154e46b49d280da81bb000c05440b3800e4cfc16640a98382046a022cfe5036a0f542018bc701b6000c02292ff0ac206d401788630111011602284b727de18a431f8167230215c415f80a0812f2c1c38a8b0480eb197c0ae4035806a022202dd1bd09560adc7d68f9d175e025c0c34031a54600c202cc3b7213d010e20f81e102e22104765809f003202a201bc3bb253500962d58ab08013009402d8037026200dc012805f00b6049c2558009011231b410d8a6700b2013a01bc0090086016c05980dd0112041c091807b0ee63afc636803706fa01d41618113023606ac095821b051a02b4064853f094639c487184a107222cec2cd8137087a110431040dd80b600940948043001202cc06e80850472316c19840dd8086016c0838025016649043bc8ee5035604a406e8c6d009216940e280e1087e032450b925104be1a9c95d40dd81662fcc02440b3804a044202dc0250222010c075811d035e02cc09780810eee3c0c3c1877b0f4a016c024824f02f210fc83d8a972442162c55d405b816631b42d2821b008603ac0598c6d023a06bc09780810ef61f443b983ff0eee1e0c3da824f02c228f427181870936093c75f8c6d006e0df403a80390096044c08d80c90826128409587b9207e02b4085859b026604d40ba831501421e1c0e9805b01b9058608e805f0d4e1b440a782f082b34a2c2c4908c81d70024044804318da0564024811701d50566636805f18660c9c06840eb835607143ad40e198da00940d5843f033502ce004808880b3034400d404380be001a012c02515da31b2012c00923ea009457680c6804b017c0b280250146010c2d880c1010a0dec30985490aea40f2004cb7f031a404c01381f300123e041e9853f19fa3c3c01e81110166017c30980650e220a1c297935300b102ce01c805f01660a4c0e98fa101c102ce02f80e10302017c05980e181d6319c07040b382c21dec3d28027007206ac0ac81490165002608883d3210604cc0f8800303e6009c02f800701da0604004812b03f6065c08e41f3a02601220c6c27b04d6017c01c80df031a367a0f3c109022107660a490f48353063c00081a9049e07620f2cf8b003244ea052c04508320f3405241df83be036a0f1c3f50b42168c2df90fc83b3076457140e384fe09b407191d4831316640c441df8be2142c0eec4af0d36)))) (q (q (ReplayFast.packedGroup 6 0x14e00f800d0e22002c0184037806e001c00f800d0e22002c0188047023a0d5c029805d00af090c5e08715177d014e02384cf01b610640068007023a0d5c005801f0e2200c400a80c700ba0cb47928a2d022601ba023c00b003e00343888031002a0494037809714ba291c52d871d062228b201bc67707ea14e42d78041006e314c8bc40378cee0fd429c85af006e010600584db08963d3c067915a806f007c006871100161b8432a803100ba0cb2010c4a5083a002c01084011f52031c22590fb21de29e2010c00b0042031a019c31100b90086005801f001a1c440188527094a107400a83f9000e01bc080813f00a611dc18b401f8016033c04483f9083e003438885ab050601cc01b400d801a013400a800b01da04440378a33008e0b32006c04d00d6112c1fc8015001600a49248a79167e013c8f49101076e14fc010812b015a047403f82cd003e0324032823b02460dfc01984a3008207c42d58561001a04d404187291b41013600580c680430a0c252802126e5011e005917324b20f34783801f276e465a01bc02b101d00d613d827d04d209d40f580568057064c79083d6802b002c067808907f2009c225814b0731002e00a800b0a5a01ca005c0fd009a00d40488111001600ac08e808d011100d600a844b064e01ca015c04d0dba137c21d8da10016024401b84a900560444255849b07da086c001810900de022403d810b13e6018c435877313fa00d41de8ebf09de40fc023404d8122044400580370956086c0018107009a01ec3bb876d00de00ac03180ee811b001c0d78114809b00dc2678107000e0244088800b094e12a400a8201011a30bc8828185076e069c07a80810ef61ddc3d28783009a093c0a8400b806e12ac253849b002a08040a2809103ce04ac0058127012a02240a5808c812b024407d800702222cec0e282af03b2068a005c00b0122044407d84ab0256079c01c800709360fb426f8da10876022403d83911f6e2cec3bd87770a7e04cc15787b50f06028491181d3051a092c102811d069e0752005c21b00061b440054037802a08040a2821b00060ffc04a803705d21384005cf43001500de048811108960ffc04480db08320b3407d843b020e00da04ac01514ce01ca005c0070122044436e811d035e00542e48003009e002c071805d0166046a01ac03f011e0424793401b830a025200acc33015600542738035003601ae296804e806b0ffc035810f048242e408e803507fe00ec013904e821f01ac1ff8241023a000c85c811b006a093c01d8e9d028e2e442b282cc806b001c0c09154802b02440888015000e04740d7806b1b42112c0838c3f0a7e475a00ac015012201ac087853f009e00d4003811d035e10ec044812f0721043e00a83ff0ba230fc2d185a1088a11346298641050a043a08ac11501021ddc3c1876d0ef61e94127817f009a057c0ab838b1f5d002e00186d107fe314c07e80c905061294005845b039102ae10d80c880d71b14368800304361c1c02e80e30192046c968804e80830104108400f879a003a025c14d054e01aa015c04b005501be02580aa8077012c01d402f80de00ba035c06b005d0536906802e82970f4c0174147879e00ba06fc0df005d009e013802e8147028c0174039807200ba066c0e30199048e0168bd6811b0fec046405b8246016a0a2c3e903c502de0d88130814f029c05b4143883a08c200ec181003904fe20e81de80171074005413d922a001a029c05304ad01061f68040801f003c0c840fb81f6001a09dc297000d01fe03f8006826f107428a406b807201aa09ac41f1d11031625880c4825b10740ee412183e21bd2082c141025501be01c806e8203012c92480ab025903ee0d58110819b033407640c7819e022205ac0cf018d00960c28024812b025405a4035903e1b442a14017802e00d2016c0170059019600b806481df005c0e640e9802e3d2a073c0170201033600b80cc80fb005c03e401f802e007a071c017029d035e00b8aae81ab005c17f40d1802e308a067c01716ed032e00b92148157005c0554073802e034202fc0170c25001e00b800680bb005c1bb4051802e0de2021c01703a100ee00b818e8063005c308402582a6303200ec549035a2b9a00bc017036e000c01880ec802f005c06492590039005e0fb8247002e03b427380030049005e273803b002e017c01793570112017423181e126de010c0a385970372060c2a4834526623aea021cebd0075009600b80d4803b107401d80790112009497f8137003a035a012c1b7003b000c076801d00be00bc01d935724f2022200ed00b004a182c0fb824703d2107401d8079002e017c017810526ae022492c80430b5608b4113814b033e4fdc9b883130286007400c8aa1029a0d14039860520d2141428090d7045e075c34084910726079c0948a80806300ec02f802f14660b32012c5ab004a07a401881f7048e07d40658163083a40ec38190171fda038c001803b00f2007400c853b15423aa45a5845f235a039c2808089076e1014418817701de19043408fb500a20a8c067402583d2107481d80170049032e20e90170ada032a073c41d01b6141481d40e3802e010a065c1e9002e4ddc7f08aa1004902a60488110802f005c01dc1bf0221005e00b81bf0076000c09b8088807706dc00b8089037e04dc0738017026a) (ReplayFast.packedGroup 6 0xcc0fe4023804600ae161802580161074009800d0e2201bc00080c707fa00a40ae8075018500860bd803b00370034051800b000e003400f806f00420442009c00b000e004c0bd800d003601e400f806f0043012408b80fb083a00e401b90371de9006e009800d022200ec0514017800e06cc10487b10eea40aa009c00b0026003400d80390146044400f841d006e012462980fd002e028408b8fbd03a61dec3bc88431dca008438b87230d5603b4001811b004a022404583d902dd0096013814b19fa0fec1cd8447008a4412010c00b001a012405181111f7a1de4772877b108600e400f841d006e02840e98007002e0d4c1ab871101c6045c07d80fd18a6139c010871b0e4a207426583d907be10fc2f393410112046c076802702962f12010c00b18062db45678ae102520c040728ba902721e743e18f6b22f61a1c9d88c08803700b4006806f00160244388804901da1aac0398b32802f002c006803901460444003801f083a012407d80a11f7a074c42940138e22004c012800b002e00340098093000e1c44063802b003e14bc05183fd0042006a015c0c7001a004c388802b006e01bc92c81131e4a00ba01bc00b0266028c024810501f63b9c088402b8026050401f40178016004c09980070122008c0888141009206ac773812a80271c4400980171e420f5c388801705c2004a00fc023000e00340378111003e06cc0764023801a0244037802a802f002c0098007001a1c4420e8023000602440378111007201240d58fc10142045c00b81d307f63bd40ac80888047004c20e86730e22031c92c802302260ff432b8f25005e443400b803f018a09bc2588142805f07c42d580d48047031c20e8673001a01bc01c802702963f04106802f01be0aac7ee4013802600dc06387110046496401f8041008707c4068404182263c9409a403f818e496400587110062031c024811b01da04ac16685990d5601dc24f810d25d62b2c41a81290b6a14fc089403780161074003800d012201bc08880390092045c0d580a10102074c3bd877307921ed475f811d040a0d3c01181290256401c15781ee804712c45128473026d007e005801f0045004e3888013006b01cc40740138056004c005802b001a1c44037852f012200c401b402b8016003402480a3022203ec08b8022802700d41f7871100ba1c44009802b03f100d6388801303da0cec0508019033a00ae006871100de070c02e4025854a03a2010c02b04ad005e030812d0e11004e1528050801b004c04880fb0026024400687110016005c07080870fc1005e005852f050e286a00ac1ab000d004e005801701a6001c00980d9036600343888a1f002a00c200bc0ed0d56004c00680fb0222045c7c98599023600563c780191f15004e0068efd018d0036006801301223c2c0634013804200344fb871100e500460058048801b002c00881a7020e005400980d901021dec3da80250086005c00580130022005406c81a7020e02043bd87b5004a034c388803100e214c4006811c804b001c0e280670239004e0058015002607140984013801600540988013002f0c040f2400d861a031c083800c80271c4406381070062005c078830d001b004c00640178e2200c4083819900161c440e54015820e069c0e1800b01221c4406640118016069c00387110072004404880c703863e2c785811d0dca00c4024810706ae1abc00b4011801600e40d38711004a00540088034804b069c01281070022008e0058711004603240888049205612743bc8ee915ba3b943558089098a03b4013814b061100960058039034e009401ac80917860444024824d0255009600580070e22008c012811d14760d5c02e8aa8804b1c4401181c500721c440128f8b006100960108abe8047002c14340218016007e088811700910056005852e802701b4009801113ed004e00587110a5d004600580b6801b28b40cc8723148d002e005800d07f2031a006c007003e003438880150016031c01880130022144c0e1803b030a01740718b008023002c00f800d0e2200c400a806f002201740718a2c8023004c00580c70896007c00687110062005403789f703ce12ac271800723be1b6c00880b1073e016c29f811f02062c0c01140138042002c01280c70896007c00687110062005426b803500de297452d825b0e2e19cc2448a2d0732017406582a501ae0ac400982f71092067201ac02509ae0084005801f001a1c4401880c7024a02ec02e8f0c8043002c063844b0042007c0068711002a4c2412b907716ae3d0c9198a3d0342069400c8099010601ba012c021003e0034388800b004a055422580c6804b001c00f800d0e22002c01a8031004a00fc02682cf0082011c09d8043023a0d5c02e8b52807f465c005801f001a033c01080150896023c05a8085037a0302012c00b018e0edc005801f001a1c440188035000e008400a83cd0082015c02980f3007e06242b28bcd0049015e00f811a80a700340038047023a0d5c005801f0e2200c4376805d17810106005801f001a1c440188062806f015c12187230e3a301a01ac00d0e22002c33b80350c6e18ec25384450082137402387f2806b00dc029803480c7001c00680151b4200ec0c28b35163a1c7403440358016031c2258f65204212ac629800b018e007c0038021002a00d42ba83cd0201)) (q (ReplayFast.packedGroup 5 0x1e0c772801501120fec013814b00260e6c67e80090876111c13980bf025500560018091022203ec1df8010801b000400a4005800200540548003800a0194063800d00060ff40574003822200040018015802a04f2006c0c7000a000400180650022001c03783fd0052061400681a70386082408e82bd0f61003600583fd0422107c0908513043a03dc7fb80b9096d000e002800100ca00440038003022203b40c08016800700e40518f8a80030014005834f0006001c024804f001a022400080ed00360324007811101f640ac3bd8f851086007408d805f0a5649642cc91af059a1a9c20885650f961d4200ec00b00360324024800d0112003c07d811120561dcc75f80ff0085003e03681c301463f94014800f023602940e0400f801e01f200dc00500160004076800d0112139c00d811100da070c1fe80a31fca0194090821100760ae400e803d096d006e00284e7000203b4032800b009206ac815877b0f4a05b40a482f522760adc0954001800a002c0068089009e0124161800101521b4c1fd80fb20561dec3d281c50b4a176429f818102be092c1928055056e04a2006c00b00920b0c0678001015203ec1df4003800e002c08e800d0092006c001800509ce01940058049023202440378131005a093c17189e48037002c002800d023a012408c80e306a20324295801b0236007c04880a901f601bc098902b01c227cc3b98777025603e475f8783093e02b482a9303104e0b143cd809f0179007e005804901da031c97e9259106a3044166401b8016012408e8003800600660ad80ec801b002c002811d001a0aec01c80ed018e006408880a301d63e2c9bc80648033002c01380490d620464815877b0ef23e14772814b03fd0036005800d0146012407d80a90032006c1db814b213e022200cc00b001a012405180fb0152009c00c401b8016003402480a301f602a408e801300330efc044401381520fec67e816907350026005804920561de47728008801b002c0068003015201e40d58a3b009240ac3bc8ee50026002620e83e30012032424e8add098a022421d80270731004e0058049035640ac3bb87830ee63afc3bd87a500f204c462980fd01c628ec01c811d0136027407f804b0192009c24e808915ba433c0bc85170a7e05ec053920e801b02a40058049001a052c044400d83560162002c00b001a01e40028711000e0474039835701cd003600580130e22001405486e4800b006c00682c3004a107c009871101ba07c400c80a1000a00d2006c00d0072028c00f8037106d006e01080070302006a010c00b0042004c388802b000e008c01882870a5e007c06381c30a26) (q (ReplayFast.packedGroup 1 0xc20e800700f2003401c804901f6045c040877b0ee61ed475f80ff1ec20282001c003012200440028c5301fa044408b80fb20561dcc3bb87791d7e) (ReplayFast.packedGroup 0 0xb000601240008111000e02a4063800f00320472000c00b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33688 : (runProg 6 (evenMask 217) (s33688,get4 s33688 0) p33688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h18 h38 h52 h56 h71 h74 h80 h82 h85 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s33688 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1223 u56 56),(R Z4777 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1940 101),(R Z5857 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2856,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R Z4004 u8 8),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u91 Z1393 91),Z5083,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2262 108),Z6524,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3094 108),(R Z7806 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4276,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,(R Z5369 u56 56),Z1534,Z1534⟩,⟨Z2418,Z6839,Z2418,Z2418⟩,Z3247⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4544,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5602,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2656 52),Z7022,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1240,(R Z4810 u8 8),Z1240,Z1240⟩,⟨Z2016,(R Z6000 u104 104),Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7647,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4068,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1425 91),Z5127,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),(R Z6609 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z706,Z4340,Z706,Z706⟩,⟨Z1550,Z5402,Z1550,Z1550⟩,⟨(R (R Z2458 u16 16) u44 44),Z6872,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3277⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4608 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u101 Z2732 101),(R (R Z7306 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4875 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2137 10),(R (R Z6306 u16 16) u80 80),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2945 121),Z7688,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4136,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨Z2348,(R Z6723 u104 104),Z2348,Z2348⟩,Z3187⟩,⟨⟨(R u71 Z765 71),Z4416,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1586 91),Z5440,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2544 52),(R (R Z6941 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3306⟩,⟨⟨(R u85 Z1125 85),Z4672,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1825,(R Z5749 u56 56),Z1825,Z1825⟩,⟨Z2784,(R (R Z7425 u16 16) u80 80),Z2784,Z2784⟩,Z3589⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u27 Z1372 27),(R Z4902 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2203 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),(R Z7746 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4204,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1515,Z5310,Z1515,Z1515⟩,⟨Z2379,(R (R Z6791 u16 16) u80 80),Z2379,Z2379⟩,Z3206⟩,⟨⟨Z936,Z4480,Z936,Z936⟩,⟨(R Z1632 u16 16),Z5472,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2594,Z6995,Z2594,Z2594⟩,Z3337⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),Z4732,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5788,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2824,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2824,Z2824⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4789 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1959 37),Z5872,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2889,(R (R Z7478 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z295 u69 69),(R Z4020 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1397 27),Z5090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2266 108),Z6546,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3106 57),(R Z7815 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4292,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1538,Z5373,Z1538,Z1538⟩,⟨Z2428,Z6846,Z2428,Z2428⟩,Z3259⟩,⟨⟨Z1032,Z4560,Z1032,Z1032⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R u52 Z2663 52),Z7029,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1244,(R Z4840 u8 8),Z1244,Z1244⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6066,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2933 121),Z7655,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z391,Z4084,Z391,Z391⟩,⟨(R u91 Z1429 91),Z5141,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2310 101),(R Z6622 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3160⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4360,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1558 27),Z5406,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,Z6882,Z2464,Z2464⟩,Z3292⟩,⟨⟨(R u18 Z1106 18),Z4624,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨(R u101 Z2740 101),(R Z7354 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4887 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2148,(R (R Z6313 u16 16) u80 80),Z2148,Z2148⟩,⟨(R u57 Z2949 57),Z7699,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1503,Z5184,Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z6729,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194⟩,⟨⟨Z830,Z4432,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6972,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3310⟩,⟨⟨Z1135,Z4688,Z1135,Z1135⟩,⟨(R u52 Z1834 52),Z5769,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2794,(R (R Z7431 u16 16) u80 80),Z2794,Z2794⟩,Z3595⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,⟨(R u91 Z1380 91),Z4918,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2998,Z7761,Z2998,Z2998⟩⟩,⟨⟨Z639,Z4220,Z639,Z639⟩,⟨Z1519,Z5322,Z1519,Z1519⟩,⟨Z2383,Z6820,Z2383,Z2383⟩,Z3210⟩,⟨⟨(R u91 Z964 91),Z4496,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,(R Z5504 u56 56),Z1643,Z1643⟩,⟨Z2632,Z7000,Z2632,Z2632⟩,Z3351⟩,⟨⟨(R u71 Z1184 71),(R Z4755 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1892 101),Z5805,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2831 u56 56),(R (R Z7451 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1232,(R Z4798 u8 8),Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R (R Z5971 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2907 u116 116),(R (R Z7486 u16 16) u80 80),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u71 Z334 71),(R (R Z4033 u8 8) u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1401 27),Z5096,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2270 108),Z6568,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3123 57),Z7835,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z680,Z4308,Z680,Z680⟩,⟨Z1542,Z5379,Z1542,Z1542⟩,⟨Z2432,Z6853,Z2432,Z2432⟩,Z3264⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z4576 u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5643 u56 56),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2671 52),(R (R Z7296 u16 16) u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1248,(R Z4862 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2096 121),(R (R Z6233 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),(R Z7662 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1469 u21 21),Z5151,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2317 101),(R Z6628 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3178⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4376,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u27 Z1565 27),(R Z5412 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z6923,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3297⟩,⟨⟨Z1110,Z4640,Z1110,Z1110⟩,⟨Z1814,Z5718,Z1814,Z1814⟩,⟨Z2753,Z7367,Z2753,Z2753⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3859,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z4892 u8 8),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2160,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2160,Z2160⟩,⟨(R u57 Z2953 57),Z7735,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨Z2367,(R (R Z6781 u16 16) u80 80),Z2367,Z2367⟩,Z3198⟩,⟨⟨(R u18 Z896 18),Z4448,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1608,Z5458,Z1608,Z1608⟩,⟨Z2573,Z6977,Z2573,Z2573⟩,Z3314⟩,⟨⟨(R Z1147 u82 82),Z4700,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 Z1853 108),(R Z5775 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2800,(R (R Z7435 u16 16) u80 80),Z2800,Z2800⟩,Z3603⟩⟩,⟨⟨⟨Z192,Z3885,Z192,Z192⟩,⟨(R u91 Z1384 91),Z5020,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),Z6460,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7774 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z644,Z4236,Z644,Z644⟩,⟨Z1526,Z5343,Z1526,Z1526⟩,⟨Z2394,Z6826,Z2394,Z2394⟩,Z3233⟩,⟨⟨(R u91 Z973 91),Z4512,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1653 u80 80),Z5529,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2642 u116 116),Z7006,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3359⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),(R Z4759 u8 8),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1898 101),Z5841,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2840,(R (R Z7456 u16 16) u80 80),Z2840,Z2840⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1236,(R Z4805 u8 8),Z1236,Z1236⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5990,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7640,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4044 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1421 91),Z5121,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2275 108),Z6580,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z690 10),Z4324,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1546,(R Z5393 u56 56),Z1546,Z1546⟩,⟨Z2437,(R Z6860 u104 104),Z2437,Z2437⟩,Z3270⟩,⟨⟨(R u85 Z1072 85),Z4592,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1760,Z5658,Z1760,Z1760⟩,⟨(R u37 Z2703 37),(R (R Z7301 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3813,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1253,(R Z4866 u8 8),Z1253,Z1253⟩,⟨Z2112,Z6276,Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7675,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4116,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1482 85),Z5159,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,Z3182⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z4400,(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨(R u27 Z1572 27),Z5417,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3301⟩,⟨⟨(R u18 Z1114 18),(R Z4657 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1819,(R Z5734 u56 56),Z1819,Z1819⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7376 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R Z4898 u8 8) u56 56),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R Z2195 u44 44),(R (R Z6325 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),Z7740,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,Z4188,Z565,Z565⟩,⟨Z1511,Z5236,Z1511,Z1511⟩,⟨Z2374,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2374,Z2374⟩,Z3202⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z4464,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1628,Z5463,Z1628,Z1628⟩,⟨(R (R Z2590 u82 82) u116 116),Z6986,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3321⟩,⟨⟨(R Z1173 u7 7),(R Z4716 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1879 37),Z5780,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,(R (R Z7441 u16 16) u80 80),Z2804,Z2804⟩,Z3616⟩⟩,⟨⟨⟨Z247,(R Z3984 u8 8),Z247,Z247⟩,⟨(R u91 Z1389 91),Z5075,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z6494,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7789,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,Z4252,Z656,Z656⟩,⟨Z1530,Z5352,Z1530,Z1530⟩,⟨Z2406,Z6833,Z2406,Z2406⟩,Z3240⟩,⟨⟨Z985,Z4528,Z985,Z985⟩,⟨(R Z1657 u80 80),Z5596,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2649 52),(R Z7011 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3376⟩,⟨⟨Z1203,(R Z4765 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1936 101),(R Z5849 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2850,Z2850⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4783 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z5869 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2857,(R (R Z7474 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z287,(R Z4008 u8 8),Z287,Z287⟩,⟨Z1394,(R Z5084 u56 56),Z1394,Z1394⟩,⟨(R u108 Z2263 108),Z6536,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3097 108),(R Z7807 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z669 u69 69),Z4280,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,Z5370,Z1535,Z1535⟩,⟨Z2421,(R Z6840 u104 104),Z2421,Z2421⟩,Z3251⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4548,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5604 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2657 52),Z7024,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3415⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1241,(R Z4811 u8 8),Z1241,Z1241⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6042 u16 16) u80 80),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z7649,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z380 71),Z4072,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),(R Z6618 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨Z1551,Z5403,Z1551,Z1551⟩,⟨(R (R Z2460 u16 16) u44 44),Z6875,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3280⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4612,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨(R u101 Z2734 101),Z7334,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4876 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2138 u44 44),(R (R Z6308 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2946,Z7691,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1500,(R Z5179 u56 56),Z1500,Z1500⟩,⟨(R Z2350 u38 38),Z6725,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3188⟩,⟨⟨(R u71 Z768 71),Z4420,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1590 91),Z5441,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 (R u18 Z2545 18) 52),(R (R Z6943 u16 16) u80 80),(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩,Z3307⟩,⟨⟨(R u85 Z1129 85),Z4676,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u52 Z1828 52),Z5751,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2790,(R (R (R Z7426 u16 16) u80 80) u104 104),Z2790,Z2790⟩,Z3591⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u27 Z1377 27),Z4910,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2205 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),(R Z7747 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4208,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1516,Z5314,Z1516,Z1516⟩,⟨Z2380,(R (R Z6792 u16 16) u80 80),Z2380,Z2380⟩,Z3207⟩,⟨⟨(R u27 Z941 27),Z4484,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,(R Z5490 u56 56),Z1634,Z1634⟩,⟨(R u52 Z2597 52),Z6996,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3339⟩,⟨⟨(R u85 Z1178 85),(R Z4751 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1889 101),Z5796,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2827 u56 56),(R (R Z7447 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1229,(R Z4793 u8 8),Z1229,Z1229⟩,⟨(R u37 Z1960 37),Z5954,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2894,(R (R Z7480 u16 16) u80 80),Z2894,Z2894⟩⟩,⟨⟨(R Z296 u69 69),(R Z4024 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1398 27),Z5091,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2267 108),Z6552,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3110 57),(R Z7816 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4296,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1539,Z5376,Z1539,Z1539⟩,⟨Z2429,Z6847,Z2429,Z2429⟩,Z3260⟩,⟨⟨(R Z1036 u82 82),Z4564,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1726,Z5616,Z1726,Z1726⟩,⟨(R u52 Z2667 52),Z7035,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3762,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1245,(R Z4846 u8 8),Z1245,Z1245⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6070 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),Z7657,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4088,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1430 91),Z5142,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),(R Z6624 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3172⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4364,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u27 Z1559 27),(R Z5408 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),Z6883,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3293⟩,⟨⟨(R u18 Z1107 18),Z4628,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1799,Z5708,Z1799,Z1799⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7361,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3539⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨Z1307,(R Z4888 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2154 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2950 57),Z7702,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4160,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,(R Z5188 u56 56),Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z6730,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3195⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4436,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z5454,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 (R u18 Z2556 18) 52),Z6973,(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,Z3311⟩,⟨⟨Z1136,Z4692,Z1136,Z1136⟩,⟨(R u52 Z1837 52),(R Z5770 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2795,(R (R Z7432 u16 16) u80 80),Z2795,Z2795⟩,Z3596⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u91 Z1381 91),(R Z4948 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2251 108),(R (R Z6345 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7766,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z640,Z4224,Z640,Z640⟩,⟨Z1521,(R Z5323 u56 56),Z1521,Z1521⟩,⟨Z2388,(R Z6821 u104 104),Z2388,Z2388⟩,Z3211⟩,⟨⟨(R u91 Z967 91),(R Z4500 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,(R Z5505 u56 56),Z1645,Z1645⟩,⟨Z2636,(R Z7001 u104 104),Z2636,Z2636⟩,Z3352⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R Z4756 u8 8),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1894 101),(R Z5813 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2834,(R (R Z7452 u16 16) u80 80),Z2834,Z2834⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1233,(R Z4801 u8 8),Z1233,Z1233⟩,⟨(R u37 Z1972 37),(R (R Z5972 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7487 u16 16) u80 80),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z335 71),(R (R Z4035 u8 8) u56 56),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1402 27),Z5115,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2272 108),(R Z6569 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),Z7846,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,Z4312,Z681,Z681⟩,⟨Z1543,Z5380,Z1543,Z1543⟩,⟨Z2433,Z6854,Z2433,Z2433⟩,Z3265⟩,⟨⟨(R Z1040 u116 116),Z4580,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1750,(R Z5647 u56 56),Z1750,Z1750⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7297 u16 16) u80 80),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1249,(R Z4863 u8 8),Z1249,Z1249⟩,⟨(R u121 Z2100 121),(R (R Z6234 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R Z7664 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4104,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨(R u101 Z2320 101),Z6656,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3179⟩,⟨⟨Z724,Z4380,Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z5413 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z6924 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3298⟩,⟨⟨Z1111,Z4648,Z1111,Z1111⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨Z2771,(R Z7371 u104 104),Z2771,Z2771⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3860,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R Z1355 u82 82),(R (R Z4894 u8 8) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2168 u74 74),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2954 57),Z7736,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4176 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨Z2368,(R (R Z6782 u16 16) u80 80),Z2368,Z2368⟩,Z3199⟩,⟨⟨(R u18 Z898 18),Z4452,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1615,(R Z5460 u56 56),Z1615,Z1615⟩,⟨Z2584,Z6980,Z2584,Z2584⟩,Z3315⟩,⟨⟨Z1148,Z4704,Z1148,Z1148⟩,⟨(R u108 Z1859 108),Z5776,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2801,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2801,Z2801⟩,Z3613⟩⟩,⟨⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u91 Z1385 91),(R Z5038 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2255 108),(R Z6462 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,(R Z4240 u56 56),Z645,Z645⟩,⟨Z1527,Z5345,Z1527,Z1527⟩,⟨Z2401,Z6827,Z2401,Z2401⟩,Z3234⟩,⟨⟨(R u91 Z977 91),Z4516,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z5550,Z1654,Z1654⟩,⟨(R Z2644 u116 116),Z7007,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3372⟩,⟨⟨(R u71 Z1193 71),(R Z4761 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1899 101),(R Z5843 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2841,(R (R Z7458 u16 16) u80 80),Z2841,Z2841⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3747,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1237,(R Z4806 u8 8),Z1237,Z1237⟩,⟨(R u101 Z1998 101),Z5994,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),Z7643,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4048 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1422 91),(R Z5123 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z6596,Z2276,Z2276⟩,(R u121 Z3142 121)⟩,⟨⟨Z691,Z4328,Z691,Z691⟩,⟨Z1547,Z5397,Z1547,Z1547⟩,⟨Z2438,(R Z6861 u104 104),Z2438,Z2438⟩,Z3271⟩,⟨⟨(R u85 Z1077 85),Z4596,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1761,(R Z5659 u56 56),Z1761,Z1761⟩,⟨(R u37 Z2712 37),(R (R Z7302 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4867 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R (R Z6301 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z7676,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4120,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1483,Z5162,Z1483,Z1483⟩,⟨Z2341,Z6720,Z2341,Z2341⟩,Z3183⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4404,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u91 Z1580 91),Z5431,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨Z1115,(R Z4660 u56 56),Z1115,Z1115⟩,⟨(R u52 Z1821 52),Z5742,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7389,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R u27 Z1363 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R Z7742 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4192,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1512,Z5265,Z1512,Z1512⟩,⟨Z2376,(R (R Z6787 u16 16) u80 80),Z2376,Z2376⟩,Z3203⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z4468,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R Z1629 u16 16),Z5467,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2591 u82 82) u116 116),Z6990,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3322⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R Z4720 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u37 Z1880 37),Z5782,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2805,(R (R Z7442 u16 16) u80 80),Z2805,Z2805⟩,Z3617⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z5078,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),Z6496,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3052,Z7794,Z3052,Z3052⟩⟩,⟨⟨Z660,Z4256,Z660,Z660⟩,⟨Z1531,Z5361,Z1531,Z1531⟩,⟨Z2407,Z6834,Z2407,Z2407⟩,Z3241⟩,⟨⟨Z989,Z4532,Z989,Z989⟩,⟨(R Z1658 u80 80),Z5598,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2650 52),(R Z7013 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3378⟩,⟨⟨Z1206,(R Z4766 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z5851,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2853,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2853,Z2853⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4786 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z1957 u104 104),(R Z5870 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2858,(R (R Z7476 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z288,(R Z4012 u8 8),Z288,Z288⟩,⟨(R u27 Z1395 27),Z5085,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2264 108),(R Z6538 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3100 u116 116),(R Z7809 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z670 u69 69),Z4284,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1536,Z5371,Z1536,Z1536⟩,⟨Z2424,Z6842,Z2424,Z2424⟩,Z3257⟩,⟨⟨(R u52 Z1008 52),Z4552,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5605,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2661 52),Z7025,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1242,(R Z4812 u8 8),Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6044 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R Z7652 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z382 71),Z4076,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1427 91),Z5138,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2304 101),(R Z6620 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨Z717,Z4352,Z717,Z717⟩,⟨Z1552,(R Z5404 u56 56),Z1552,Z1552⟩,⟨(R (R Z2461 u16 16) u44 44),Z6876,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3283⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4616,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1786,(R Z5689 u56 56),Z1786,Z1786⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7343,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4882 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),Z7695,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,Z5180,Z1501,Z1501⟩,⟨(R Z2351 u38 38),Z6726,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3192⟩,⟨⟨(R u71 Z770 71),Z4424,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1591 91),Z5443,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2548 18),(R (R Z6944 u16 16) u80 80),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3308⟩,⟨⟨(R u85 Z1130 85),(R Z4680 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1830 52),Z5760,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2791,(R (R Z7428 u16 16) u80 80),Z2791,Z2791⟩,Z3593⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,⟨(R u91 Z1378 91),Z4912,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,(R (R Z6340 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z7754,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4212,Z618,Z618⟩,⟨Z1517,Z5320,Z1517,Z1517⟩,⟨Z2381,Z6818,Z2381,Z2381⟩,Z3208⟩,⟨⟨(R u27 Z945 27),Z4488,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,(R Z5495 u56 56),Z1636,Z1636⟩,⟨(R u52 Z2600 52),Z6998,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3341⟩,⟨⟨(R u71 Z1180 71),(R Z4752 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1890 101),(R Z5798 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2829 u56 56),(R (R Z7448 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3718,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1230,(R (R Z4795 u8 8) u56 56),Z1230,Z1230⟩,⟨(R u37 Z1961 37),(R (R Z5969 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2900,(R (R Z7481 u16 16) u80 80),Z2900,Z2900⟩⟩,⟨⟨(R Z297 u69 69),(R Z4028 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1399 27),Z5092,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),Z6562,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),(R Z7817 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4300 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1540,Z5377,Z1540,Z1540⟩,⟨Z2430,(R Z6848 u104 104),Z2430,Z2430⟩,Z3262⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4568,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1734 u2 2) u38 38),Z5619,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7036,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3439⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1246,(R (R Z4855 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u57 Z2067 57),(R Z6072 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z7658,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4092,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1446,(R Z5144 u56 56),Z1446,Z1446⟩,⟨(R u101 Z2313 101),(R Z6625 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3173⟩,⟨⟨(R Z721 u80 80),Z4368,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1560 27),Z5409,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3294⟩,⟨⟨(R u18 Z1108 18),Z4632,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1812,(R Z5713 u56 56),Z1812,Z1812⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7362 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3540⟩⟩,⟨⟨⟨Z149,Z3854,Z149,Z149⟩,⟨(R u10 Z1319 10),(R Z4889 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2155 108),(R (R Z6315 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2951 57),Z7703,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1505,(R Z5189 u56 56),Z1505,Z1505⟩,⟨Z2358,(R (R Z6764 u16 16) u80 80),Z2358,Z2358⟩,Z3196⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4440,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z5455,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 (R u18 Z2557 18) 52),(R Z6974 u104 104),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3312⟩,⟨⟨Z1137,(R Z4693 u56 56),Z1137,Z1137⟩,⟨(R u108 Z1846 108),Z5773,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2796,(R (R Z7433 u16 16) u80 80),Z2796,Z2796⟩,Z3599⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,⟨(R u91 Z1382 91),Z4980,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2252 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7771 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z642,Z4228,Z642,Z642⟩,⟨Z1524,Z5340,Z1524,Z1524⟩,⟨Z2389,Z6823,Z2389,Z2389⟩,Z3219⟩,⟨⟨(R u91 Z970 91),Z4504,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1647,Z5506,Z1647,Z1647⟩,⟨Z2639,Z7003,Z2639,Z2639⟩,Z3353⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),(R Z4757 u8 8),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1895 101),Z5829,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2837,Z2837⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1234,(R Z4803 u8 8),Z1234,Z1234⟩,⟨(R u101 Z1995 101),Z5986,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2909 u104 104),Z7633,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u71 Z336 71),(R (R Z4036 u8 8) u56 56),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u27 Z1403 27),Z5116,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2273 108),(R Z6570 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z688 10),Z4316,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1544,Z5381,Z1544,Z1544⟩,⟨Z2434,Z6855,Z2434,Z2434⟩,Z3267⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4584,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1752,(R Z5649 u56 56),Z1752,Z1752⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7298 u16 16) u80 80),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1250,(R (R Z4864 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u121 Z2102 121),(R (R Z6236 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),(R Z7665 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4108 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1475 85),Z5154,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2322 101),Z6665,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3180⟩,⟨⟨Z737,Z4384,Z737,Z737⟩,⟨(R u27 Z1570 27),(R Z5414 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R (R Z6934 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3299⟩,⟨⟨(R u18 Z1112 18),Z4652,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1817,Z5731,Z1817,Z1817⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7372 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3861,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z1356 u74 74),(R Z4896 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2170,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z7738,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4180,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1509,Z5198,Z1509,Z1509⟩,⟨Z2369,(R (R Z6783 u16 16) u80 80),Z2369,Z2369⟩,Z3200⟩,⟨⟨(R u18 Z901 18),(R Z4456 u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1617,Z5461,Z1617,Z1617⟩,⟨(R Z2588 u116 116),Z6982,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3316⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z4708,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5778,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2802,(R (R Z7438 u16 16) u80 80),Z2802,Z2802⟩,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3976 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1387 91),(R Z5053 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2256 108),Z6472,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7782,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4244,Z647,Z647⟩,⟨Z1528,(R Z5348 u56 56),Z1528,Z1528⟩,⟨Z2403,Z6829,Z2403,Z2403⟩,Z3236⟩,⟨⟨(R u91 Z980 91),Z4520,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1655 u80 80),Z5587,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2645 u116 116),Z7008,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3373⟩,⟨⟨(R u71 Z1194 71),(R Z4762 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1901 101),(R Z5847 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,(R (R Z7459 u16 16) u80 80),Z2843,Z2843⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1238,(R Z4807 u8 8),Z1238,Z1238⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5996,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u57 Z2918 57),(R Z7644 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4052,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1423 91),Z5124,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2278 37),(R Z6605 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z695 u16 16),Z4332,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1548,(R Z5399 u56 56),Z1548,Z1548⟩,⟨Z2443,(R Z6862 u104 104),Z2443,Z2443⟩,Z3274⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4600,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1762,Z5660,Z1762,Z1762⟩,⟨(R u37 Z2714 37),(R (R Z7304 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4869 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2126 10),(R (R Z6302 u16 16) u80 80),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2943 121),Z7679,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4128,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u85 Z1487 85),Z5172,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2342,Z6721,Z2342,Z2342⟩,Z3184⟩,⟨⟨(R u71 Z761 71),(R Z4408 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1584 91),Z5432,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2537,Z2537⟩,Z3304⟩,⟨⟨(R u85 Z1123 85),Z4664,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1822,(R Z5747 u56 56),Z1822,Z1822⟩,⟨Z2780,(R (R Z7423 u16 16) u80 80),Z2780,Z2780⟩,Z3578⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,⟨(R u27 Z1368 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2198 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R Z7743 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4196,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1513,Z5267,Z1513,Z1513⟩,⟨Z2377,(R (R Z6788 u16 16) u80 80),Z2377,Z2377⟩,Z3204⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z4472,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R Z1630 u16 16),Z5468,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2592 u82 82),Z6992,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3326⟩,⟨⟨(R u85 Z1175 85),Z4724,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1881 37),(R Z5783 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2806,(R (R Z7443 u16 16) u80 80),Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z3996 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z5079,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2260 108),Z6498,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3075 u44 44),(R Z7803 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z665 u69 69),Z4264,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1532,Z5366,Z1532,Z1532⟩,⟨Z2412,Z6836,Z2412,Z2412⟩,Z3245⟩,⟨⟨(R u18 Z1000 18),Z4536,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5599,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2651 52),(R Z7014 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3380⟩,⟨⟨Z1212,(R Z4767 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1938 101),(R Z5853 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2854,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2854,Z2854⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4787 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1958,(R Z5871 u56 56),Z1958,Z1958⟩,⟨Z2887,(R (R Z7477 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z294 u69 69),(R Z4016 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u27 Z1396 27),Z5089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2265 108),Z6545,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,(R Z7810 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨Z1537,Z5372,Z1537,Z1537⟩,⟨Z2427,Z6843,Z2427,Z2427⟩,Z3258⟩,⟨⟨Z1021,Z4556,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5606,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2662 52),Z7028,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1243,(R (R Z4834 u8 8) u56 56),Z1243,Z1243⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6062,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),Z7654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z385 71),Z4080,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1428 91),Z5139,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2307 101),(R Z6621 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4356 u56 56),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),Z5405,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),Z6881,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3291⟩,⟨⟨Z1095,Z4620,Z1095,Z1095⟩,⟨Z1787,(R Z5704 u56 56),Z1787,Z1787⟩,⟨(R u101 Z2738 101),Z7353,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2145 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),Z7696,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4152,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1502,Z5181,Z1502,Z1502⟩,⟨(R Z2353 u38 38),Z6728,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3193⟩,⟨⟨(R Z773 u80 80),Z4428,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z5451,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2553 52),(R (R Z6945 u16 16) u80 80),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3309⟩,⟨⟨(R u85 Z1131 85),Z4684,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1831,Z5767,Z1831,Z1831⟩,⟨Z2792,(R (R Z7429 u16 16) u80 80),Z2792,Z2792⟩,Z3594⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R u91 Z1379 91),Z4915,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,(R (R Z6342 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u121 Z2982 121),Z7756,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4216,Z621,Z621⟩,⟨Z1518,Z5321,Z1518,Z1518⟩,⟨Z2382,Z6819,Z2382,Z2382⟩,Z3209⟩,⟨⟨(R u27 Z954 27),Z4492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,Z5496,Z1641,Z1641⟩,⟨(R u52 Z2604 52),Z6999,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3343⟩,⟨⟨(R u71 Z1182 71),(R Z4753 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1891 101),(R Z5803 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2830 u56 56),(R (R Z7450 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1231,(R Z4797 u8 8),Z1231,Z1231⟩,⟨(R u37 Z1969 37),(R (R Z5970 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7482 u16 16) u80 80),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4032 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2269 108),Z6564,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),Z7834,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,Z4304,Z679,Z679⟩,⟨Z1541,(R Z5378 u56 56),Z1541,Z1541⟩,⟨Z2431,Z6851,Z2431,Z2431⟩,Z3263⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4572,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5634 u56 56),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7295 u16 16) u80 80),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1247,(R Z4857 u8 8),Z1247,Z1247⟩,⟨(R u121 Z2093 121),Z6084,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R Z7661 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨(R u101 Z2316 101),(R Z6626 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3174⟩,⟨⟨(R Z722 u74 74),Z4372,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1564 27),Z5410,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6922,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3295⟩,⟨⟨Z1109,(R Z4636 u56 56),Z1109,Z1109⟩,⟨Z1813,Z5716,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7365,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3545⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨(R u18 (R u10 Z1324 10) 18),(R (R Z4890 u8 8) u56 56),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u108 Z2157 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2952 57),(R Z7733 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4168,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1506,Z5190,Z1506,Z1506⟩,⟨Z2365,Z6774,Z2365,Z2365⟩,Z3197⟩,⟨⟨(R u18 Z894 18),Z4444,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u18 Z2560 18),Z6976,(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3313⟩,⟨⟨Z1141,(R Z4696 u56 56),Z1141,Z1141⟩,⟨Z1848,Z5774,Z1848,Z1848⟩,⟨Z2797,(R (R Z7434 u16 16) u80 80),Z2797,Z2797⟩,Z3602⟩⟩,⟨⟨⟨Z191,Z3883,Z191,Z191⟩,⟨(R u91 Z1383 91),Z5003,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),(R (R Z6348 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7773 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z643,Z4232,Z643,Z643⟩,⟨Z1525,Z5341,Z1525,Z1525⟩,⟨Z2392,Z6824,Z2392,Z2392⟩,Z3232⟩,⟨⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z5507,Z1650,Z1650⟩,⟨(R Z2641 u116 116),Z7004,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3357⟩,⟨⟨(R u85 Z1189 85),(R Z4758 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1896 101),(R Z5834 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,(R (R Z7455 u16 16) u80 80),Z2839,Z2839⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,(R Z4804 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1996 101),Z5988,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7634,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z346 71),(R Z4040 u8 8),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u27 Z1404 27),Z5118,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2274 108),(R Z6572 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z689 10),Z4320,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1545,(R Z5386 u56 56),Z1545,Z1545⟩,⟨Z2435,(R Z6857 u104 104),Z2435,Z2435⟩,Z3268⟩,⟨⟨(R u85 Z1070 85),Z4588,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1759,Z5657,Z1759,Z1759⟩,⟨Z2700,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2700,Z2700⟩,Z3449⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3811,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z1251,(R Z4865 u8 8),Z1251,Z1251⟩,⟨(R u121 Z2106 121),Z6254,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z7673,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4112,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1481 85),Z5156,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2325,(R (R Z6716 u16 16) u80 80),Z2325,Z2325⟩,Z3181⟩,⟨⟨Z740,Z4388,Z740,Z740⟩,⟨(R u27 Z1571 27),Z5415,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3300⟩,⟨⟨(R u18 Z1113 18),Z4656,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7374 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z4897 u8 8),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R Z2193 u44 44),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2974 121),Z7739,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4184,Z560,Z560⟩,⟨Z1510,(R Z5204 u56 56),Z1510,Z1510⟩,⟨Z2371,(R (R Z6784 u16 16) u80 80),Z2371,Z2371⟩,Z3201⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4460,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1621,Z5462,Z1621,Z1621⟩,⟨(R (R Z2589 u82 82) u116 116),Z6983,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3317⟩,⟨⟨(R Z1170 u21 21),(R Z4712 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1878 37),(R Z5779 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2803,(R (R Z7439 u16 16) u80 80),Z2803,Z2803⟩,Z3615⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3980 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),Z5073,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2257 108),Z6473,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7785,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨Z1529,Z5350,Z1529,Z1529⟩,⟨Z2404,Z6830,Z2404,Z2404⟩,Z3239⟩,⟨⟨(R u91 Z982 91),Z4524,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1656 u80 80),Z5595,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2646,(R Z7010 u104 104),Z2646,Z2646⟩,Z3375⟩,⟨⟨Z1201,(R (R Z4764 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5848 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2845,(R (R Z7460 u16 16) u80 80),Z2845,Z2845⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1239,(R (R Z4809 u8 8) u56 56),Z1239,Z1239⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5998 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u57 Z2925 57),Z7646,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4060,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1424 91),Z5125,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2285 37),(R Z6606 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z705,Z4336,Z705,Z705⟩,⟨Z1549,Z5401,Z1549,Z1549⟩,⟨Z2449,Z6869,Z2449,Z2449⟩,Z3276⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4604,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨(R u101 Z2729 101),(R (R Z7305 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4874 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2135 10),(R (R Z6305 u16 16) u80 80),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2944 121),Z7680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4132,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u85 Z1493 85),(R Z5174 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2345,Z6722,Z2345,Z2345⟩,Z3186⟩,⟨⟨(R u71 Z764 71),Z4412,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1585 91),Z5434,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R (R Z6940 u16 16) u80 80),Z2541,Z2541⟩,Z3305⟩,⟨⟨(R u85 Z1124 85),Z4668,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1824 52),(R Z5748 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2781,(R (R Z7424 u16 16) u80 80),Z2781,Z2781⟩,Z3579⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨(R u27 Z1369 27),(R Z4901 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2201 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R Z7745 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4200,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1514,Z5276,Z1514,Z1514⟩,⟨Z2378,(R (R Z6790 u16 16) u80 80),Z2378,Z2378⟩,Z3205⟩,⟨⟨(R u18 (R Z909 u2 2) 18),Z4476,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R Z1631 u16 16),Z5470,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6993 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3331⟩,⟨⟨(R u85 Z1176 85),Z4728,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1885 37),(R Z5785 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2821,(R (R Z7444 u16 16) u80 80),Z2821,Z2821⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4000 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1392 91),Z5082,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2261 108),Z6500,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3090 108),(R Z7805 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4272,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1533,Z5368,Z1533,Z1533⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,Z3246⟩,⟨⟨(R u18 Z1001 18),(R Z4540 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5601,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2655 52),(R Z7015 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3412⟩,⟨⟨(R Z1222 u8 8),(R Z4776 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1939 101),Z5854,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2855,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2855,Z2855⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33688 ok33688)
