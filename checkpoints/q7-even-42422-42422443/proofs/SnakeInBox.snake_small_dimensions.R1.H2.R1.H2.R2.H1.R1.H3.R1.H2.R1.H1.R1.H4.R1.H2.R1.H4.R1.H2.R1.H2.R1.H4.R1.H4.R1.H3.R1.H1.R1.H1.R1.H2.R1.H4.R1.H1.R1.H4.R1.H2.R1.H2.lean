import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s16504 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9445426597056309575692) (lf 155655) (lf 155655)) (lf 35738221977645) (lf 69826438291503) (lf 1144050654458658936)) (node (node (lf 14429708439) (lf 90169885884436) (lf 14429708439) (lf 14429708439)) (lf 126458200178887) (lf 8389369917) (lf 9371972902526925963304)) (node (node (lf 15503532199) (lf 7305793455477668479024) (lf 15503532199) (lf 15503532199)) (lf 16443416773) (lf 3162411) (lf 9150611991234194735176)) (node (lf 12953460911) (lf 123710025162911) (lf 3408255) (lf 1071955129416925232))) (node (node (node (lf 1006706695) (lf 7231916387398939181068) (lf 1006706695) (lf 1006706695)) (lf 139100905971885) (lf 2056437) (lf 7379472334386467536924)) (node (node (lf 119859250954395) (lf 96767358402586) (lf 119859250954395) (lf 119859250954395)) (lf 181425459019842) (lf 9445881521099733975230) (lf 9298023798844391161900)) (node (node (lf 163830319906850) (lf 8781650087062056714310) (lf 163830319906850) (lf 163830319906850)) (lf 14430052505) (lf 3178821) (lf 806221308240166920)) (node (lf 6936804533563976614036) (lf 1843421) (lf 1026906486611935260) (lf 7305541231908302716936))) (node (node (node (lf 918828892453732493) (lf 8781541968785162420236) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325087) (lf 16980582645) (lf 8264916051025648255006)) (node (node (lf 121506572181645) (lf 120958090969136) (lf 121506572181645) (lf 121506572181645)) (lf 7449862223) (lf 17249067257) (lf 9150620983040286703660)) (node (lf 3288702989) (lf 6376104027) (lf 3293515) (lf 806234502648332300)) (node (lf 1368215) (lf 125909249589412) (lf 1026915282704957484) (lf 108860778528776))) (node (node (node (lf 11879456909) (lf 120955809267726) (lf 11879456909) (lf 11879456909)) (lf 680003) (lf 1153058410315284664) (lf 8265006128515753967656)) (node (node (lf 999903581552459926) (lf 130855172161606) (lf 999903581552459926) (lf 999903581552459926)) (lf 1843401) (lf 3326221) (lf 9298023806540972556346)) (node (lf 7449468943) (lf 12839492374438441861148) (lf 3162479) (lf 16577331248)) (node (lf 16711622825) (lf 8121000009) (lf 1144019868133081152) (lf 8191237149027105013768)))) (node (node (node (node (lf 548899) (lf 107761535320076) (lf 548899) (lf 548899)) (lf 68723839311917) (lf 16040943847) (lf 9297933715856727310360)) (node (node (lf 10268893321) (lf 108861583835156) (lf 10268893321) (lf 10268893321)) (lf 4899528713) (lf 1153060609606975708) (lf 8264925065921484406828)) (node (node (lf 26940786647049) (lf 9445615774628938547260) (lf 26940786647049) (lf 26940786647049)) (lf 14967038163) (lf 3309867) (lf 9298276015816687157320)) (node (lf 12953460905) (lf 9371954918371161194702) (lf 1144039658134208579) (lf 1112511166905303108))) (node (node (node (lf 40134926082057) (lf 8781442889593360089100) (lf 40134926082057) (lf 40134926082057)) (lf 9298023808194401697948) (lf 2056439) (lf 9150485866255372320796)) (node (node (lf 51129237069845) (lf 130852219371546) (lf 51129237069845) (lf 51129237069845)) (lf 1794255) (lf 70927023841377) (lf 9150485875051465343020)) (node (lf 3288703013) (lf 16711852233) (lf 3293509) (lf 9127780360)) (node (lf 9002857884217955877012) (lf 15504023779) (lf 1026907586123563038) (lf 78074452492296))) (node (node (node (lf 1216014783430770703) (lf 9445723834631716569100) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 17114325151) (lf 16980549845) (lf 7379472340983537303592)) (node (node (lf 990895282651873428) (lf 107764756545596) (lf 990895282651873428) (lf 990895282651873428)) (lf 1827023) (lf 3252619) (lf 9372080991117006307372)) (node (lf 103915728511141) (lf 14832853203) (lf 3342685) (lf 1112497969007476748)) (node (lf 3825639465) (lf 7449927751) (lf 837768496401563700) (lf 140746616209416))) (node (node (node (lf 1220629) (lf 7231862345302922264590) (lf 1220629) (lf 1220629)) (lf 1459212463588810818) (lf 16980599003) (lf 8265042157312772997160)) (node (node (lf 1351717) (lf 140752387571806) (lf 1351717) (lf 1351717)) (lf 14430150867) (lf 3260687) (lf 9150611983537613340730)) (node (lf 131403384938639) (lf 8265136760400524181660) (lf 3309935) (lf 16577495108)) (node (lf 4094124059) (lf 1621361843396968488) (lf 1035937875122503752) (lf 8191345235418162102280)))) (node (node (node (node (lf 1613961) (lf 130851279847436) (lf 1613961) (lf 1613961)) (lf 68723570810909) (lf 17114718415) (lf 9371954879332323426328)) (node (node (lf 828746454143238280) (lf 140747421515796) (lf 828746454143238280) (lf 828746454143238280)) (lf 13490512069) (lf 1153060609204125884) (lf 7084360466799689891884)) (node (node (lf 97318121824421) (lf 8191246189211708604484) (lf 97318121824421) (lf 97318121824421)) (lf 9076798001593970114710) (lf 3309873) (lf 9298276029010826690656)) (node (lf 434227) (lf 9371954918370892693662) (lf 900803498022076440) (lf 1071965574978715718))) (node (node (node (lf 13490266249) (lf 8781496932788888633356) (lf 13490266249) (lf 13490266249)) (lf 4362592287) (lf 2056403) (lf 9371954881531346681884)) (node (node (lf 51129237020685) (lf 108862657576996) (lf 51129237020685) (lf 51129237020685)) (lf 1679557) (lf 70927023611969) (lf 9371909854331165917228)) (node (lf 3020201997) (lf 16711753881) (lf 3227975) (lf 891811141637423112)) (node (lf 1515687) (lf 1876069) (lf 1026913083681701928) (lf 7305550239107557474312))) (node (node (node (lf 113261375783055) (lf 6493920524759159963662) (lf 113261375783055) (lf 113261375783055)) (lf 106115557171377) (lf 1040503) (lf 9297933724652820332584)) (node (node (lf 10551960982613777399830) (lf 140750105870396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16040714439) (lf 3211529) (lf 8264979113515059462196)) (node (lf 103365704188044) (lf 14967070875) (lf 3375457) (lf 806241099852414990)) (node (lf 12953526453) (lf 1108012517094375590) (lf 1144013271063314484) (lf 8117306057544056471560))) (node (node (node (lf 46732801187861) (lf 8191147080333092323342) (lf 46732801187861) (lf 46732801187861)) (lf 98531217821735768226848834) (lf 17114816699) (lf 9298059825442386935848)) (node (node (lf 99517413531813) (lf 8117414159328276348964) (lf 99517413531813) (lf 99517413531813)) (lf 51132995625029) (lf 3277083) (lf 9298167925027583557696)) (node (lf 1071961176731410574) (lf 1826911) (lf 3252619) (lf 17181892736)) (node (lf 1126004372998078618) (lf 137454927306978) (lf 1117015862554853472) (lf 6493920523659648335884)))) (node (node (node (node (lf 1351829) (lf 7231862344203410636812) (lf 1351829) (lf 1351829)) (lf 106115557073053) (lf 2105521) (lf 8486258964412544385052)) (node (node (lf 120407194837147) (lf 8191237155624174780436) (lf 120407194837147) (lf 120407194837147)) (lf 1646789) (lf 115457138711704186634616894) (lf 7379562415175108132908)) (node (node (lf 792726454291169416) (lf 8781641078763290329156) (lf 792726454291169416) (lf 792726454291169416)) (lf 15101255881) (lf 3424567) (lf 9298276031209849946212)) (node (lf 93091568007182266614972436) (lf 15101321437) (lf 774704907478728732) (lf 76974940848136))) (node (node (node (lf 17985536013) (lf 8781532961585907662860) (lf 17985536013) (lf 17985536013)) (lf 12953575599) (lf 1728691) (lf 9372062967922403770396)) (node (node (lf 121506572230805) (lf 140748495257636) (lf 121506572230805) (lf 121506572230805)) (lf 14832738445) (lf 70926620958785) (lf 8486529189186280128556)) (node (lf 368653) (lf 1117010369560772760) (lf 3162443) (lf 1112473779751305228)) (node (lf 1466535) (lf 6778560549) (lf 1144006673993547816) (lf 90169080578056))) (node (node (node (lf 97316511015049) (lf 96766553096206) (lf 97316511015049) (lf 97316511015049)) (lf 1153027620231119024) (lf 2023655) (lf 8486285992607378423848)) (node (node (lf 122606218043535) (lf 130855037943876) (lf 122606218043535) (lf 122606218043535)) (lf 16040714383) (lf 3195149) (lf 9298023803242437673012)) (node (lf 26941189316623) (lf 1810525) (lf 3244397) (lf 9932529684)) (node (lf 12953526441) (lf 6913040425) (lf 1008911879311720512) (lf 8117360100739585015816))) (node (node (node (lf 2080579607) (lf 8117450176030667472910) (lf 2080579607) (lf 2080579607)) (lf 127008023060679) (lf 8389615709) (lf 9371954888128416448552)) (node (node (lf 12148121765) (lf 9445624768634053771300) (lf 12148121765) (lf 12148121765)) (lf 14295916741) (lf 3195173) (lf 9372062987713613070400)) (node (lf 1369121227842879528) (lf 69825364451359) (lf 3219847) (lf 1071955128611618852)) (node (lf 68723839311931) (lf 24428642348) (lf 1117018061578109028) (lf 6493947545257412608012))))) (node (node (node (node (node (lf 286727) (lf 90169349013516) (lf 286727) (lf 286727)) (lf 35738221977629) (lf 1648386740300070990) (lf 1144052853481914492)) (node (node (lf 13745439023113) (lf 96766955749396) (lf 13745439023113) (lf 13745439023113)) (lf 1646665) (lf 139105067049149) (lf 9150620980841263448104)) (node (node (lf 15503581351) (lf 8191237171017337569328) (lf 15503581351) (lf 15503581351)) (lf 16443416725) (lf 3195179) (lf 9298185943824139583560)) (node (lf 11879702673) (lf 140202699612375) (lf 3178881) (lf 1112510066856788028))) (node (node (node (lf 4764803079) (lf 7305703363693911605260) (lf 4764803079) (lf 4764803079)) (lf 139100905971869) (lf 2007267) (lf 8264916049926136627228)) (node (node (lf 119859250970779) (lf 107762474844186) (lf 119859250970779) (lf 119859250970779)) (lf 1695949) (lf 9445881518900173848766) (lf 9371810775139363586092)) (node (node (lf 163831125229612) (lf 8781650099156684619868) (lf 163831125229612) (lf 163831125229612)) (lf 15101239497) (lf 3195205) (lf 806222407751811080)) (node (lf 9002857885867424759972) (lf 17248821469) (lf 1116978479159509020) (lf 8117197971152999383048))) (node (node (node (lf 1171471) (lf 9445624755439914237964) (lf 1171471) (lf 1171471)) (lf 17114325179) (lf 16712114405) (lf 9371720695450234617886)) (node (node (lf 121508719730837) (lf 122057602613296) (lf 121508719730837) (lf 121508719730837)) (lf 6375989263) (lf 17249050873) (lf 9298194935630231552044)) (node (lf 4094009381) (lf 6241869851) (lf 3342667) (lf 806241099718197260)) (node (lf 2023591) (lf 1099004218327990436) (lf 1116987275252531244) (lf 120955406614536))) (node (node (node (lf 11879456905) (lf 122055320911886) (lf 11879456905) (lf 11879456905)) (lf 811075) (lf 8523849851) (lf 9150449844055423057960)) (node (node (lf 999903581552459918) (lf 122060555403356) (lf 999903581552459918) (lf 999903581552459918)) (lf 1646737) (lf 3162383) (lf 8412616119798322495546)) (node (lf 97318524477583) (lf 12839492372788973043740) (lf 3211631) (lf 13153894451)) (node (lf 16711622809) (lf 8120999977) (lf 954873081829687368) (lf 8781532959386884407304)))) (node (node (node (node (lf 1155209) (lf 108861046964236) (lf 1155209) (lf 1155209)) (lf 68723839311901) (lf 17114718443) (lf 8265006119719660945432)) (node (node (lf 10268876937) (lf 120956211920916) (lf 10268876937) (lf 10268876937)) (lf 4899512329) (lf 1153060609606975676) (lf 8412499018511429255212)) (node (node (lf 3288670245) (lf 8117459208518689669180) (lf 3288670245) (lf 3288670245)) (lf 14430134471) (lf 3326251) (lf 9150612004428334268512)) (node (lf 11879653521) (lf 8265145767599913156766) (lf 702645114417414168) (lf 1071964475467087940))) (node (node (node (lf 1188972293469052934) (lf 7231970430594467725324) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 9298023808194401632412) (lf 2023651) (lf 9298059818845317169180)) (node (node (lf 33537051025421) (lf 96768029491236) (lf 33537051025421) (lf 33537051025421)) (lf 1925327) (lf 70927023841345) (lf 9298059827641410191404)) (node (lf 3288702989) (lf 16711852185) (lf 3342661) (lf 806234502379896840)) (node (lf 93696104730989123072213014) (lf 15772459235) (lf 774711504548495400) (lf 6051171642093026263048))) (node (node (node (lf 9961593105864873598982) (lf 8781650055176219508748) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1581121) (lf 16443547829) (lf 8264916056523206393896)) (node (node (lf 990895282651824268) (lf 108864268189756) (lf 990895282651824268) (lf 990895282651824268)) (lf 1958095) (lf 3318163) (lf 8486529190285791756334)) (node (lf 103915728511117) (lf 16846135515) (lf 3162463) (lf 1071955127001006092)) (node (lf 4362543129) (lf 131407143526599) (lf 864790094165835828) (lf 6493992579054663139336))) (node (node (node (lf 29139004497941) (lf 7305649321597894688782) (lf 29139004497941) (lf 29139004497941)) (lf 1459221259681833026) (lf 16980598971) (lf 8412616109902717845544)) (node (node (lf 10773348923201055662114) (lf 140753461313646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 14698586323) (lf 3293455) (lf 9371846814931498893376)) (node (lf 131404458745999) (lf 9298167940976811344028) (lf 3342703) (lf 15973376110)) (node (lf 105016045559963) (lf 1621351947657871400) (lf 1135017066924834888) (lf 8781641045777941495816)))) (node (node (node (node (lf 1220749) (lf 140746884644876) (lf 1220749) (lf 1220749)) (lf 68723570745373) (lf 17114718383) (lf 6346436651858344083484)) (node (node (lf 10404224882845128286226) (lf 7231862348601457147924) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1646791) (lf 2089087) (lf 9297969755648862617644)) (node (node (lf 101716705222821) (lf 8781541999571487998020) (lf 101716705222821) (lf 101716705222821)) (lf 15101255893) (lf 3326257) (lf 9372063005305799114848)) (node (lf 1482931) (lf 1843297) (lf 1116976280136253464) (lf 1153030368271532102))) (node (node (node (lf 900812294652559497) (lf 7305793435686459179020) (lf 900812294652559497) (lf 900812294652559497)) (lf 8523358271) (lf 2056371) (lf 9150611967044938924060)) (node (node (lf 51131384569877) (lf 120957285662756) (lf 51131384569877) (lf 51131384569877)) (lf 1810637) (lf 70926889590881) (lf 9150593961442522431532)) (node (lf 368677) (lf 1117015867253227720) (lf 3293511) (lf 1071955126732570632)) (node (lf 1515671) (lf 958565) (lf 1035920282936459304) (lf 81372987424776))) (node (node (node (lf 927837191354318991) (lf 7305577264003856629774) (lf 927837191354318991) (lf 927837191354318991)) (lf 141300197728441) (lf 974935) (lf 9371720700947792756776)) (node (node (lf 87421577519247) (lf 108864805060676) (lf 87421577519247) (lf 87421577519247)) (lf 13893165199) (lf 3227913) (lf 9297996781644673400884)) (node (lf 1433647) (lf 14698569883) (lf 3309929) (lf 882803942785318926)) (node (lf 12416622761) (lf 1108016365720617126) (lf 864793392700719162) (lf 8191093033839028895752))) (node (node (node (lf 117110136316053) (lf 7305757407988951777294) (lf 117110136316053) (lf 117110136316053)) (lf 98530627489893313900199942) (lf 16846250171) (lf 9371846801737359360040)) (node (node (lf 11611218085) (lf 8117450188125295378468) (lf 11611218085) (lf 11611218085)) (lf 64327672045637) (lf 3293467) (lf 9371954901322555981888)) (node (lf 8781505959783715618958) (lf 69825498701911) (lf 3424633) (lf 806241101328810020)) (node (lf 1548349) (lf 8389435437) (lf 1135030261064368224) (lf 7305577262904345001996)))) (node (node (node (node (lf 1613973) (lf 7305649320498383061004) (lf 1613973) (lf 1613973)) (lf 139101174472877) (lf 17181819056) (lf 9150341751067296202780)) (node (node (lf 120409073901723) (lf 8781532965983954173972) (lf 120409073901723) (lf 120409073901723)) (lf 1646729) (lf 140203773386943) (lf 8265006130714777223212)) (node (node (lf 828755251310133384) (lf 9445723865418042146884) (lf 828755251310133384) (lf 828755251310133384)) (lf 16711950551) (lf 3350935) (lf 9372063007504822370404)) (node (lf 103916265447589) (lf 15101321437) (lf 864776900026302492) (lf 6493884492663606050824))) (node (node (node (lf 147337511141389) (lf 9445615748240659480588) (lf 147337511141389) (lf 147337511141389)) (lf 12953575583) (lf 9224480056518695862450) (lf 9372080982320913285148)) (node (node (lf 103914386186381) (lf 103365904662576) (lf 103914386186381) (lf 103914386186381)) (lf 6375989319) (lf 14167680482238421467232) (lf 9150611975841031946284)) (node (lf 26941055082509) (lf 1117015867253129368) (lf 3195211) (lf 9395658764)) (node (lf 1466519) (lf 6778560549) (lf 864785696119324716) (lf 96766150443016))) (node (node (node (lf 9731956873) (lf 103363622961166) (lf 9731956873) (lf 9731956873)) (lf 1153027620096901296) (lf 2023639) (lf 7379535391378320605224)) (node (node (lf 122608365592719) (lf 140750642741316) (lf 122608365592719) (lf 122608365592719)) (lf 1679561) (lf 3244301) (lf 9298167918430513791028)) (node (lf 34637904994319) (lf 68725987057749) (lf 3260781) (lf 9933086740)) (node (lf 12953526425) (lf 8121016393) (lf 1026926277821235264) (lf 8191147077034557440008))) (node (node (node (lf 5838675991) (lf 8781532962685419290638) (lf 5838675991) (lf 5838675991)) (lf 1035945575865450695) (lf 8658067549) (lf 8486529186987256873000)) (node (node (lf 1026919682631073957) (lf 8781641061171104284708) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14832804037) (lf 3227941) (lf 9372081002112122585152)) (node (lf 1369129474381414440) (lf 69825364418591) (lf 3416479) (lf 1153019921904435236)) (node (lf 33539064504365) (lf 200119438573612) (lf 1135032460087623780) (lf 7305604284502109274124))))) (node (node (node (node (node (lf 548871) (lf 96766418878476) (lf 548871) (lf 548871)) (lf 68723839311925) (lf 1648378493358686254) (lf 6346382606463792283672)) (node (node (lf 31337759285257) (lf 103364025614356) (lf 31337759285257) (lf 31337759285257)) (lf 4899528773) (lf 141304224522429) (lf 9298275998224501112872)) (node (node (lf 1384489) (lf 8781641067768174051376) (lf 1384489) (lf 1384489)) (lf 9003002017000365523092) (lf 3244331) (lf 9150620998433449492552)) (node (lf 11879686313) (lf 122610245099679) (lf 1008916274136809539) (lf 891820490371940420))) (node (node (node (lf 4764852231) (lf 8117360102938608271372) (lf 4764852231) (lf 4764852231)) (lf 139100905906333) (lf 2007251) (lf 9297933718055750565916)) (node (node (lf 1286173) (lf 108861986488346) (lf 1286173) (lf 1286173)) (lf 1794253) (lf 2105473) (lf 8265042159511796252716)) (node (lf 163831125213218) (lf 16711950549) (lf 3227973) (lf 9127223304)) (node (lf 9002857885867424759956) (lf 17248821469) (lf 1134992877669023772) (lf 8190984947447971807240))) (node (node (node (lf 1216014782356905990) (lf 8191345237617185357836) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 12819226783) (lf 16712114357) (lf 8412724190796216795166)) (node (node (lf 121508719730829) (lf 130853695766576) (lf 121508719730829) (lf 121508719730829)) (lf 7449731087) (lf 141304224751809) (lf 9298276000423524368428)) (node (lf 3020201997) (lf 6376087579) (lf 3178845) (lf 882803942651101196)) (node (lf 2023575) (lf 134155788124324) (lf 1135001673762045996) (lf 122054918258696))) (node (node (node (lf 792713258540826760) (lf 130851414065166) (lf 792713258540826760) (lf 792713258540826760)) (lf 1613893) (lf 17114833147) (lf 9298023796645367906344)) (node (node (lf 303139) (lf 130856648556636) (lf 303139) (lf 303139)) (lf 1843345) (lf 3211535) (lf 9150485882748046737466)) (node (lf 105015240155279) (lf 139103053766813) (lf 3260783) (lf 13154803780)) (node (lf 9150449853405299277976) (lf 6778593321) (lf 963880281084444744) (lf 8117459179931387346952)))) (node (node (node (node (lf 1220745) (lf 120955675049996) (lf 1220745) (lf 1220745)) (lf 33538661785629) (lf 17114718439) (lf 9150593950447406153752)) (node (node (lf 12416393365) (lf 122055723565076) (lf 12416393365) (lf 12416393365)) (lf 1477220814650114056) (lf 9445872513900345000124) (lf 9371729710346070769708)) (node (node (lf 2751766537) (lf 8781641074365243818044) (lf 2751766537) (lf 2751766537)) (lf 14967038151) (lf 3178801) (lf 9298185957018279116896)) (node (lf 12953460881) (lf 9371954918371161194654) (lf 774702708455473176) (lf 1112519962998456388))) (node (node (node (lf 1188989885655097350) (lf 7305757406889440149516) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 9298010295745849426076) (lf 2023603) (lf 9150593952646429409308)) (node (node (lf 51129237069837) (lf 103365099356196) (lf 51129237069837) (lf 51129237069837)) (lf 1925339) (lf 70927023808609) (lf 9371846803936382615596)) (node (lf 401453) (lf 16711950537) (lf 3162439) (lf 806241099449761800)) (node (lf 1515699) (lf 15772475619) (lf 864783497096069160) (lf 6936615357632695353352))) (node (node (node (lf 96217938927759) (lf 9445804899425009385484) (lf 96217938927759) (lf 96217938927759)) (lf 70922862567473) (lf 16443416757) (lf 8412490009113151242280)) (node (node (lf 1302559) (lf 120958896275516) (lf 1302559) (lf 1302559)) (lf 1695887) (lf 3383707) (lf 9150611976940543574062)) (node (lf 96768634421388) (lf 14832853147) (lf 3277151) (lf 12013649934)) (node (lf 8120705081) (lf 131407143297191) (lf 900818891184865332) (lf 6936714436824497684488))) (node (node (node (lf 46731190542357) (lf 8117306060842591354894) (lf 46731190542357) (lf 46731190542357)) (lf 1459221260487139394) (lf 17114816747) (lf 8486403086197690269736)) (node (node (lf 10773348927599370608674) (lf 7231916400593078714404) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 119861130461395) (lf 3326223) (lf 8412724209487914467392)) (node (lf 1071961176731410598) (lf 9298167940976811278492) (lf 3359091) (lf 17180917811)) (node (lf 1126004373065261234) (lf 16040943843) (lf 1144024266179592264) (lf 78074720927756)))) (node (node (node (node (lf 1351821) (lf 6493992581253686394892) (lf 1351821) (lf 1351821)) (lf 103916399599773) (lf 2105583) (lf 7379454319987958022172)) (node (node (lf 10404368998033204142098) (lf 7305649324896429572116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13490512009) (lf 70927023726687) (lf 7084387488397454164012)) (node (node (lf 101716705222793) (lf 9445624786226239815748) (lf 101716705222793) (lf 101716705222793)) (lf 14430150857) (lf 3375413) (lf 9372081019704308629600)) (node (lf 1532083) (lf 70925010329693) (lf 1143997877900525592) (lf 1153057309057876060))) (node (node (node (lf 1155085) (lf 8117450174931155845132) (lf 1155085) (lf 1155085)) (lf 4228243487) (lf 1859795) (lf 9150620974244193681436)) (node (node (lf 51131384569869) (lf 122056797306916) (lf 51131384569869) (lf 51131384569869)) (lf 1679501) (lf 70926889590849) (lf 9298167914032467279916)) (node (lf 4094009357) (lf 1008923978503880856) (lf 3342663) (lf 1153019920025387016)) (node (lf 2023609) (lf 827461) (lf 1116985076229275688) (lf 6493920521460625080328))) (node (node (node (lf 113261375897743) (lf 9445399576558056931342) (lf 113261375897743) (lf 113261375897743)) (lf 1153027620231151800) (lf 2040055) (lf 7379481348182792060968)) (node (node (lf 105014032031887) (lf 120959433146436) (lf 105014032031887) (lf 105014032031887)) (lf 16040845519) (lf 3326217) (lf 8265006135112823734324)) (node (lf 3288719375) (lf 16846119067) (lf 3178861) (lf 891811142040076302)) (node (lf 12416622745) (lf 8121016421) (lf 1135009370343440442) (lf 7231916385199915925512))) (node (node (node (lf 14295670933) (lf 8117414147233648443406) (lf 14295670933) (lf 14295670933)) (lf 98531217785703672605851654) (lf 16846119099) (lf 8412724196293774934056)) (node (node (lf 125906229469349) (lf 8191237164420267802660) (lf 125906229469349) (lf 125906229469349)) (lf 51132995510293) (lf 3326235) (lf 9298185939426093072448)) (node (lf 1450033) (lf 53332690001951) (lf 3449251) (lf 882803944261713956)) (node (lf 35738222026805) (lf 24428642404) (lf 1144037460319125600) (lf 84671790792716)))) (node (node (node (node (lf 1613989) (lf 8117306059743079727116) (lf 1613989) (lf 1613989)) (lf 139101174472861) (lf 111830139851395718072385586) (lf 6641602571436743295004)) (node (node (lf 102265185861787) (lf 8781541973183208931348) (lf 102265185861787) (lf 102265185861787)) (lf 745551) (lf 9445881521099734106334) (lf 8412580083304722071596)) (node (node (lf 828759099802173576) (lf 8781650085962545086532) (lf 828759099802173576) (lf 828759099802173576)) (lf 15101255833) (lf 3375425) (lf 9372081021903331885156)) (node (lf 103916265447573) (lf 1843423) (lf 900805697045331996) (lf 6936606350433440595976))) (node (node (node (lf 147337511141389) (lf 8117459182130410602508) (lf 147337511141389) (lf 147337511141389)) (lf 17114341567) (lf 8389599349) (lf 6346436652957855711262)) (node (node (lf 121506572230797) (lf 107763951239216) (lf 121506572230797) (lf 121506572230797)) (lf 7449731143) (lf 141304359002361) (lf 9298185928430976794668)) (node (lf 3288703013) (lf 1117015867118911640) (lf 3244363) (lf 12013633548)) (node (lf 1564839) (lf 134155788370116) (lf 900814493138354220) (lf 103363220307976))) (node (node (node (lf 11879456911) (lf 107761669537806) (lf 11879456911) (lf 11879456911)) (lf 565315) (lf 13872528070710259515448) (lf 8412553059507934543912)) (node (node (lf 855771350710796430) (lf 120959567364166) (lf 855771350710796430) (lf 855771350710796430)) (lf 1843405) (lf 3260685) (lf 9298185932829023305780)) (node (lf 61027123601455) (lf 68725987057693) (lf 3309933) (lf 1112497969544347668)) (node (lf 16711688377) (lf 8121016361) (lf 1116998270368809024) (lf 7305757404690416893960))) (node (node (node (lf 10671562903) (lf 9445615749340171108366) (lf 10671562903) (lf 10671562903)) (lf 117661570236615) (lf 8658067517) (lf 9150611973642008690728)) (node (node (lf 3154452519) (lf 8781650068370359042084) (lf 3154452519) (lf 3154452519)) (lf 16443482325) (lf 3309861) (lf 9371954905720602493000)) (node (lf 11879702701) (lf 105785658228184424664186958) (lf 3359103) (lf 882803945067020336)) (node (lf 68723570860085) (lf 200119438573612) (lf 1144039659342381156) (lf 8191048000041778364428))))) (node (node (node (node (node (lf 286739) (lf 103363488743436) (lf 286739) (lf 286739)) (lf 35738221912093) (lf 1648386740299874350) (lf 8264843990133075312664)) (node (node (lf 10268893333) (lf 107762072190996) (lf 10268893333) (lf 10268893333)) (lf 40136939708425) (lf 139104664395965) (lf 9372080988917983051816)) (node (node (lf 2751782921) (lf 8117450201319434911804) (lf 2751782921) (lf 2751782921)) (lf 1761367) (lf 3260715) (lf 9298194951023394340936)) (node (lf 12953460909) (lf 140202699612319) (lf 1144037459110920259) (lf 1112497972765573188))) (node (node (node (lf 1122313) (lf 8191147079233580695564) (lf 1122313) (lf 1122313)) (lf 9298023808194401697964) (lf 2007219) (lf 8486403079600620503068)) (node (node (lf 15944730714125) (lf 120956614574106) (lf 15944730714125) (lf 15944730714125)) (lf 1925325) (lf 70927023841401) (lf 8412616112101741101100)) (node (lf 1417261) (lf 15101239449) (lf 3260741) (lf 12013600776)) (node (lf 9002839869819446395028) (lf 2105569) (lf 1144000076923781148) (lf 8781280757807751200776))) (node (node (node (lf 1216014783430647814) (lf 8781641047976964751372) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 17114325167) (lf 16980549861) (lf 9371972897029367824414)) (node (node (lf 990878240020267148) (lf 140749300564016) (lf 990878240020267148) (lf 990878240020267148)) (lf 1695943) (lf 17249018049) (lf 9372062976718496792620)) (node (lf 4094009357) (lf 14967087323) (lf 3277149) (lf 891811141905858572)) (node (lf 9076653869361316282518) (lf 1892455) (lf 1144008873016803372) (lf 130851011411976))) (node (node (node (lf 1812111379) (lf 140747018862606) (lf 1812111379) (lf 1812111379)) (lf 11953940565910847266882) (lf 16980599019) (lf 9371810772940340330536)) (node (node (lf 6644080675) (lf 130856782774366) (lf 6644080675) (lf 6644080675)) (lf 1008919579920498832) (lf 3244303) (lf 9298167921729048674362)) (node (lf 131403519221903) (lf 9298167940976811344076) (lf 3285391) (lf 13154312260)) (node (lf 1531963) (lf 8120770601) (lf 1026930675867746376) (lf 8781541966586139164680)))) (node (node (node (node (lf 1351817) (lf 122055186694156) (lf 1351817) (lf 1351817)) (lf 68723570810925) (lf 16040911023) (lf 9298167903037351002136)) (node (node (lf 12416393353) (lf 130851816718356) (lf 12416393353) (lf 12416393353)) (lf 13490512069) (lf 1153060609606779068) (lf 6862999537914772619308)) (node (node (lf 3288670217) (lf 8117459212916736180292) (lf 3288670217) (lf 3288670217)) (lf 14430036119) (lf 3211569) (lf 9371972933313251541088)) (node (lf 7084346957107568115856) (lf 9371954918371161129118) (lf 864774701003046936) (lf 1153029268759904324))) (node (node (node (lf 1188989886728839174) (lf 8117414146134136815628) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 9298023808193998979228) (lf 2056419) (lf 9298167905236374257692)) (node (node (lf 33537050976269) (lf 107763145932836) (lf 33537050976269) (lf 33537050976269)) (lf 128657491869900) (lf 70927023808577) (lf 8265105209906579554348)) (node (lf 4094009381) (lf 16711950489) (lf 3211591) (lf 882803942382665736)) (node (lf 1564857) (lf 128658297356515) (lf 900812294115098664) (lf 7231763262812585050120))) (node (node (node (lf 113260302041231) (lf 81373390077966) (lf 113260302041231) (lf 113260302041231)) (lf 11806492703664705601592) (lf 991351) (lf 9150359772062875484200)) (node (node (lf 52228882915343) (lf 122058407919676) (lf 52228882915343) (lf 52228882915343)) (lf 14966972615) (lf 3178761) (lf 7084387492795500675124)) (node (lf 103365905588364) (lf 16846151899) (lf 3318163) (lf 806234502782550030)) (node (lf 3825541145) (lf 1108016365720846502) (lf 1135006071808557108) (lf 7231862342004387381256))) (node (node (node (lf 46732801155093) (lf 7231916388498450808846) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276964864197) (lf 17114816731) (lf 9150485872852442087464)) (node (node (lf 10773348927599370633253) (lf 7305757420083579682852) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1744981) (lf 3162395) (lf 9150593972437638709312)) (node (lf 1071953480082833550) (lf 9298167940976408625308) (lf 3391859) (lf 17180917879)) (node (lf 1126003273486450842) (lf 16846282987) (lf 1144030863249358932) (lf 81373255860236)))) (node (node (node (node (lf 1613965) (lf 6936714439023520940044) (lf 1613965) (lf 1613965)) (lf 139100906021037) (lf 1958065) (lf 8412471988117571960860)) (node (node (lf 102815008792731) (lf 7305793440084505690132) (lf 102815008792731) (lf 102815008792731)) (lf 13490512009) (lf 115457138711704186634747966) (lf 9297996777246626889772)) (node (node (lf 828759099802173604) (lf 8191345268403510935620) (lf 828759099802173604) (lf 828759099802173604)) (lf 16711868629) (lf 3359031) (lf 9150621013826612281444)) (node (lf 33538661720085) (lf 193522637217886) (lf 756690508969213980) (lf 5682227753418909384712))) (node (node (node (lf 17985404941) (lf 8191237151226128269324) (lf 17985404941) (lf 17985404941)) (lf 8523341855) (lf 1859763) (lf 9298275991627431346204)) (node (node (lf 103914386186389) (lf 130852890460196) (lf 103914386186389) (lf 103914386186389)) (lf 14832738501) (lf 70926889394241) (lf 9371954890327439704108)) (node (lf 499757) (lf 1117015867253227672) (lf 3408201) (lf 806222408020246540)) (node (lf 1564851) (lf 827429) (lf 1134999474738790440) (lf 84671522357256))) (node (node (node (lf 9731956877) (lf 90169483231246) (lf 9731956877) (lf 9731956877)) (lf 1153027620231151792) (lf 2089207) (lf 8412499016312405999656)) (node (node (lf 122606218076303) (lf 122058944790596) (lf 122606218076303) (lf 122606218076303)) (lf 14966972559) (lf 3178765) (lf 8412580087702768582708)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3195245) (lf 1071955127135223822)) (node (lf 16711622837) (lf 6913040457) (lf 900825488254632000) (lf 7305703361494888349704))) (node (node (node (lf 954862087519273109) (lf 7305793436785970806798) (lf 954862087519273109) (lf 954862087519273109)) (lf 98531217821735768159698950) (lf 2072701) (lf 9298167911833444024360)) (node (node (lf 15369314469) (lf 8117459195324550135844) (lf 15369314469) (lf 15369314469)) (lf 14832804051) (lf 3440927) (lf 9298276011418640646208)) (node (lf 26941189365801) (lf 69825498701855) (lf 3187075) (lf 891811143516471332)) (node (lf 35738222026797) (lf 24428445740) (lf 1035953268285292644) (lf 6051225687487578062860)))) (node (node (node (node (lf 882795696851353736) (lf 8191093036038052151308) (lf 882795696851353736) (lf 882795696851353736)) (lf 103915996946589) (lf 2023669) (lf 7084324429206577840156)) (node (node (lf 119857371906203) (lf 90170288537626) (lf 119857371906203) (lf 119857371906203)) (lf 745539) (lf 9445881521099734106302) (lf 9150449846254446313516)) (node (node (lf 828759099802157192) (lf 9445804930211334963268) (lf 828759099802157192) (lf 828759099802157192)) (lf 16711868617) (lf 3440961) (lf 9372081032898448162936)) (node (lf 103915996881045) (lf 17248821471) (lf 1008892088102420508) (lf 7231754255613330292744))) (node (node (node (lf 11611119757) (lf 8191246158425383026700) (lf 11611119757) (lf 11611119757)) (lf 12819325103) (lf 7852433461) (lf 7895981169550786134046)) (node (node (lf 121508719730843) (lf 108863462883376) (lf 121508719730843) (lf 121508719730843)) (lf 5302181903) (lf 17249067261) (lf 9371972904725949218860)) (node (lf 4094042157) (lf 1794139) (lf 3260747) (lf 9396215820)) (node (lf 1564823) (lf 134155788370084) (lf 1008900884195442732) (lf 107761266884616))) (node (node (node (lf 9731940489) (lf 108861181181966) (lf 9731940489) (lf 9731940489)) (lf 581699) (lf 16712114361) (lf 9150422822457658785832)) (node (node (lf 999886538786652302) (lf 122059079008326) (lf 999886538786652302) (lf 999886538786652302)) (lf 1679505) (lf 3293453) (lf 8265006138411358617658)) (node (lf 61026184060943) (lf 12839492374438441861204) (lf 3342701) (lf 12013928496)) (node (lf 12416524441) (lf 6912811049) (lf 1135012668878323776) (lf 8117450172732132589576))) (node (node (node (lf 14429659287) (lf 84672327663636) (lf 14429659287) (lf 14429659287)) (lf 126457663258823) (lf 8389566557) (lf 9298185926231953539112)) (node (node (lf 11745435815) (lf 9445804912619148918820) (lf 11745435815) (lf 11745435815)) (lf 14832803989) (lf 3326245) (lf 8486529204579442917448)) (node (lf 11879702697) (lf 105785658228184424664121374) (lf 3383707) (lf 891811144321777712)) (node (lf 68723570860077) (lf 1957999) (lf 1135043455203901560) (lf 8781343810401557757964))))))
set_option maxRecDepth 524288 in
private def p16504 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24ea016c021005928061da8a01006d281e1ca835e940b25a44df4a038586033c0244271857a0f241384a0192d209aa4fbc15513ee115a4e3c0e5138d27fe0958979007127f61f0861a93f327e42b749e1857a27824fac2c313e9259615f83c902c209d44b2845693ef27dc27249fb86a610ea4fcc4d113ef13644cd496b81620bd44b549f5819e01124a7c4df09ae1424271894e93e7039401e8935926a24e24f8c2f504d127be26b803c93db055c4be43a987520f3a4cac2c5132926ee15e89ba93d724d409049c9858a27224dac10f051600bc4da826893d30d142a184f50129279e270803693c30ee414289e093cb14b429049e387720a2c13549e184d60f24290852d04e9277e1dd80e507f6263c09049dd80ce02a404a49db88f60ff24ecc0e50241275e29083430a7124f616a893c93a704b44e949d5861a09ea4e9c15513a2139402349d18a06055429d80090241273e29c85548a17142c09049cd87ee14944df49cb8a7215544a6450b8a16150a4e4c0211281271e0b08120938b0f2420249c38682150a4e0c0b1007926fe17a826c8ae3110c2b849bd8a9e10124ddc3c904e926e620289b78a9e14ca4b6c34512d9267e01080449337050401c49958042058402349878042011a4c2c2d300a925860af845692bb033c4ba80010089256e0af84068097000c025495985a6013a4a7c047000604822bdc155008d15e616b89948aa709742a94577851626122b8c3a9077d01fe22d807e8ac309744cd451b8516256a24cc2d7133d1246053849088bb0b3c4ae426984ba09a2136c25d04d9099e12e826684d70974135444f889e1172228c4510931125e228849684ef097c13b427184be09c213ac25f04e909ce12f827288d70654235450b8a36142a27fc51b09fd13d628d84f489db146c276453b8af214ea20ec57b083914c62b885308a7315dc29c454b8aee158229fc5770a950a8629f82a08a7b14f4150453b8a760a822a0c541054114e629c82a092670974145896e88af0afc499417188ae05c22b3c45912c1159622c89588a9b0a2c4a7449d88ae12720f8c19503e107be0ca81ee893f115c24f44a388ae128a0d2c19303490f4622c83d0879f11641e743d388b20f4a188c45b062105a616c8168885b10b44c341ab898606aa1bfc40706fe15942b3854c92db029c033896d007926d629184d086970b44157434986960d224d5c25d1355147e167851e93670ed44d8456982c6071a2a7c54f0ad126c609c855c935f125420349ad84be0a1c4d5c139133526a609c8038934f14941fb44d58a3613520b4c16900a10bae1758356934b034c0e34349869210ea484c35101ae027a26cc57909b1151e483847b1211149e2a385670a4d268e23784a0934312041fc4953821e00e44a9817a932f1a1433b84ad0d0d14064cb8500933f015c06b804e933b17842ec84ad0bb9144e28d85128adf043c49d441d8ade10724cdc3b5099125be4a683b512dd266618a838889df13bc4cbc5770a41265618a838a83db06540f6499387de0fb421d4937825a0fe22abc9370aad11ae23581ec93230e541b0498f92a21552270c51b09c1263628085770a19262e224848a85470a94151898988b6115c1c44987837210dc1e74985877204342a9c55304d513c62b384f092ff25fc01c49838902051c05a8981806e25fe49583f892fb043c4ab45118a9e14422aec03d12560fda1c8c54f0ab90e361c882a9071925ee15582ad07151046208840b055d064622b82430321128622b84a092f3138428d85438a860a82269c57109a525de272857f8af2155a2bec57f0af925d61a280cf012925ce4b480388a4715e429149718a5a15524b7c52504d525b604a892f09ad25ae01b826912d3138428d852a92cf097c15f802504ea01144b2c5310ae2139a4afc931008915d642e80cf114515ce22a895e8a3f0c341c544f785ee10ea230c447091106ae22a81e112bd047e22a846081a303440d5811f09ed06fe23284888353147c2ba857281c7064c0d440df81be06fc071496381521fd22b6c447077a14562178488899b0e841b441c988aa11140eb8460833313342b6841c832311c425041078392064408681070a2a066228bc4cd0a2e06aa4b0c103081e0f4a4afc44108c1205621981c6892302b444541a38326068a0d3c193034d06f609c881482e3119424f416f82de06f40b8448f869a027a0d0c19303410f162488421091d0f0621783be84b70f0421183c484af096c0d782568cc7199c33084ad0cc52576186827c92b7253c1da85538a520fac265c4cb0aa514962ac85198ae2149208fc5750a31046608c81b1023d256608183a9079d04ee09d8957807225560bc895389b215e4287493b851224ea1c0c38101c125462bb8500929f09741da826a899300e426d84c90a4a09aa4a6c3b507ed252e1b0894989ba251e2b38546928b09741dd826a8a13132c284494384ba09ac076852909fb153c27e45038af2140a4a0c15f008d24fe023892d925a140a49ec351055d24a649480389277008c017493982ae0482296c5770a5913e627c89378af2134228ac1ab0a2a15fc28b49358a0215dc26b4933804a011a498c4d709c715dc271492f8aee13ba496c57909c924ae2ae854f09bd24a607584db09f715c427d4927859a0142080c4590202071a492c2d900a901fe188807f0679) (q (ReplayFast.packedGroup 6 0x9aa57ec47706d52bee15e853895f30af429d49cb84ba272a57bc2ff033d2bd6290854c95e70abc23981ee89a3134429189e295e30f1c13f49bd857a26f2280c50115cd26f61e483b504d6269c2a9852902ee26f2577c3fb0a5125464a8812095db0eec09e89a695d70ed41fe4ae987622b72573c13313b12b961da812d134d1a562a788a6833f067c34a4ae385a613ba570c39115b9268609f89a095bf035c0514add825a0fda56dc39114712b660a9866e880f055c2034ad595aa0ff256bc16b01b62492504c25d14112b460968ad087f70e441fd4ad582f62b4e2bf850e95a327644c78a1894bb256452e866e914f055c202448790fe0da4243834890ff0db41b582fd06911246248887f0162229a43fc49110fd25264a4803c92d3059402944ef88b2116c14040af815e02d40588884815f2334057888a822b00f44b48268806300c4019410193e213bc4ee403180b219bc0b2895905a6294408a803104fe09f4216808102012b3e1a28538959b03ec0c58acb82fe01424fdc113159506560ca80a086ab0d544fd4acb833603ea564c45b0102071a563c227012e08ba4d7c2c1135d28ee1618a3a93bf04cc4ef49d1825a274237fc1450dfd27ce09589f284e70afc1394ac5825a24ca4b5c25d12d5296615c8a5894970ad452549a7934e09aa0eac05b124d01ce0ea8072958718042f084b50c052b0614289ba83a3074412c4abf940a2952247c0b9091d2af61598abb8742296a50cc13d1431023e1a3808e95070acc5414ab9858e09f255bc2cf055d141627d8504947f03941dc8a3e8ac30a2c0a08560941f04e45078038956b0a2c0878a370a992ace05e834d056a0b3450945e9879217a2558c2890a792abe1d8826e948b0ae45224273850e09ca556c28314e52aae1618044946f28dc2954a178682285a554c2891375294602c8a50954f009c08d4463848e128a228c46308a12a4611f81f092bf257c01b412392a2048a21ec2c5152106a621e81a88897091c23240f583a6112c07a81a6954b124c18383888433086412b4aa3890e10ea54fc34705922a7a550c1eb02d92a7e1cd838e8a1b27240af850c933f0b0c4cf4a9d82aa2a6e2bd850d8a1a05e24eac2cf13a92a46548804694f30c3453c4a99804a26ea54bc1670cdd2a5604580329527049c0c74a5182ce2942498c93100712a46275854f080d09d615e827493730af44dc8274951f0b1c14a827e95030b1c5404a8d860e100c1e3827a9447138c4ca493b80460a24511893a92ab255401d4a8b8a1204921bfc04f00a203340a9837e95130b5c02743cb85b20f2c13f4a85857e2a12539c39d14e52a1e1588a74950b14b4271802504e601141838a5e95070b1c1d08a8185260b9a13ac02304e929fe0aa897c8a4f0e6c173435f84d2149c1af4a7d8a520e441fa49e788460c122a4c36113ce152253dc29108b9068e03b844503ae068a522c0bd148929e61a382cf071101fe03f833294ef0b4c13e425583b6095253ac29104dd29ce16482e694e30c1c15f827294df057c0bc499f819e267a34bc2b704dd1a5606180768d1f0924251457d8afa1a8434981f50d2d15f62be869503fa1a422bec1f9040a1a3a039c0730af929b6207827e94d71d3c010872a94d312141b5495d925e138c161895c94cf008401287a08aef09742bb457d889a069a2a8c57d0aa12996010802e899309742644a63876a0edc3ba4279862209e419e495f8042257a530c14107f1297e066838a812b02b41a1809486df0c5c13e436b86d60a941b74a5d848a05b252dc2cd05cd2966062814b008109ce012827293bb0d0c4ee4a578a4e0d8a52ac0b1006d294e12e80b112f325e401b4a5185b20142527c40f149b040c1e7446988ce11a4157470582ae048a380c2b7055d1bfe1db8a3c8cdf0b4c028466d88f62352118c231049d113e208849e839b0734337866d07aa19aa0e6c1cd07c60f7437f41cd8e0a0f6438041a9896a073422781a9049d119623284a09497018402049918682264251dc0cf068a28ec0224a49828a00e2494c3b7125114f612f853c87d70fac2658532948f0da41b7833f08ee25ee29c855507f10aae155897b0712092424f4a45869a0da2521c34d014129064a3835e926324c44ca44ff89fe157a29ec53d137528fe0868131125128f61fb892b925600e24f4c06713d11436271850c8a0314044a2496f84ba25ba51dc4ed0a8503ae07280ea89f3043427c4541937a1502508c1531421282609e8a3a89f30edc50484f901d528ee4e78a18947304b44a64a3789aa00ba4e5c12d1395036606c804e8b030eec13644978b02125a51ac025057e011229ec5310a7928ce2728a318a461532517c30f04f928b60af8048824304b4090446b82aa048204fc0a108d6027a14bc29708b925061628940945727c429084e31453058422b4a27875a0a02509ca13091d28961b683690892119c21d424388e2090c24f4a23899e14b44dd4a218afe0fda496c9c7125a115a50fc049143b101450dc54f09d528661dd83f6811f0e641b34089811e02240e34a17858214e22b4c04f0ad2014250ac34707320da22b4c2450ad1284e06a82af014211cc0f64a11819a0152507c4db0a3215320d7c1af01c128361a28094934b03544d2493d932624f2043c08d010e071a0d1c0190345282e1428a0088d709042354a09821a) (ReplayFast.packedGroup 6 0x2bf41fe4079846a01e428b465f8dda12d438543838706268a32ec12d0272208232dc97304d918ee25385b88c6b18c44044491892218d440646398c660eec459463592c61fba0dec12d037918ce1db88f28c63235405888868ad312cc25486c688a304cc40141c3838615a21f3c4b30b4508de1bb823708a10f8e09688ba83ff0f9c31883e107c619c432d81ff0c9118c631883e50dca1c240ff86a88c63193c32f81ff0d090f9e318863307ce1aec38c81ff0dd118ce38186e303fe1a9a318c67f0cba07fc326462f8ca60f8c35f461b896612a431c43db87b6186a30bc61707ca27f230bc63307ce185a2f5c5fb0bfe0f842f5462d87a20732091c1350245189e11d80e08c3312b431d46158c5a18bc253863089ef0b1427b454788fa151a1edc61507b60f9c30c46158c2a0f743134629895a12cc38e461b8c52186c1ef86348cf704dc41541cd839a0f5e33d83d707ca0f84341467b8cf60f6c1ef867c8cf719ec1f387168d67192c1f186b28e371c6c38c84a90e15297e164838894a70fbc157499188f626424b2c28716311bc61638a6d0cdd01162718539008a0cfc52f46db804a0a144b24643869a190a090c5030a76055c00481208da711b424e420d87760832367c3a715011ac60b089b6878310841e046af8db607d43784693886a10bc1ab469184ca1902321c2c7055d19061da83b7115d18fe1a082c30042274a268c02115690dee3f984ff15b90dd615a805f16550dce158829914e5084e09989c684230d041618a52841b0514558420b82d62492103c4d114c9080e10182070426083436c420784061a8410886908407081c10582030d25083e10781ff0d9d06f609981bc84030804357864106f61ada100c2010c7e0dcc321420186ea0ddc35841f783ee082410086d2902f04e40998816969306c40e0801b01212d1e087810b0f991b7625786dc8463072c1184acf850a25ba046c45f0119256e12f8ace8a4f0b144ad43538566149a176c35305d90dfe160837e8a7b0af429e4a25855a28925a2c46d055d2bee16088a6936b10341c441cf804226d207ec2c10809034612f8afa805f04240174083846a073c07e808301a12d0e21a83be96830c4c53b4a2d858a28b259fc40f0ac92a6602e892689ef04e427b470185660e841a682fb06ce0a641378447003a0eac380494b8162252c4e049b7953226dc59ec3c9057a101237ac247093d1b7625384ad0de11b5e36b86f504021b7236bc209041e1b5a558cab1007923b60a2814111d920661da83b710312cee35c86a707b61aea579c0bd069a0e8417682af144a0eb413f498f80b6263a1d5c3ab077d0c0e0a0815506052ade1a88ab68a4f0b24293438f81ae0e3a0f7c1ef08ea2bca03ec07d009d2ce625385de966f17c42fa436f86520dba122c051048a013a555c02115552cd6169827e931b04344c64b2d82161caa4c6c10b0e5924e649c8157131a05e2568c15702aa1d5a2e9c15515a1172e2e585d303fa177a076c0e501d9065605e819495bf0d4456f4195869a0652560c4df072225320c1c9590306261244ac3ad079d0bb618582ec903b050c240881c8a6722542994ab1966e136a554c0231551294609781e914a1292e1a18a1380460af455849e580462b044f2854c92e311ec1fa4769850a26aa1f5c2b9069a02f4509427587d609d205dc14b0176292a3b2c13300460a241db89bb12e20fda02cc3ab07e100c6008805900621da202cc059002200c43b24163826604e440c405980b205fc0ea405980b207540b1816505362cb2591c3b715452946072812481db065c07649cd8a5213f43f9c13301d500c6006800b001e00c2280c5630a4609aa018cb35001600c206cc2d701b10226099896e806307540a9850100620a0c02c8033020a04cc591403183aa05940b18a51006202245474031877600c402c898f050a04cc3f989cd107914060ea81530a012cde28c826c966b00c44014aa38d7219341ee86ba806300c44d5498f85362af244ac54f0805205603e80e0811311640444031850607540b2816302a601640078a51157a003440a8ae3006202245474815850a04e440a898f1129205609c88dd076a2732044c42d011112162428b168907120c551442988522052599c48b1663108c1f84b2f840a18924f0c29308b9147e01289e085db0bdc1764113868e147a088c1130222071a534c2ff14d11336159834d05fe133255cc29515712cb6044803296330b241cd8b18952b0a6c54a4b2b853629ca594c2ef16292c9e1d682ae800f07a4092800701252c9603e80908be3124c4ce84af096217c24c7cae7131e2532591c3bb16432b9c28280ea963f0a4c13f49fb829227ea502ca0513811c36386871909721bd258ec2c30a710fee1fd84de86c70a844a38362963710c424449d793ae27c258cc347150927be1dd8aef1289253e23b898089ef0584181c94f0071048e0f480ab024627ba046c08d06060cf217ec2fd09ed04561b3836d05de029408a4b17869a02fc1b64b158566023a1b5c0c306d529a60618a68962702c423d8980959f0aec56746958d2a137a588c141076a0a142644adb93362b6c26f408b81160bfc19e4a5d85a609fc337810314b92c3e23b8936961b0b045674b0b959e1482584c13f09020ff2583c47705de0daa582c14d045d2c0e22a833a960304340754aff95de))) (q (q (ReplayFast.packedGroup 6 0x5c4514427858e2bc42bb440183761bfc44f43d7877604344e689e28787105c45441bb802a1fd400787b7141e06ea1dfc0110f6d06ee00e88a2836f077408f41ad888a075c0d341938682284a0b9c2bd0a85055e162854281f704dc07283bb128a27bc4a1852903fa2a2a07bc0fb027203da07dc15702e603dc09381b9035a04b43a1877301f6002c08e417382e603dc09c873c81f710dc2138193036e03ea0b9c1ad084e106408f8417085a10dc0dc800b002a046c00b83bf02ae1de43958775039a2794149877682af04cc07b41058516265427284e70a46134c0b9826a81ef03dc0ab817d153204120abc437084e055c1df81b7803a0ef20abc1ad084e03dc20c811f020a0b340dd842d006206e40c98acd023606dc0ab8b230ef506de35d864f07b21b020abc0f7020a00c40dc81ad059a064c566811b036e10cc0dd8419093e18bc07b8105006206e40d682cd03262b3408d84270832047c0dd842d095a055c0e682e10d65055e0d68427023e2a8a082c15701ee06ec21b8433084e06dc0d68105083210b424f811f151e0f0c00783bf00220f5c53186b90d7e1aec20084af0d16060434e43c3820a06ec2168a8f02ae0f0c00881610ce910e638682750cbd0f5e3c98acf0f1d0f0e07b818502fa04140dd842d0832003c21b8427077e004453181ad084e047c32b86cd07ba1b2a082c3c3003a04140ab83d712661d14498875287af109c07b8437077a06b420c811f037610b4082872f0e420ed44d5828307ae061459d43c3837203dc0d6811b037610b42138419023e10dc1df83c3039a0b8c2e043c3837203dc0d6811b084e10dc1df8419023e06ec21682990399041600b80f7037610dc2198427037206dc0d6842d07861cbc20c8015077a127c08f878f02361dd459181cd021a061c0a582e1091604121e1c437084e132407483c3037206b426480e90236109c21c811f037610b41eb896e899324cc00a872a8873106407b415783761daa082c663132e12ac25a84b70e2503de264810501ee06ec0dc81b702da075421c82e309b21d2c0ab8721037206b4216811d166a043c3a382890ca9136607b843905c606dc0dd81b902da075408284d90e66055c2168683166a0fdc39885550a962cf226cc0f708720b8c0dd8105085a2cd44f684d8887310e407b44d993f21e42264c0f700ae10e60db81bb037205b449342758c521c6a082c0f7037606e40db810502da0752082c72d020a06ec07b842d08721dcc4c6827507cb0a4c59a42758f021dfc264828904e90e161478b34820b0edc1da83850ee503de0dd84d90f021d4407b872d020a24c43a1417387b22992082c72d1266005c3be40f7837604140dd84d90ea203dc0dc81b702e61e042168a8f0efe13244db8b3d0cb20f942e744d9837615ec2d98a8f0bce2b443b5800b0c5a25340088785001e0f2426c462d8aaa157c2a584e1167a00e43a345e78af616cc54780f7037206dc0dd81730eaa2b440dd875707921964085800f0e9d173e51085628b6706ec2e785e70b661a0c51e87208b67043c01085b30e962b444be45e78c5a28f439b45cf837603dc0dc81b702e600540dd85cf0bce19f41db877914d616ca33ec1bb084e10dc1df85cf15a2195a2f3c7231266005c3a9457b837610b226cc1bb09b21d2c3bc878b07761b8a26cc15f058a10142b184d90afe266c3a08a190e8913263c083c90efd0416568878102c21d4207bc1ad0372047414d81ad0372045c07b81bb020a06b40dc811d085a2a3c00884c90efa2b3c3bf44c9802213242bd894d159e157c3aa851314dd1326008878b0f220ed414285e70992017c3a546758ea62b3c3aa45b382be0b1454d457b8ea61e1401282bf02be2a6a0ddc4170375145e56e89770af506ee0d681b90a2e04740dd8437084e105408f85b305ca0b8c3af80150b9e0efc0e68017081a298c34086750cfa12b439a8ac50f1d16ce0d681b9023a10dc21385b3002a0efc3b9898d076e16c22d9c1ad084e047c0dc811d002a10dc21381b90b9e0efc2da85b10b660f8453183d1051e16ba2e0ca630bee17042fc818507ba16ca28bc00b0377105c3af81bb0a2e041439e874d02aa255a28bc517001e145c008867f0e82298c371467f8a2e109c21b83bf0022105c08586848bab0acc33f45178376145c2ea86a70dc61c82372c4e113351a9e35387370dc7266c57084de8d4f043c0aa8add15a605e22eac62d0baa1a0e1db83b50e560074397462d876e0ed43a7801d0ea517561db83b50baa007453f87448bab29fc3a04517882e1d0c28b803909b614642a6877d0dfe00743b941bb8376105c3a186ff0ee6003c28b843992660e1600e877c8377109c21b8683077a05d40dd805b001e053453185c08377109c21b8683077a06b420a811f02ea0b640dc81b7037604742ea82e505be0b8c31681cd14ee102420782af124a0e14070834d087200642e7868594c605343264439884e06b421c81bb01220c1413c45d5835a06e40ba811d084e10dc34183bd082a047c16c8051081e16cc08785d48b6716d42d983d50b611a0e0d68427082a047c0ba84370372004408e801d077e173c0a685ab0c9a193c17183e10c9119fe14d83a105cd17560dc8437084e1cbc1de83b5134e0a0c1eb862d081e19ba2e7c10f1659145e20b872c83eb173c0fa85d4846b137c32d839105de) (ReplayFast.packedGroup 6 0x99e1338477165118be1cd862e8dc31efc1df88ae87171ee434287ba82e305c41c546df82be00944b0843d09ce124c2988a7107111b7600a87b881db221c42e88af01da23220b8c171071114061da85008db31d9447946d58eca22ba33dcae30e9102f615c834d017919de0a182f50da917064c888d08b170eec35a40bd817a0db22a9c3f5160e09b227fc303118104be27f85c081db03b40974129825223da076c50501d914f64368129821604a21bcc4e306f109e62b882788a2b00a42c5412981ca04a449c448782ea06f40a6810f0ced11d61da810f15e2154a176c16114050b3e29089be85430334506409f85720d3405e809f06d904c61868044822704c407289eb0071037608980dc838304cc09b88ac822702f41a682ed05720b3c1868399156e262451382a681bb0ae4167830d068e044c15082af04920a0406e81c111290a861cc8a7884e3062425a409588461452000c25f06860a84278867b0ac614bc1e4853d04e2100c000830709260252239c47308e907b60f68473090d1b1605780cb0b490b4e23d86c481c30b4c187830d01c111d623a82ae8dab12041dd8aef0b011b4e52b85808da3042c1db8ad48d67042c1db8b208cb7051435941978282196a077c13f032e042c1db80ee8d6f0edc4ed46b594fa26fa359c3bb04690fee1da83fa8d5f0a1451546a792ba06ea351c5390a4108d611a80388d3f2b8c3c34619868a033c30c45178586000e1da8a3902aa145c2aa800312a1185612e8615139119fe1618341139518b630a896086f30de43164679876a16c2293c13f0d4d0de62938379145919de08c85aa82430b0409086b28c7710945a1463785860c0a30dc141021624a2077cb0909fe03ba1d1c3a314d11866516861589da055a1fdc14107f6266a1bdc3b704df042c1bd4135864a0cb41374007826a001a24ec6d3093a11bc15744878cee0aba0e1c2bd090d06e60dc81c286330b4c18c436b85fe0daa300c2c70cfd17fe12e89d684eb0e4c13a41c38382070a126c24d0d3e12b435145fd8d6e1a6c25586b48bf3159c0e645f1839206dc0fb45758aea235a2e4c27b0b91176e2ed85f9095e17f22eec99d0be22cdc25c86008b9716942cf84b70b350f9e1f385a48b9328bc0e3457d8b36168c25785a6896b2b0c2ff8b390bb9082e2db863b0b6908261248694840b185430d86190c6d07f606a820a83f712d436e871109561bba0fcc1f90d5e1b9a0fcc1f9040a07f436f41f98da207e436a41f58b9607d40fc82050b9107de0fb857d04121b640fd86e083ef092c0fb857c8cef11d40f64319966a0c6414046618cee1982148c29114ed119612484648cef19dc255867881c30384027430588621084182456f968e22ea246c44908d21232135ca3704d50ece23f83b307e9133e54284cf0add1ba63748838871b09241054095812a03341c646e980221e9a21bc437027e1f32366c3ed05f91b2e1f682f6841f083c3d646c7876e1f3a30ec2d50c391b1624088d08a8f151c48d427784ee2a9420146c18ff2123c3f846bf868e0b5c15740a383ce028c0dd40ad815a06ea35dc9f5037504be09789c68d732c3c1b646a7876e042c35346b38ac6229a076c12f01d902d605a88c88d4f0ff4077820502f517fe25584af0bfd1a7610d814e8d2b268c5a284a084fb0b1c147827c8d170a4c53b4437828610da342c5810a4a2862341c3bb11550ab6095813f100d0aae15682aa82e7097c0b9420f80621ef2104c209041d08de25482368d030b1c58f41138732044a262c2b314290f3622084c485a30b441e6467f85262bca153c2a7144919f60a3881c8cf7097c57c467581421242335c0cf0375198e4e78936837f11040df465f827219ea0b8c24902e11966464824d1179195e1e4883886c325241b0461f889a038a30ec34f14a5081e086828b040d0e3e30e8b2f0c3d0ade15b82fb14e90d7e1a0839506bd02ce161834113a502be057838f0fde02cc4064655825a201225fc4bf02e10e3e057880684770d4416b838e847308ec11c8052898b13140db462f868e0db2227cb45089d185e44380a71011133614c82b114b502e605c84cc87c704dc1f145e78c2e179a22dc45b16050aa615482a505cd18b62718539000a2502314c567124d14ce24a82c1090f0f242998aa885ef21fc24382f7090509ee22d845904f5029e05381ba896b1c4c38a84b50de5185e30b86a1094e1a7a30bc4af09561b122f3c6c90d4612d436345cf8722170609983f68b670a14572457b868211ec503457788d2262a2a1c2b104dd14361a08b1c89b305f402844c982c204cc496445185de2aba082c99509d6153c0b082c5020a101221bc13d11750efe09e81090a190b7e16482df055d0dbe09c8450837706ec450812d037622841b788a3077e0a2c3db800b0fea24ac51c4433821e1432070c24501c10efe1b788a303762b94450436f80220efc163828f002e06ec45087b7021e10cc00e889f02320edc1b7866a8867005c3fa81bb086622821dfc0170fea06ec45088a513f20efa219c3b10dc50dbe00d8a8705f60dbc24880c70c2d10b615f8a9c879b0f3413f44018d2a266a1e1c34113b611ec1ca8a410ab506ee0dd87b70786004445143c387861fd4200876911490f0e0dd800b0f6d06ee20088a50376227c3b283c2880306ec44f84010fea002c3db8293084e)) (q (ReplayFast.packedGroup 6 0x262449e4047808a006c0418047082e01e4058888d1106004431f87b280f3010c02282cb010600d420b80e711c60b0c27f4047810600d4022841505320b2c021841701ce011c47488e3002200dc26f850909ae00d402282b10596010c03287c505ce0e4c051404782aa0d0404182c3008601141658035082e105400d829905620a7403282e7072602cc4c1802112be00dc2a484df09ae136c23d851109c6134c44888c70eda1dbc0878047025600ac0bd8159010a08c403c851c853b004402241558586105c0418043008a0b2c01a84ff01cf0a6415880e68147011423d8549053a0a7c19f895f019a007409c80a3116902ce38387c88107011400b841701660114165804301060552059c045002e011400d880f0fde02cc0dd806712ea13c4274899f00221e62059c045082e020e041880d00221e6401080b282ab006c14c82b10922039e00883a100ca0b9a041c2cb0e01011602280e7006a010c0aa8303082e0194041430386b6235c073835b082e0b0c18188bc86b701144f080e7141e055407384170e5501160738045082e1c72022c41707d2039c022800d06b60f0a1f4c76901cd0f0e50787d686b713443e0430785121efa179c28910650bc61da85fa81cf039c02280131011020e1ce82d501050afe1da871881cf011400980e709a2105c402427384ba270a137c4d110450556006804480970d14096815513a2142c272804a835314340d440e7808a004c022800d0f31017e14484ce808b105c02f80e7008a00844f088bd085a234a073c04511ae105c02f8045058600842ab88bc808b011402f841704d1020e149830d0e110116073839d00be020c4f082d509a2105c02288be8107278414584d10a9a148420b88c1163222fa016c4d50059011614389f10a4214b41398307057e008412e8044805b28d422b802d01062992134c4d11105039e073805f082e084626888c281cf039c02f8211082e1344460421186820b0c12e86a30a99039e0738a0f00bd039e02f84d101cd05de14382bf0042291405e82ef08ee09a429485210a560e4427184d5008e29940bb8aea81cf017c0738417118608441658021117e0a4c13d819514661aea108c0270086208c085c0651505039e02f84171186201415982cb057e03dc12e87610742042c2a68b0b0375017e02f80e70f7d06a62aa897082171c8452283ef0d99039e02f80e70f82105c02f85b30f75017e20b80e702161c74073810b082e0b2c02f88d3117a2354404825f057e0dd420a88d711b60d04336866280bf175402f8808832f04e4589410b8216039c20b819715b622fa0cbc41716220a1438d410b81ce002c20b810a82b70ed429c855507e9042e40285b3101503be39080bf0d950226142808881cf039c3df83c301de039c28b8417076a042c37187b482170ed40858145140a09bc3ec410b8f9610343e840ef81ce0f0c01a80430e462a0a073c3c30a2e039c54783c702b6105c4768631117a00f426f83910a22132c44388d50c8222bc077810b12aa05ec1f481a907f9056e54780430566105c47682970812190c2ba413b8d222812073c5170786105c55c8307151e0ffc1da8297042213f444188810eb21d6c446888b1336065c1fd810b0c360b0c1a082f105e6135c23d847906b604ec073853f083a0df40ad849689fb0acc1d084090c86220432d8a49014a135c353888c84230a5c1da8a8f078e1cb41088145140a292426f83910a2213f426588c10a4e0fec085813b02f60fa40d4c15b0351084645982111169103617a81968787145c1e1840d0f9e105c35b87d4881b145c1e184170f72174c3dd43dd85ea1a121e1c00b1012002c1e1800b0fdd0f0e12d8417081a0a5c402880f100604f41da880d05ea0f0c1ee440d951e010c1598415052e0e84204840d0c86037c401880f076a19ac3228647100a204c25484b10a01145e20b85170c6e1efc56d87ba8c6f145c20b872f117a0a5c31b472f8a2e105c56d872f0d8e220a397c88311821cb654782b30812190c05389b28e13275415489b48a2f105c3848517002a1e7a28bc4170e120054149879b0a2e11743d247098e12002c4044709852e002c402800b0a2e203a363c3b5157d1ade363810b08d50d7e23d835e8aaf043c3844425884a2c6a017c6b70aae00ba35bc13d0d6d1c260968a9c8e0f11ec2a44671827225fa282c13908f625fa235c13d01ca1fcc282846a87bb105440940b3900a02cc40741258e121c1c1ee86708147039429c81250686028a395c7c505860c0c3dd4723882e0192390c34d055d18de31b88d68aeb06ec44388d70aea25b238ec8bd13ee234a38dc9ab117912161598484855b05d40a782ad0b7510b6087812d08591ace09686b28b53096c2d44719826e11f457f4717876e04cc58047138dda234a388c889110e147c440460d91a622c4444867711950de62a583788b27164c172860c8427084c40f40ed8c8203b2368c13f08651ac61dd858102862bba300c6b112010de616283788a0304f4368438f850a26f2101c203071d001e0558006832b065430041b9850a14020d8c1b10371180615c86008c5b097c316833f0dbd1c2e234848884270b1410946f38f4a1d9441f448f819a123c33546ef80c22962109c161127e084a291c493019a2a7a133c3b50afe148c13383f4890b0e9424246ed82be2584373ca1b1679) (ReplayFast.packedGroup 6 0x22ec13480bd08ee002c1a887ca81d309bc02480cf032a02241d280bd08ee121404f800b01d205540bb8193002a10da0aac26f01120e9402480cf148a0bbc34280bd08ee12140c9813f002a23ba074c26f0092033c0ca804904de02241d280cf148a0bbc00585b3008e073c3f340cf8092002c0dd80e9019e1eec0248345002e0fa414f80cf868a033c024801701d22aac27682cf02aa0f0a167c017008e2314268804481d31064044c26f00920dc402180e904ca022400a8061013e037c33583b50b51027e1d0809e81130224074825d04de0124161837707420c0c167866b037627a458680a50aaa148400a86830aa50b3e1bb830304de03a4132804900160654167430386ee03a4024815f07c612544d783030ac615fc50c800b0db90f8e1bb8049002a002c1fa437781da03a402388c50ba622da076c015009103a60748049002a005c45740e980920ddc024826f008e106c37780e90086005c076409f8dde027a1c4c01711790de60248377802e0112186c3bb04ba291c17783f70a4a1602163c00b0f8509ee016837d0eca2372137c26f0092005401688b306fa00b43b2827b0526109c00b88d484f700b446e426f8092002c1c44269948a02f417784770d61064e1fc83790aa906360af829d061a202a0b7c29d0f4209bc41983bf04d102fe14489b68093011c14e88110092063414e80bf0dda202a05fc29d07dd01260c682fd0586010c5418065151e0f1c0c980490cd6058450f404980860bf4541806515720c2c54783c7058e03dc149827b07420acc16180470c860eb415380bf02c2053c0b783f1080a11b42b583e309da1a24346837700910636016829d031a20321fdc3c90805063620c818c84d3007440d418d808e0a744088269053a1e6413483fb085a0634149843c831b09a41fd842d092a0e841598371008e0a7421e82c715060634404828b06a2127437584b70df910f614e880913ca202a216c3a106e2011c14e801d05f60a642a1808516920ea4299868110150fee14e881284d30a74008880900c62a0c023829d10220b0c14e8269092a202c0dcc3c90372100a134c29d0db6210a044c29d0fde00541348883085a01841fd843d01122a0c28f888887f7005c1fd844284d311440ba801704d2221a228c00b0f6502260308047150602221fdc04707f6226a221c017112510f600a8880885b00b444543fb80c22a0c26488968113022444e4389805a1f0a1bec02d008e23920e2c1c5036a024422d4195832a0d3e16384ee85fb00b414e880c85570bf4118427f956a24720d4c2ab071205661a78b4482630a242f4402d805a005c0d4815906fa09fc09887bb07f627843e243fb805a0d041f4c01507f504c61be815904fe00b409883c3917a0cd600a86e0826300840d482c702b20df4162825d09a20d442a6847b0a42231c50b83a70262230a0d4c33502b20df413f82cf03521f0426888d2859f1eec45e89e5117d06a6376837c82b30df4162827f005a004c00a815905060a641498711081a17fc0dd80bb0d5e18320acc02d002a004c030837d04fe011c15a841914e60fa40ac82c7093a0b3c00b88db0c82096c24a858903510b3e016801500260974132869107850566016801500260fa4216825d04ca056428682cf0e2110b60168015066a10363df86d511a50fee16286e1141218543dc43f5918e22e41df87c8878714342aa852112e20f0a0acc25d077614343dc88b1110214840ac43e9916a23a4446847b0b16005c46b43c391b626fc448437d808e00b41be8015116d0df619a8045008e09fc10387c6866b005c016427f801600b614e802d066a0f0c1be825d076a09fc20c880b10260a5c0d4880e84ff0f0c1be8335005a011c14e827f108220a414b867f109509fe1e1837d04ba0cd4016829b053a0b14402880b02be0b1c14b827f101e0f1c1a08540878700440164335808e0a7419a8810805b0fa429083c30a9a00b21f4c3c31446064a1a8c3510a4a15321adc5390a76160c2b1835a805b00b41bec29d101109de023829d0f4e1e843cd879f058a06e40af89c483270a741f4402d853a011c408801b053a0b140c9837105920e7453d8a6706fa0cfc1a183f50e761cfc3f7880b07aa0a2413b802d0a690fd614e83350f410df614e87991426202a0c9c2c505320ac414e804307ea0d040c982c70106204c24a839507f614fc2a58a8d06f9064e14e83f503261e621fdc5450aaa25c4228857a83270a740c9880a81070ac4367841901050fd614e880e87df0cd441143e9808e20421eac7991552202a1e1c29d0f310eae144896686b7100c1ea84ba86a30ed41fa433582c20c363738a2884ef139c29884eb0a9e0f2413b43038042057c21e42ff85262752154c4691665022e54a829b07420bfc04582a9035608c216fc01b0f7d0b5600d87b2853f011c3e3429d808e0a7213cc30f06160c341d38278853b13dc37f88b7001e1bfc45b801d008a283c3e34045808a2362118c2b306cd023e14c808e842b018c5954159850e27c20aac25d02ad047e2e088ce811f0d1c1598a7305f6007434b808f088e0eac16f40b3828a0edc2ae40a3842a2b7c063400982560b041a089ff1336002449a40858532150c19e83350c76110c08f857103661a04188408380220192017c289005d011e20b8047008a010c1b98011002e019203cc2d506a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a417a86d308f61064091405f8376000c005834300be04a40878a13013e005c085828b0a3617fc1e382c105fe02fa02fc177001604a400d804b958a042a001c0030093005404540038006005c024810b126604f40224049801604a2001c0030dde005c024801500960f5c016400380c2002c02f80df0006050c07e802d15062b3c0af40fd80be000c0a1893301bd000e02f80610016000c0b68a830eca03f202fc017002a0184005815502ae012c54189e500bd037e00b80610016037c0248a830eca02e2109c02304d508462a68a170a4104861a08120841f11243854207888e1c2a0e7c43513cd02de1598369043a08c203bc0b700ed039e20b80e68387033c4c888c6835302fc4c88122832b2aa405c419384ae12340fb40038006083a0c6c0030fd905e6001885482ef000c427416f800621420b6c00310e90586001885282bf000c3d84157800621a20aac0030f5504a600187a88247000c433410b80062172082c00310c903f6001887281f7000c42d40ed800621f2074c00310f5037e00187ae81bb000c43740cf800621c205fc00310c502e60018876813f000c42f408b8006215a02fc00310d5012e001886c8093000c43c400782462844003404789260fea022c00310b100b601688c100061f0c0188860808702bc1ed402d8f8604b400780030a7a05d41ff82cd00b60754122816d02060044547825b02522b3c1e486330bed00960018860804311542ee4003804a010c268802d00060b1c01040438086000c0128049008e00b402287eb0fbe1fa453d86ed0fc90116001837d004a10cc09680248087002c010c2fd00070094023829d0042012c02280030086299c02f8ab50f4d010e0018021004a05d4021810a80bf0094001802102ea05bc0108003004a017c1cc82c9009601140ba862d050e09da001c05f052e012c0228021004a011c14e80030b662102001c04b008a000c012405f8096011401080250092011c14e884b00070b14001404b804200940248047053a0044047884b0f4a00741df881e808b008401281750092011c14e8043107220dc0228065052e1bb44194045804a0a740108049106e0b241a38399008e20e41a98a8305061b7c4194021804a0084022804b002e0dd419a404b804a0114025813f086601140128021008e0dd4021872701ba0e3c3e0404b80420dd40128045058a0e6415c8015009604f41df8aed14320c341418555018a138c22e89610fb9012e010837500961ee2022c021068e0e6401280470086011400b82c906ea1e2c3f180dd00be244a022c02509a20112025c4d100490116010804706ea1f1a010c049008e239c01082b9004a012416280170742011446780c5002a002c3e987e1027a0c32022c0170092235c012813f004a057c162894d0aaa152c202855f0a2625bc1ef8178804300940248045119e1b4401280490042011c00b827e808b00940248047002a011447e8017021224741dd846a808b005406282b9004a01244e483bf09ca15fc00b83a111ea185419f86b8804b011402480250116012c00587da8097011402480250116005c1088902808b022c005808b0096005c0308a83004a011402487c511ae279446f40258096022c15c804707320d1c16482af004a1bbc0308419017e0d4a012c04b01720094022809f0712022a05cc0b900960d1c1cc808b0572011c3778061059210641a982af017f02f418a82a9162902f60d482ae81731d7c045804b008e010c06e88be8117012414e808b104e02e44f0882281730a74045804b0092209c0478821008a009404f408b808a012c024829d011602e441f8a830832018c3d280bd020a20da05ec3a1008e007415b82fb010b02145a483a90d0102e60128049053a022c02280b9106e007410940b98db60112045c04b0566011414e821513c2299c04580b9013f0a1404f40b98116012c0478045008e0a743cf86570386148c1d5409f9376099c297408b853a012c4f0808f008a1e84419828b04ce14bc1ea404580960124023829d008a20a4425808b13c22102045c29d008e0124425808f10720acc10a87a70a9a25942904045808e2314025804500c22a0a022c04b0092011c0228921002e1bbc00a891d119e23f414280fa808b012c00a801700c20d4c14180450dde07044b7404b8092011c016829d009624144238923002a01841ba88fb06e61fac1038918809700b414e804b104a00b414e808b0f46058404f80bf1079027e14e802d02c2022c3d18049108a0b1417f83c7143a261a045c02d053a01244228063052e0dcc41e86db1069022609b8932809700b400588c1056a0124016801500c222cc47187c314e60a4c13d404980920224025829d00362022025c25d0096008451d8089005a0a744068049017206ea025c089009200b414e804b001a1e8a025c04b053a1e6402480b9053a006c0348371008e010c04580df00c61b044108829068a09740ab84ed05d9012e024801b0092011c14e808905fa02e4025879f0f4e1e5c12e86188097012417e80b90586011c14e848f013e1ba43ff825d0095027e17e8049091e057c51684eb0a9e03f41e38a8f0319022600980498092002c04480170f7e012413780bd002e0224067809f01d2065448082890c0103a605e808904de033c02481950e2502f61bc808981da012413780cf01120e9404f848501d2) (ReplayFast.packedGroup 6 0xc40ca4025852a00ea006c00d0075000e0128003003604e4006803b1266042a012c18d0026000e0018025008a0ac4024803701a20e7414c801700c50116024803701a2105c01d804b008900de0bb8011009200dc20c841500ca0dd40c6805f1365019606e80e906ea0a5c0c680b907920af42004037802205dc0418085006e11ec032403780be01244df852b09c20dd401b818c8107042c1da86b480cb0ed4076405f81620192024c0490216022c041805f017e0d0404f8161057610540bc847b04ba056a04fc09f082a0a14082408b81160a4c041805f0596039c0c6800b082a00ec067828b0246041405f4123851611d40b7410585ea0d7c09140e7810601240bb86c70215033e024810a8117105c02f408588f603b202fc05f0107000c012405f817e01240bb810b019e017c032c00b0319017e17a80b1048e0412024c003004a012400880ce80930124008803a809300740248415082e009c01a806502ba06f401e84dd128e070c01a8027090d012600b818c8007000c02f804880c70b2c39182e680bf0b2c00b80e68093000c02f804900220e8400e801705f6020c04282b680c32d241d44049820a000c024803b013e007404540498022000e0248417021601241ac8061031a000c082406180c21da404f406195060184031818d032b283c01d4049821601140ca8049076a0e8411a80a5136106560c6800b158a00ea024c045032a063409e8048832b04ac022405f80be023c085405f80be0acc10a8045052e16cc04f405f80be063401d80d113c2027c4fc84170089017e02f8105082e01140968375126600ea097c3b7025e1c5a0aec0b10351022e3b2808a81a3033c08280d100060632068c0cf004a023c082803b141e26a426b89e10a5a0652067c0cf0076097c0c68a0f0216006c09c817708322c4c09140cf8076097c0c680d104ce283c067824101b900ae0cc851d021e25f44a9802b02ba072c12740d18076041412f818d042203440858a550353006c0bb40d18422042c00d817709ae13744a3834101a206340588371013e020c0d4421184ba0842133c25f031a0414095803b13da063212fc05f02090276550809c848f0d04160825d04e6285c1b184e10a4200f41f9826c84871084598424180ca0dca10ec60b0c0e164c3088257043a129c307423785322af206dc66f056209f414780db070907c623981f083db017454141e9859a0aba0dcc3a1055505ce0f680d5047e014a0b8c3a709990436086810f1155000615e800082670acc164834706520c7c0b88366825312a411b8551072d0456485890d0eca23c207dc4410911036e5408b3f0626150a054c0a9096e12c4343408192b229dc12280810701031656f8243047502b624a82c106b20d041ca847b0b0e1c541ad856d0e1d024e06d8968807703ec3e3809304ce1f1409482cd015a1f0c1a0803b0f320ad40628a5b07260e9c3e4849506fd031617080fb0f8e02b43e1803b0f320ad41338129099a2a043df87c10c520ed41e485f7002a096a056c3a101f61f1c1338129015a10643dd8a83099a1f041c787be815b03ec3e3809304ce04a43e282c10f92125454184cd0f8206e43df40938252024c02e80570f761e6409580ad0f7e03065608038815b03ec3e381290126015c3cc803b0f860acc06080ad0c5d0306094805d0f7603ec3e380570f3202944f98268812703ec3e380930f3200ec3e1835305060acc1cd83470182029406287bf0272253c08a40c581f61f1c049879900761f0c14c8352818303ec3e380930f3200ec3e1835307360d1c09482b3059a1314317857901b612fc4cc409382520b3415a84990376024c0208013002a005c09387b30f721efc0278051019a054c4ec850709e227743e184c502fa0bbc1c54093814a04a424c81bb0482033406287bd03d204cc06087b300ce024c279850914a21b72099c0130191031607d87c70252005400980c50f721ecc3e1813313ba0d0c27984f50a1205cc12f89d8848304a40b6c2cd009d03ee07d84170f7503ee07d837b0f7103ee00a8799027203ec26f8391129a00743df40fb802a26a43cc40ad88ee19c201dc0ad0f8200ec3e489e1048d02b6133812900761f2412380ad14160dcc3df4047893e036c07d403b825200ec3e282670482011c1c987bb02da13343df426784ce1efc09480570f321bfc134c01d0f71099e094805d0f76015c56d879884bf2b643e0416d825609743e282c104820d04139897b09c205b2120c7c5008e1eec16082410f7e1b9413942418f8a090423f8479048e1f2402387bb0256097c50b84d713820b5212fc2650e4a1ca412f826304c21f0420e828f0a6e0a341d385848483011c3dd812b06820b044bd894b0481091e3e280470f7604ac1a082c108f62c4c4bd82418f66097416f4047868204a4166805d08321f2424a839506fd00ee01d84190f7500ee09480ad025600ec26b84df0a9e011c4f087c0808f0e7c09482bd01a20d0c0dd8047047502b60528909015908c61a0825f057625e20b6c35d006d057e2fe86a109621b220abc79d106220b44f2882a82ab091c34a414380ae0dca07eca9103e2090402a40fb848e014a06fc10d11f502a633384a90cc9017e00b805f002605da02fc0490216000c17a805f0d0a19dc02280bb01f5017e00b800300be06ec1a180450216004c00a81770116)) (q (ReplayFast.packedGroup 6 0x30416680cd01ae0f1403d809701ee105c25181b1006200ec31c80bb015a115418d81c9038e1a2c0ee811500a21b5c23e817d0d7902ee00180310076046c0e981e103b205fc0c2866f0bce1b5c08a40ad800601740e680ad0c52060433740ad85ba000c02e82cd039a18a4337817d02e6179c0ff8816812f000c018803b1236283c4244095878a032c05786c50a8e0ed42d0407b8006017455e82cd006200ec266801b082e02bc065807b0a860c9c028817f01a501ee001805d01b618a455e801b019602bc07b8031007601ec36280d3030a062407a809502221e5423e8782812b032c08a867d040501ee00d809103c6077c1ed4071802e000c0388293007a02ec166805d07d6005415a863904b60f140b980c109321a5400980310076105c02082e10086045404c81e90486038c03d80e70dae07e44998275123501ee0db81f480e3000c01e80bb059a01741f58015056a18e412d83c502e6004c0d880310076105c1738041008602640f4889504860c64071811500e207340db86d71266243c36c891880e306140c481f6807b1064001803d059a017405d8359078a0b4c15a8173002a004c06b841700820294021809903d2090c0718071024e061c1fc855b128e07d408f40718006017400a81c10b89010e001805d02d900f600183590832010c1f2805d152e0b340d883cf084610bc244866f0aca0a4c06d803d0d160c6c18e8313019a03dc0608ae3038e01c403b82d30bd501de0ce807680e301c41ac82d30d8901c600182cd00ba03340d880f70182071c01889fb003d010e001803d06b2106406b80c1059a025420b84a300860cb4192832f0636077422f81e103ae025c03b8071014a01ec0018031007603a423d80ad0202037c1188197113101ee158870b00f504060748897032e20ca03dc00300ba0b34027805102fa2b1a038c00300ba0b34018803b01a601c4145863505621c2c26c822e80e3000c018803b0b2217942e685af0bc617b42eb845300f601c421f8233020d034e2ce85150b2d025e00180950086117c01e832f064a0d6420c80d7082e0e4c166805d00620b4c1e286c50036068c00c80a5009e025c0a885f102ae233c40b80d28087000c06e80030202006c01e82e1059a01740d88359082e0f4c04a810b04a2032c021410b80060d6420c82cd00ba06c4060803d01ae105c1e982e1039a040400e83c108c2128c018803b096a23a41a0810b025e284c47f410b825e23e2080c003007a0b84166805d036203041ac841901ae105c1e984a3012a06d407b80cd006200ec074847b020204440e6856d024a0a2c14489131222125430141018006035c20c80c1007a105c07482cd00ba0b8408081b107a6128c12d81cd0312176a05ac0b51065040600182cd00ba06c41e983b1039a03760bf8a98812b000c02e8419059a03340d880f70182071c3b8847b00060b3402e80cd036203dc06081c7007a0b841ac80d7083210a4250841f0912105c04a801b08aa1164018803b01ba062409282890cf6065c3ae40dd80060b3402e80c106b2106406b80cd036210a407b81c7083e122422a84a10969025622a842b083e11641de81cd04e203a201ec00306b2106406b80f7059a017406680c10362133420b84a3007a10a40e3841f08562b8c24483bd01d2039c23d84550e1a07ec1da83950f1100f6001805d06b2106401e80dd07ca19bc04a8a4e81bb000c1ac8419007a0f1402e84cd0ada27ec23b84170062022c056c00300620d4401d403d8006035c20c841700ba1334018803b015a049c0be866f01d211ec06e814907f215642af851909c2153401e80df906620dc05ac533107100f605a803c81bb000c018825b0202022a056c00301ae030420c84170946017426682cd019a06c405683a904b60f94074810501be03740cd8ac7009d037600180310076197c50780dc820b000c073c181153102b600184a300ba133416681b1006200ec0568181031209440ee866f05a60f4c074899701ce1b0c1ec86bc81cf0d4432f40ad800606d4251805d099a03dc056866f031e03a4088836f01bd02b6001805d099a054c05680e901be039c080c47b05e103a60018031007623a41a080e9141e03b642189e5109903a648a8a13123d02b6001805d099a00c401d83e505260f1c0568a0f11b6037c073c65f13f6058a056c0ad11d2213441d8341058209742a040ad88f6039c41b80ad1071039e14583b50e05037e23d815e81bb04dc0ab40d78006017416680d715be0e7411d805308e2059c20c86f4818b000c1ce80c481ab1bcc42540d386820d82068c0af01960812067c9ab11ad033600180d3009d0306001805d059a059406a8052817f088c0f240b9829a06f4309409f8006015c00a809f06e60dd420b803b023202e204fc003017e00c400b8057013e005415a89e114e60a0c54480cd007606ec0458101111222043b2888e817f0dd401d800300ae0054013811906e602e612d8641021a16c204fc9e100060ad402b8aad00060ad402b809f165600ea04fc8dd013e02e400a8417076a279406f82128173008c55a88c0813f23540a180028117103446c404180060ad426c8040800323544698307000102164d588d8810726ac4694065821e2012031c4990005017e09c86548097000c4c7803a809304e40604045804e05d40a6825b0232043c320864c806f) (ReplayFast.packedGroup 6 0x106c03b86130196031c040807b00b90206000803705ca007400881190c96006c04084c7035a13042618ac70ca61944094863c8103000414c801d0022046402e407b898e0c5c0d684c109862b1c1004077803a004401d807580020432038c0710ad21aac014860880e3000435280290439013600088c7021222e2021c6130c4200a4302403d8002004400e81190006000414c854305f6006c1588017015e12440528011006e0b940e282f90602007407b803b059a106c021803d00aa00fc0de814d009a130c086805d8c9e19241f0864c809b08ac1168253034d010e00081cd098e06b42618b048083000411581d1045900fe239809b164e10ea01ec00300020134081809c806f000c00082990a86133401e8325124e007400881190bf100c6000814c80430004402401f8cba0006001803f006a017401b8237003e006c063849100820a6415884170c5205c426682cd006200ec00088e111ca23ac144802108f6081c3154001800600fc00f81bb00ba01040008037046e010c1a2803500361244018803b0166284c00e88b08087000c00f81bb006200ec4718a4b11bd00de0018001003e0174020803f006e2af420b8283010602140678003006200ec00f8077037500de0018001003e01740208417083200fc01a807b0a0a03a2000c00300ba0b3407b803f082e0e741b9800105462624539833f050626ac001803100761e34509869e8003278401b80010ed200fa000c003082e01744f082d7012603640d881c708320e7401f801f006206ec46c808b000201c40214037806e234a038c00305ae062c0498110806f000c01b803e8087010c55e404180060384345403f800600fc018803b0832105c0388087011a01d4020809504ba020457a40418006017411b804080eb000c0468041082e106401f805d006200ec11b8074811b000c0f68040810f000c020805d1506000c01f8071082e212c018803b01aa20fc40f89e5003a20da040c003003e00c401d80810ff614cc3ff408192b62c34420407180060374001805d059a06c404980f701b201041a3839b1312071c20c8353082e010e099800307360acc1668347017a01741a98321062a2c542628097016e02fa020c04113c2000c02e8041082e00fc018803b0086211c41e89e506e620d2021c003007e010c23d82cd00ba010404980d9082e03dc00f8031007601c439c87fb0ffe1d941448aa907921fdc29789b9022215fc0a9810515260fe2038c811068611ec01d8a1306a20dcc41940438006105c20c801f006200ec400884d1092292c42140418006105c20c803f003e00c401d80410086202c0388801109a01de1a28a1280e3000c01f8031007614cc40840438006105c07b805d059a06c400f81830cde091402c8ac914ee0a0416d80768083000c20b841900ba007c018803b0ffa23a44258845068611ec5098351107e036c41b403f8006017416681b1003e00c415a8013002a01c420c80410086021c52d80810c5202b404f80170192096c02c803f0236249c12281cd030207c404640ad8006017415a8aba810f000c00a8043059a017402084170832004c15a801f010e052c0c388ad03de032404b80ad03e9021e00182e100860b3402e8041082e106407b801500260ad400f8927048a06040f88087115a032404b81f7015b068430f8b1500b1025e00182cd08d20d94245824303d1021e00182cd003e0ad402e824503e2005c00a8013036200c4377809f00b22c945648087066e02360d68573044d021e0018305039e0bac1f881e880ef000c52683ad0d2607a2038c003006204bc01d4059836606ba01ec00306462d0200fc4190006017402c8abd007a0b340d880310076105c00f80db07a6239409888dc8043000c09a8acb0399007e001805d00b22af406b841700e200f403d800300e2017402c80c1010e105c01080f7059a06c401883e50d1617241d48313063a27ec03b801e810f000c02e8059157a035c0108071007a03dc06082cd0362133420b8097094601ec1f289590cde17241e783a902fa0604211842f13f6122431c8ac7039210e202cc003007a01c4141829305320304043841700ba031416d802101ee0b3406681b1006200ec03d8721162e119c02c847707e210ac0e389fb011a26ac0b1897e811b025440c8a7d0a9901ee001803100f600ea043c00305320a4c018803b073a0e8420b807b812e0234507884713ca20f2010c02105c2000c01082cd082e0b6c03d83c508d22ccc390407b882e008414c8293050601c416d807b010e000c018803b00e20a4c14c80c5012a0a0c15f8074812b20dc05a883a810f000c20b80c505320a4c1418071007a00c401d89ab010e025c046c90f122e14cc48c4087850626ac0a38299069a0db4052898108fa236a03dc0030062055c4d588c880eb03b441d4021800600f4038805d157a030416680cd01ae0f1403d8095012e02b423e8417094603dc0d8802108b61b140e3808d00ea06dc54c847d02fa04dc0af407580060b3402e80cd036203dc060845b038e035c19d833d05d20c44337818102fe01d40f2402184aa00840e3808703c6034204ac003012a0304166805d019a00f40388abd078a01ec04b825b015a11f400c86c4815b000c018803b120e283c41740958006017406082cd019a00f40388abd078a01ec04a8019000600f4038805d157a))) (q (q (ReplayFast.packedGroup 6 0x19c03582f2812f0b8c008801f00260e84025803101e6015404c845b0156025c1d082b301ee036405c8007017a030c043830f0616189c24180468133004c02a80b907420acc07b804b01320d3c05e80c3061e02dc06c8059004d02e61d082b301ee03041a380c90c3a02e418483ed0906035a04cc011003e012c04bc0c500d7012c01dc0d111a5007e02580e500be0e84003801f05c602ac145803b00aa019c04b806b01e619ca04bc0070742017c02a806701e619a2035c04b0156001c258817b1462143a033c6a500ce1ab202ac2b30102001c252840b01820152033c4ad096212a43548699079a1aaa01dc05f009600c401d8648803f0e8403540138096016c02f8061000e1294038801305c6004400f86990096019c04b80e11055025e00384a500e20e8434d82b3010211f435084690aee122c220824d0666104405f838280cf0a2c025401f800e012c06780ba8027018400384a500e2017c1d082b30102012c03a80a90b7e171c25882ac800f004400380cf0095001e003804b00b6236c2428097018a03444cd88d309be2784340854f082a235c1e38afb11b1001e46d804b00b6007c00983a3003606ec06288c91336137c26b8509125e001a00fc04b00b6002c0dd88870c2e031400f8067015603444cd895511a6135c0a989e1125e026415088d681cb016c02540e38d02102402e40e18282254a06fc00b018903760558596818b0044067880880ab104c104805481871a0404c8087149d01ae067806a81730d1c52f406b856601aa054c03f08160302032c0b900c901de05c8076811f01b40ec81e10bb901b6020804c802b005c2dc84ab095e16dc2da846901f5002e00e8011002a002c01d8075021e096c33c812f115d017e02f801d001604b403a406b81b6023a034c473018900b60e980f1154d00960958069014a02c401280270b8e16e42ca806d00d600a42f785d10bda113419481a5044212d2012c02d1486079c38285030ac6101c4d782bd11be0094054409d819602bc2cc408d813a0232048c0cd010a071a029c021018601e2028c01b009e0142013c0270121013601380528077009c0264033806600ea06dc29b0075002e005803a809f013c01d400f801e00ea015c02b00f5036604080ee81af03dc0dc40a38146032a001c0030939035625e81be81a327e402d40cf958a016a064c2c91311024e02d803b02a6024a055c10f00b5029e11e807783b2019202dc07b051601d400e8021140201d403d801d00420a2c02d807912d601dc00c8a3f0085016e052805b017a0c2c149868100ea0074010834f01ee0acc1d080c90c8606ec05380ab00ee02dc05a40c9875a0a9a059c04301660082061c0b100ed01d602d808d00ea0276207868080eb016c149809c80070564001405b80b601ec03a89ad0041027e3478463007901d600e802700f6099400a8043009a01d41dc825b0b61018e031809e80f7004403d40b781860bdc1d1808700b902a605b809c808f02a43304003808e000a000c0010d39031607e800281831afc0014007800e000a051c0a3000502fe1c68002817b1a2c00140bb8002196202fc00100bd02e611c8002816f1bc400140b5800222ea03ec07d000502b61228002813b000452e8002813726940014099930a000a04bcab30005025655e800281270754001408f94b6000a046c66f0005022e0008218810f0f2c001408582d2000a041c90900050146028800280ab0154001408185b2000a03dc001117901e600088c080ef0004441407382d6000a038c00104ad0196000825880c300040a7405b800222fa02bc001022d014e000811c809f016c001404d80020462021c001115500f60298002805f013c0014023924e000a00ec0570005006e1668002802f163c2eb80290b59004614c801d0002000c00b8057002200ec021804d082a204c4028803003629ec047880b101a008c017401b8002000c008803b0086005c02b8805100604f408c804d082a204c01e801b07620ac4166814d05ca039407586b30c9613e427d8153101615644c28b3507fa08242b88568809b0004001801700ae004401d80431022201400d804d101a007417d88030212017449d880b166a0a44030827880bb000420d404d8002000c008803b0086005c02b8811100a00f449d880b166a27841e38121101d005e00080030086005c00e8927100620140a986b28087000400d83b1003a010c45581450072173c26f4043825600e426f839115d2006a01ec00100c900260008883111a222c004888e806f00f401b824b00e1010600180ff124d00fe001820902aa014a01bc64b0ca212cc327401b8006000400882b1059a03dc14c801b002e00742a1830105f20bec01b84150e1600fc1ce807915ae031c248814d0002046401d81bd03e202e402180410ade01cc0c9403f800600041588299006e00740088119007e04d41728927081e073201fc00100060a6400e8011006e0ac400d80170a860c0417c82fb082a06f40a68119059a1c2c07b803b038a264c0f4803f018e12441ab862300861894309846f065615a4026403f800600044c9811903fa0d541e583af0ace015401f80990082187c05781930ade184a01ec1fb007a12cc25684b90df500f601e84b1096e1c7a01ec6f709521be201bc001007a004414c801b006e0b942a182fb003a005c0de814d0232) (ReplayFast.packedGroup 5 0x115400380130006012c00580f7013e011c0188091018e03e401340238002005422a8007001603dc00d84a50922008c04f80470121008e00d8015094a007c0098037065e0cb4011800f0066010402b40238002006c001804b0016124406680a5002a129400f8455002603dc0118041005a026c0e38229047e00f2011c001094a006c00f80130096002c24880a5002a115400380c5004607241144023800201d400d80cd01ee07ac04880090162008c47188e502a612540124015894a006c00f8013005e00dc19682dd000207840f18033094a006c00f80ab002900be252801b000e027c2098022804f129411481910051007e0ee8064800f000400980030016006c252839d000e020c24880590b3e01940ee83e680270004001804b0016086c1128013073a020c248859b0b3e12c425c85a701aa168a009c04b0006085c112821b00160134252801b008a0a9401782dd05b61774009801f00fa078c013401f803e034a017c01b01b600bc056801f014215f440a801300650136000801b08d21294001804b0016086c02280fb044a17742be804d001e00c2026c0010036002c24880cd05c211a42448423041e03ec212846100ba021404683d1039a0c4402683388097129402580010036129402a8067056a018c01f406780c2000a02cc39d0b95015600084a500e2002c05780cb0051013603e81df004d012e00083c4803300640184047849201cc01e40458896119401e4037806e17842ef84a90bb100de01b8603096e17d201bc4ab096217ca014c5a70b3612ac2d2401f8002029433a401380820784036800f00ad000e00185c7003e16ec25584b1095e17142df85c303560cbc1708012803f000c2e3801b094a019403b81db03ba004c2e184ad05c216fa001c01b094a007c001803e803f006c25282db003e16ec053806503b6004a00fc00105ba16fc25c84b70b8603542e240138b1a16ac2de80290065000e00d80030936113c20983870079001e05180018002001c252805c8003002c009805f07420acc0088081000e1294025801f006e02a40478045008e00040184047800e0114252804b162e0dac30b80ab0b2e022c0234001800e0e8402f804b006e020425282b301520114009808f012a007c07b8011044a00042ee845506520cc406c819f0c2e0372022c5bf0b8e12b425884a90b8616ec1e685c4806f004c02a80b9003e0044072804b012e011400982e301322bdc1d082b301ee116c06c861700aa017c0408007094a019c05e80e30186021c187830b05a20d2c034862700b2120c1a4804d006e1114113404580be01140254067812e0b8c008801f00be0e84003804b00aa)) (q (ReplayFast.packedGroup 4 0xe426d84d309be0e4426b87630ece236c0f9800d13c2235c20a88d9142e2984131800504c20ecc23c802a801b004401d400b80020024005812b00a2054c008801311aa00340078887115e270426f850915cd004e00580090256004c00780011166003409d88808027002c02881530225002e000800b002200244068809001a003c3f783dd10050026004800b00410026000805b006a003400780530165001e003805b0012003c0214009800202d403c84810126277c03d40078012000400880070026022446a4013800e04fc4d0855f09c200e406f40098002001c0048035009e04fc030800d01390026000800900162032004c009001600343f74009801600444048677001e200a003c0070002002c40380111192233400680af110a003c17a820d1159001e00580111192158440340038002000c00e804f00220314067866d0ce1000e02f800b000e006400140078002001c008801b094a0024009803f013e011c2508431060a0b6c04682dd00fd004e00480130036129425a806500ee076c10580ab01b600ca004c0070026000c025801b094a115400f80150046009401b8029065e0cb419280ad0002006c00580c7019a087c07b8091038e01040198017018a002401384ab0ce1009e2e8859500de17ba012c00100460054252801b003e) (ReplayFast.packedGroup 0 0x580df0016002400380490002000c095801111aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16504 : (runProg 6 (evenMask 217) (s16504,get4 s16504 0) p16504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h54 h66 h80 h85 h104 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16504 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6931,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1511,Z2824,(R Z4902 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R Z7188 u16 16) u80 80),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1817 u67 67) u97 97),(R u54 Z3178 54),Z5407⟩,⟨⟨(R u91 Z971 91),Z7643,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2157 108),Z3517,Z5776⟩,⟨(R u120 Z1236 120),Z2415,Z3882,Z6486⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6972,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1544,(R u121 Z2931 121),Z5092⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7295 u16 16) u80 80),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3260,Z5462⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z7789,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,(R u108 Z2258 108),Z3632,Z5954⟩,⟨Z1354,(R u108 (R u104 Z2472 104) 108),(R Z4762 u8 8),Z6722⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7007,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u91 Z1591 91),(R u121 Z2973 121),Z5215⟩,⟨⟨Z715,(R (R Z7428 u16 16) u80 80),Z715,Z715⟩,(R u37 Z1972 37),(R u120 Z3295 120),Z5500⟩,⟨(R u54 Z1111 54),(R u37 Z2278 37),Z3668,Z6046⟩,⟨(R u91 Z1390 91),(R (R Z2590 u116 116) u118 118),(R Z4807 u8 8),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z395 104),(R (R Z7076 u16 16) u80 80),(R u104 Z395 104),(R u104 Z395 104)⟩,(R u37 (R u1 Z1677 1) 37),(R Z3100 u116 116),Z5366⟩,⟨⟨(R Z773 u80 80),(R (R Z7459 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u120 (R u104 Z2054 104) 120),Z3380,Z5661⟩,⟨(R u21 Z1164 21),(R Z2353 u38 38),Z3818,(R (R Z6304 u16 16) u80 80)⟩,⟨(R u91 Z1429 91),(R u52 Z2661 52),(R Z4858 u8 8),Z6843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6936 u16 16) u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1515,(R u120 Z2833 120),Z4964⟩,⟨⟨(R u108 Z600 108),(R (R Z7193 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u52 Z1828 52),(R Z3205 u118 118),Z5424⟩,⟨⟨Z1001,Z7696,Z1001,Z1001⟩,(R u108 Z2197 108),Z3524,Z5786⟩,⟨(R u120 Z1245 120),Z2429,Z4691,Z6552⟩⟩,⟨⟨⟨Z161,Z6980,Z161,Z161⟩,Z1549,(R u121 Z2935 121),Z5154⟩,⟨⟨Z678,(R (R Z7305 u16 16) u80 80),Z678,Z678⟩,(R u101 Z1895 101),Z3267,Z5470⟩,⟨(R u21 Z1096 21),(R u108 Z2263 108),Z3639,(R (R Z5971 u16 16) u80 80)⟩,⟨Z1358,(R u121 Z2516 121),(R Z4778 u8 8),(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z7026,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1598 91),(R u121 Z2978 121),Z5317⟩,⟨⟨(R Z720 u80 80),(R (R Z7434 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u104 (R u101 Z1986 101) 104),Z3322,Z5508⟩,⟨Z1132,(R u101 Z2307 101),Z3749,Z6068⟩,⟨(R u27 Z1396 27),(R u52 Z2600 52),(R Z4826 u8 8),(R (R Z6792 u16 16) u80 80)⟩⟩,⟨⟨⟨Z459,Z7085,Z459,Z459⟩,(R (R Z1734 u2 2) u38 38),(R u121 Z3137 121),Z5375⟩,⟨⟨Z883,(R (R Z7482 u16 16) u80 80),Z883,Z883⟩,(R u121 Z2093 121),Z3386,Z5695⟩,⟨Z1193,Z2377,Z3824,(R (R Z6312 u16 16) u80 80)⟩,⟨(R u21 Z1455 21),(R (R u52 Z2669 52) u56 56),(R Z4863 u8 8),Z6869⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z6944 u16 16) u80 80),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1519,(R u120 Z2840 120),Z5041⟩,⟨⟨(R Z612 u80 80),(R (R Z7201 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u108 Z1846 108),(R Z3210 u118 118),Z5432⟩,⟨⟨Z1016,Z7736,Z1016,Z1016⟩,Z2222,Z3550,Z5850⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2433,(R Z4741 u8 8),Z6594⟩⟩,⟨⟨⟨(R u66 Z183 66),Z6990,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u27 Z1559 27),(R u121 Z2940 121),Z5177⟩,⟨⟨Z689,(R (R Z7402 u16 16) u80 80),Z689,Z689⟩,(R u104 (R u101 Z1932 101) 104),Z3274,Z5487⟩,⟨(R u21 Z1101 21),(R u108 Z2269 108),Z3645,Z5994⟩,⟨(R u91 Z1380 91),Z2541,(R Z4793 u8 8),Z6739⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7041,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1643,(R u57 (R u27 Z3012 27) 57),Z5325⟩,⟨⟨(R Z747 u16 16),(R (R Z7443 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u101 Z1996 101),Z3352,Z5591⟩,⟨(R (R Z1146 u85 85) u118 118),(R u101 Z2317 101),Z3758,Z6122⟩,⟨(R u91 Z1421 91),(R Z2644 u116 116),(R Z4837 u8 8),Z6800⟩⟩,⟨⟨⟨Z478,Z7113,Z478,Z478⟩,Z1786,(R u121 Z3144 121),Z5380⟩,⟨⟨Z920,Z7516,Z920,Z920⟩,Z2122,Z3446,Z5736⟩,⟨(R Z1198 u85 85),Z2382,Z3854,(R (R Z6348 u16 16) u80 80)⟩,⟨(R Z1499 u85 85),(R (R Z2748 u85 85) u118 118),(R Z4886 u8 8),Z6905⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z6949,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1540,(R u120 (R u104 Z2905 104) 120),Z5083⟩,⟨⟨Z648,Z7252,Z648,Z648⟩,(R u108 (R u104 Z1855 104) 108),Z3234,Z5454⟩,⟨⟨(R Z1038 u116 116),Z7757,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u108 Z2254 108),Z3575,Z5860⟩,⟨Z1331,(R u108 Z2462 108),(R Z4753 u8 8),(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z6999,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,(R u91 Z1584 91),(R u121 Z2944 121),Z5191⟩,⟨⟨Z704,(R (R Z7410 u16 16) u80 80),Z704,Z704⟩,(R u101 Z1940 101),Z3283,Z5494⟩,⟨(R u54 (R u21 Z1105 21) 54),(R u108 Z2273 108),Z3661,Z6040⟩,⟨(R u91 Z1384 91),(R u52 Z2557 52),(R Z4798 u8 8),(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨Z385,(R (R Z7070 u16 16) u80 80),Z385,Z385⟩,(R Z1657 u80 80),(R u121 (R u91 Z3040 91) 121),Z5335⟩,⟨⟨Z768,(R (R Z7451 u16 16) u80 80),Z768,Z768⟩,(R u101 Z2000 101),Z3373,Z5606⟩,⟨Z1154,Z2329,Z3813,(R (R Z6173 u16 16) u80 80)⟩,⟨(R u91 Z1425 91),(R u52 Z2651 52),(R Z4852 u8 8),Z6823⟩⟩,⟨⟨⟨(R u27 Z518 27),Z7131,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1799,(R u54 Z3166 54),Z5402⟩,⟨⟨(R u66 Z926 66),Z7538,(R u66 Z926 66),(R u66 Z926 66)⟩,(R u108 Z2145 108),Z3489,Z5751⟩,⟨(R (R Z1224 u8 8) u56 56),Z2398,Z3868,Z6394⟩,⟨Z1504,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),(R Z4891 u8 8),Z6920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6932 u16 16) u80 80),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1512,(R (R Z2827 u53 53) u56 56),(R Z4903 u8 8)⟩,⟨⟨Z567,(R (R Z7190 u16 16) u80 80),Z567,Z567⟩,Z1818,Z3194,Z5409⟩,⟨⟨(R u91 Z980 91),Z7647,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2159 108),Z3519,Z5777⟩,⟨(R u120 Z1237 120),Z2420,Z3887,Z6512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6973,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1545,(R u121 Z2932 121),Z5095⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7297 u16 16) u80 80),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u101 Z1889 101),Z3262,Z5463⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z7835,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,(R u108 Z2260 108),Z3633,Z5958⟩,⟨Z1355,(R u108 Z2473 108),(R Z4765 u8 8),Z6725⟩⟩,⟨⟨⟨Z300,Z7008,Z300,Z300⟩,(R u91 Z1592 91),(R u121 Z2974 121),Z5221⟩,⟨⟨Z716,(R (R Z7429 u16 16) u80 80),Z716,Z716⟩,(R u37 Z1973 37),(R u120 Z3301 120),Z5501⟩,⟨(R u54 Z1113 54),(R u37 Z2285 37),Z3670,Z6054⟩,⟨(R u91 Z1391 91),(R Z2591 u116 116),(R Z4810 u8 8),(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z398 104),(R (R Z7077 u16 16) u80 80),(R u104 Z398 104),(R u104 Z398 104)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z3106 57),Z5370⟩,⟨⟨(R Z774 u80 80),(R (R Z7474 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u120 (R u104 Z2056 104) 120),Z3382,Z5666⟩,⟨Z1180,(R Z2354 u38 38),Z3820,(R (R Z6309 u16 16) u80 80)⟩,⟨(R u91 Z1430 91),(R u52 Z2662 52),(R Z4859 u8 8),Z6846⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z6937 u16 16) u80 80),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1516,(R u120 Z2834 120),Z5005⟩,⟨⟨(R u108 Z606 108),(R (R Z7196 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u52 Z1834 52),(R Z3206 u118 118),Z5425⟩,⟨⟨(R u52 Z1002 52),Z7699,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u108 Z2198 108),Z3525,Z5840⟩,⟨(R u120 Z1246 120),Z2430,(R Z4733 u8 8),Z6562⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z6982,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,Z1550,(R u121 Z2936 121),Z5155⟩,⟨⟨Z679,(R (R Z7399 u16 16) u80 80),Z679,Z679⟩,(R u101 Z1896 101),Z3268,Z5471⟩,⟨(R u21 Z1098 21),(R u108 Z2265 108),Z3641,Z5974⟩,⟨(R u27 Z1377 27),(R u121 Z2519 121),(R Z4784 u8 8),Z6734⟩⟩,⟨⟨⟨(R Z326 u5 5),Z7029,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1606,(R u121 Z2981 121),Z5320⟩,⟨⟨(R Z723 u80 80),(R (R Z7435 u16 16) u80 80),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u104 (R u101 Z1987 101) 104),Z3326,Z5572⟩,⟨Z1135,(R u101 Z2310 101),Z3750,Z6094⟩,⟨(R u27 Z1400 27),Z2632,(R Z4827 u8 8),Z6794⟩⟩,⟨⟨⟨Z471,Z7086,Z471,Z471⟩,(R (R Z1735 u2 2) u38 38),(R u121 Z3138 121),Z5376⟩,⟨⟨(R Z906 u2 2),(R (R Z7488 u16 16) u80 80),(R Z906 u2 2),(R Z906 u2 2)⟩,(R u121 Z2096 121),Z3388,Z5716⟩,⟨Z1194,Z2378,Z3825,(R (R Z6342 u16 16) u80 80)⟩,⟨Z1476,(R (R u52 Z2670 52) u56 56),(R Z4866 u8 8),Z6872⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z6945 u16 16) u80 80),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1520,(R u120 Z2841 120),Z5073⟩,⟨⟨(R Z639 u5 5),Z7205,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u108 (R u104 Z1849 104) 108),Z3211,Z5441⟩,⟨⟨Z1026,Z7739,Z1026,Z1026⟩,(R u108 Z2250 108),Z3551,Z5851⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2435,(R Z4748 u8 8),Z6598⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6992,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u27 Z1560 27),(R u121 Z2941 121),Z5180⟩,⟨⟨Z690,(R (R Z7405 u16 16) u80 80),Z690,Z690⟩,(R u104 (R u101 Z1933 101) 104),Z3276,Z5491⟩,⟨(R u54 (R u21 Z1102 21) 54),(R u108 Z2270 108),Z3649,Z6022⟩,⟨(R u91 Z1381 91),(R u54 (R u52 Z2552 52) 54),(R Z4794 u8 8),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z7044,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1645,(R u57 (R u27 Z3015 27) 57),Z5326⟩,⟨⟨Z761,(R (R Z7444 u16 16) u80 80),Z761,Z761⟩,(R u101 Z1997 101),Z3353,Z5596⟩,⟨Z1148,(R u101 Z2320 101),Z3799,Z6130⟩,⟨(R u91 Z1422 91),(R Z2645 u116 116),(R Z4838 u8 8),Z6801⟩⟩,⟨⟨⟨Z501,Z7119,Z501,Z501⟩,Z1787,(R u121 Z3149 121),Z5381⟩,⟨⟨(R u66 Z921 66),Z7525,(R u66 Z921 66),(R u66 Z921 66)⟩,Z2134,Z3447,Z5737⟩,⟨Z1199,Z2388,Z3860,Z6354⟩,⟨Z1500,(R u54 Z2771 54),(R Z4887 u8 8),Z6908⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z6950,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1541,(R u120 (R (R Z2907 u116 116) u118 118) 120),Z5085⟩,⟨⟨Z660,Z7255,Z660,Z660⟩,(R u108 (R u104 Z1862 104) 108),Z3257,Z5457⟩,⟨⟨(R Z1039 u116 116),Z7758,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u108 Z2255 108),Z3613,Z5861⟩,⟨Z1344,(R u104 Z2463 104),(R Z4757 u8 8),Z6719⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z7000,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u91 Z1585 91),(R u121 Z2945 121),Z5192⟩,⟨⟨Z705,(R (R Z7423 u16 16) u80 80),Z705,Z705⟩,(R u37 Z1969 37),(R Z3285 u56 56),Z5496⟩,⟨Z1107,(R u108 Z2274 108),Z3663,(R (R Z6041 u16 16) u80 80)⟩,⟨(R u91 Z1385 91),(R u54 Z2560 54),(R Z4802 u8 8),(R (R Z6781 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z386 104),(R (R Z7071 u16 16) u80 80),(R u104 Z386 104),(R u104 Z386 104)⟩,(R Z1658 u80 80),(R u121 (R u91 Z3041 91) 121),Z5353⟩,⟨⟨Z770,(R (R Z7452 u16 16) u80 80),Z770,Z770⟩,(R u120 (R u104 Z2049 104) 120),Z3375,Z5636⟩,⟨Z1156,Z2341,Z3814,(R (R Z6175 u16 16) u80 80)⟩,⟨(R u91 Z1426 91),(R u52 Z2655 52),(R Z4853 u8 8),Z6824⟩⟩,⟨⟨⟨(R u27 Z522 27),Z7135,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1812 u97 97),(R u54 Z3172 54),Z5403⟩,⟨⟨(R Z931 u81 81),Z7555,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u108 Z2154 108),Z3491,Z5752⟩,⟨(R (R Z1227 u8 8) u56 56),Z2401,Z3875,Z6398⟩,⟨Z1505,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R Z4892 u8 8),Z6923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6934 u16 16) u80 80),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1513,(R (R Z2829 u53 53) u56 56),Z4906⟩,⟨⟨Z579,(R (R Z7191 u16 16) u80 80),Z579,Z579⟩,(R u52 Z1821 52),Z3200,Z5415⟩,⟨⟨Z989,Z7676,Z989,Z989⟩,Z2168,Z3521,Z5780⟩,⟨(R u120 Z1240 120),Z2421,Z4563,Z6534⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1546,(R u121 Z2933 121),Z5100⟩,⟨⟨Z671,(R (R Z7298 u16 16) u80 80),Z671,Z671⟩,(R u101 Z1891 101),Z3264,Z5466⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),(R u108 Z2261 108),Z3635,(R (R Z5969 u16 16) u80 80)⟩,⟨Z1356,(R u104 Z2475 104),(R Z4766 u8 8),Z6726⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z7022,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1596 91),(R u121 Z2976 121),Z5292⟩,⟨⟨Z717,(R (R Z7432 u16 16) u80 80),Z717,Z717⟩,(R u37 Z1974 37),Z3303,Z5506⟩,⟨(R u54 Z1114 54),(R u37 Z2291 37),Z3742,Z6062⟩,⟨(R u91 Z1392 91),(R (R Z2593 u116 116) u118 118),(R Z4811 u8 8),(R (R Z6788 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z400 u80 80),(R (R Z7080 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1712,(R u121 Z3132 121),Z5371⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7477 u16 16) u80 80),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u120 (R u104 Z2057 104) 120),Z3384,Z5669⟩,⟨Z1182,Z2365,Z3822,(R (R Z6310 u16 16) u80 80)⟩,⟨Z1446,(R u52 Z2663 52),(R Z4860 u8 8),Z6850⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z6940 u16 16) u80 80),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1517,(R u120 Z2837 120),Z5039⟩,⟨⟨(R u108 Z607 108),(R (R Z7197 u16 16) u80 80),(R u108 Z607 108),(R u108 Z607 108)⟩,(R (R Z1840 u40 40) u44 44),Z3207,Z5430⟩,⟨⟨(R u52 Z1005 52),Z7721,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u108 Z2201 108),Z3545,Z5841⟩,⟨(R u120 Z1247 120),Z2431,(R Z4736 u8 8),Z6564⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z6983,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,Z1551,(R u121 Z2938 121),Z5175⟩,⟨⟨Z680,(R (R Z7400 u16 16) u80 80),Z680,Z680⟩,(R u101 Z1901 101),Z3270,Z5472⟩,⟨(R u54 (R u21 Z1099 21) 54),(R u108 Z2266 108),Z3642,Z5982⟩,⟨(R u91 Z1378 91),(R u121 Z2525 121),(R Z4788 u8 8),Z6737⟩⟩,⟨⟨⟨Z334,Z7036,Z334,Z334⟩,Z1621,(R u121 Z2982 121),Z5321⟩,⟨⟨Z724,(R (R Z7438 u16 16) u80 80),Z724,Z724⟩,(R u104 (R u101 Z1988 101) 104),Z3341,Z5574⟩,⟨(R (R Z1144 u85 85) u118 118),(R u101 Z2311 101),Z3754,(R (R Z6110 u16 16) u80 80)⟩,⟨(R u27 Z1401 27),Z2639,(R Z4828 u8 8),Z6795⟩⟩,⟨⟨⟨Z472,Z7089,Z472,Z472⟩,(R (R Z1737 u2 2) u38 38),(R u121 Z3142 121),Z5377⟩,⟨⟨(R Z908 u2 2),Z7502,(R Z908 u2 2),(R Z908 u2 2)⟩,(R (R Z2112 u73 73) u97 97),Z3390,Z5732⟩,⟨(R Z1196 u85 85),Z2379,Z3833,(R (R Z6345 u16 16) u80 80)⟩,⟨(R Z1495 u85 85),(R u101 Z2738 101),(R Z4867 u8 8),(R (R Z6886 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z6947,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1534,(R u120 (R u104 Z2893 104) 120),Z5078⟩,⟨⟨(R Z640 u5 5),Z7206,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u104 Z1851 104),Z3219,Z5443⟩,⟨⟨Z1032,Z7740,Z1032,Z1032⟩,(R u108 Z2251 108),Z3563,Z5852⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2438,(R Z4750 u8 8),Z6672⟩⟩,⟨⟨⟨Z247,Z6995,Z247,Z247⟩,(R u27 Z1570 27),(R u121 Z2942 121),Z5184⟩,⟨⟨Z691,(R (R Z7406 u16 16) u80 80),Z691,Z691⟩,(R u104 (R u101 Z1935 101) 104),Z3277,Z5492⟩,⟨(R u21 Z1103 21),(R u108 Z2271 108),Z3651,Z6026⟩,⟨(R u91 Z1382 91),(R u54 (R u52 Z2553 52) 54),(R Z4796 u8 8),Z6752⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7052,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1655 u80 80),(R u121 (R u91 Z3029 91) 121),Z5330⟩,⟨⟨Z764,(R (R Z7447 u16 16) u80 80),Z764,Z764⟩,(R u101 Z1998 101),Z3359,Z5601⟩,⟨(R u21 Z1151 21),(R u101 Z2322 101),Z3810,Z6134⟩,⟨(R u91 Z1423 91),(R u52 Z2649 52),(R Z4847 u8 8),Z6819⟩⟩,⟨⟨⟨(R u66 Z505 66),Z7122,(R u66 Z505 66),(R u66 Z505 66)⟩,Z1788,(R u121 Z3150 121),Z5397⟩,⟨⟨Z924,Z7526,Z924,Z924⟩,Z2135,Z3449,Z5741⟩,⟨Z1201,Z2389,Z3861,Z6362⟩,⟨Z1501,(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R Z4888 u8 8),(R (R Z6917 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z6953,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1542,(R u57 Z2929 57),Z5089⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7263,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u37 Z1879 37),Z3258,Z5458⟩,⟨⟨(R Z1040 u116 116),Z7761,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2256 108),Z3614,Z5862⟩,⟨Z1345,(R u108 (R u104 Z2466 104) 108),(R Z4758 u8 8),Z6720⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z7003,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,(R u91 Z1586 91),(R u57 Z2947 57),Z5193⟩,⟨⟨Z706,(R (R Z7424 u16 16) u80 80),Z706,Z706⟩,(R u37 Z1970 37),Z3291,Z5497⟩,⟨(R u54 Z1108 54),(R u108 Z2275 108),Z3665,(R (R Z6042 u16 16) u80 80)⟩,⟨(R u91 Z1387 91),(R (R Z2588 u116 116) u118 118),(R Z4803 u8 8),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z389 104),(R (R Z7072 u16 16) u80 80),(R u104 Z389 104),(R u104 Z389 104)⟩,(R u37 (R u1 Z1666 1) 37),(R Z3075 u44 44),Z5357⟩,⟨⟨(R Z771 u80 80),(R (R Z7455 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u120 (R u104 Z2051 104) 120),Z3376,Z5641⟩,⟨Z1157,Z2345,Z3816,Z6200⟩,⟨(R u91 Z1427 91),(R u52 Z2656 52),(R Z4856 u8 8),Z6830⟩⟩,⟨⟨⟨(R u91 Z544 91),Z7136,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R Z1813 u67 67) u97 97),(R u54 Z3173 54),Z5405⟩,⟨⟨(R u27 Z941 27),Z7559,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2155 108),Z3495,Z5773⟩,⟨(R u120 Z1231 120),Z2403,Z3880,Z6454⟩,⟨Z1507,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R Z4893 u8 8),Z6927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6935 u16 16) u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1514,(R (R Z2830 u53 53) u56 56),Z4914⟩,⟨⟨(R u108 Z595 108),(R (R Z7192 u16 16) u80 80),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1822,Z3203,Z5417⟩,⟨⟨(R u52 Z999 52),Z7691,(R u52 Z999 52),(R u52 Z999 52)⟩,Z2170,Z3522,Z5781⟩,⟨(R u120 Z1242 120),Z2424,Z4671,Z6536⟩⟩,⟨⟨⟨Z141,Z6977,Z141,Z141⟩,Z1548,(R u121 Z2934 121),Z5152⟩,⟨⟨Z676,(R (R Z7301 u16 16) u80 80),Z676,Z676⟩,(R u101 Z1892 101),Z3265,Z5467⟩,⟨Z1095,(R u108 Z2262 108),Z3637,(R (R Z5970 u16 16) u80 80)⟩,⟨Z1357,(R u108 (R u104 Z2478 104) 108),(R Z4767 u8 8),Z6729⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z7025,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1597 91),(R u121 Z2977 121),Z5302⟩,⟨⟨(R Z719 u80 80),(R (R Z7433 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u104 (R u101 Z1985 101) 104),(R u120 Z3308 120),Z5507⟩,⟨(R u54 Z1115 54),(R u101 Z2304 101),Z3746,Z6066⟩,⟨(R u91 Z1393 91),Z2594,(R Z4812 u8 8),(R (R Z6791 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7081 u16 16) u80 80),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1733 u38 38),(R u121 Z3136 121),Z5372⟩,⟨⟨(R u1 Z840 1),(R (R Z7481 u16 16) u80 80),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u104 Z2059 104),Z3385,Z5691⟩,⟨Z1184,Z2376,Z3823,(R (R Z6311 u16 16) u80 80)⟩,⟨Z1447,(R u52 Z2667 52),(R Z4862 u8 8),Z6854⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z6941 u16 16) u80 80),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1518,(R u120 Z2839 120),Z5040⟩,⟨⟨(R u108 Z611 108),(R (R Z7200 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u104 Z1845 104),(R Z3208 u118 118),Z5431⟩,⟨⟨(R u52 Z1008 52),Z7735,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u108 Z2205 108),Z3546,Z5842⟩,⟨Z1248,Z2432,(R Z4740 u8 8),Z6566⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z6986,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1552,(R u121 Z2939 121),Z5176⟩,⟨⟨Z688,(R (R Z7401 u16 16) u80 80),Z688,Z688⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3271,Z5481⟩,⟨(R u21 Z1100 21),(R u108 Z2268 108),Z3644,Z5990⟩,⟨(R u91 Z1379 91),(R (R Z2537 u81 81) u97 97),(R Z4789 u8 8),Z6738⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7038 u16 16) u80 80),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1629 u16 16),(R u57 (R u27 Z3003 27) 57),Z5324⟩,⟨⟨Z739,(R (R Z7439 u16 16) u80 80),Z739,Z739⟩,(R u101 Z1995 101),Z3351,Z5587⟩,⟨(R (R Z1145 u85 85) u118 118),(R u101 Z2316 101),Z3756,Z6114⟩,⟨(R u27 Z1402 27),(R Z2642 u116 116),(R Z4836 u8 8),Z6796⟩⟩,⟨⟨⟨Z475,Z7108,Z475,Z475⟩,(R Z1759 u97 97),(R u121 Z3143 121),Z5379⟩,⟨⟨(R Z909 u2 2),Z7513,(R Z909 u2 2),(R Z909 u2 2)⟩,Z2117,Z3441,Z5735⟩,⟨(R Z1197 u85 85),Z2381,Z3835,(R (R Z6347 u16 16) u80 80)⟩,⟨(R Z1498 u85 85),(R u101 Z2740 101),(R Z4875 u8 8),(R (R Z6902 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6948,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1535,(R u120 (R u104 Z2895 104) 120),Z5082⟩,⟨⟨Z647,Z7248,Z647,Z647⟩,(R u108 Z1853 108),Z3233,Z5452⟩,⟨⟨(R Z1037 u116 116),Z7754,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2252 108),Z3572,Z5854⟩,⟨Z1324,(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z4752 u8 8),Z6715⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z6996,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,(R u27 Z1572 27),(R u121 Z2943 121),Z5190⟩,⟨⟨Z703,(R (R Z7409 u16 16) u80 80),Z703,Z703⟩,(R u101 Z1936 101),Z3280,Z5493⟩,⟨(R u54 (R u21 Z1104 21) 54),(R u108 Z2272 108),Z3653,Z6030⟩,⟨(R u91 Z1383 91),(R u54 (R u52 Z2554 52) 54),(R Z4797 u8 8),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z383 104),(R (R Z7068 u16 16) u80 80),(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1656 u80 80),(R u121 (R u91 Z3038 91) 121),Z5334⟩,⟨⟨Z765,(R (R Z7448 u16 16) u80 80),Z765,Z765⟩,(R u101 Z1999 101),Z3372,Z5602⟩,⟨(R u21 Z1152 21),Z2325,Z3811,Z6162⟩,⟨(R u91 Z1424 91),(R u52 Z2650 52),(R Z4849 u8 8),Z6820⟩⟩,⟨⟨⟨(R Z508 u73 73),Z7128,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1791,Z3158,Z5401⟩,⟨⟨(R u66 Z925 66),Z7533,(R u66 Z925 66),(R u66 Z925 66)⟩,(R u108 Z2144 108),Z3463,Z5750⟩,⟨Z1202,Z2392,Z3866,Z6366⟩,⟨Z1502,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R Z4889 u8 8),Z6918⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z6954,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1543,(R u121 Z2930 121),Z5091⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7293 u16 16) u80 80),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u37 Z1882 37),Z3259,Z5461⟩,⟨⟨(R Z1041 u116 116),Z7768,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2257 108),Z3616,Z5872⟩,⟨Z1350,(R u104 Z2469 104),(R Z4761 u8 8),Z6721⟩⟩,⟨⟨⟨(R u66 Z290 66),Z7004,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u91 Z1590 91),(R u57 Z2956 57),Z5214⟩,⟨⟨Z707,(R (R Z7425 u16 16) u80 80),Z707,Z707⟩,(R u37 Z1971 37),(R u120 Z3292 120),Z5498⟩,⟨(R u54 Z1110 54),Z2276,Z3666,(R (R Z6043 u16 16) u80 80)⟩,⟨(R u91 Z1388 91),(R (R Z2589 u116 116) u118 118),(R Z4806 u8 8),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u104 Z392 104),(R (R Z7073 u16 16) u80 80),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u37 (R u1 Z1672 1) 37),(R u108 Z3094 108),Z5360⟩,⟨⟨(R Z772 u80 80),(R (R Z7456 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u120 (R u104 Z2053 104) 120),Z3378,Z5656⟩,⟨Z1158,(R Z2350 u38 38),Z3817,(R (R Z6302 u16 16) u80 80)⟩,⟨(R u91 Z1428 91),(R u52 Z2657 52),(R Z4857 u8 8),Z6842⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7173 u16 16) u80 80),(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1814 u67 67) u97 97),(R u54 Z3175 54),Z5406⟩,⟨⟨(R u91 Z967 91),Z7566,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2156 108),Z3496,Z5774⟩,⟨(R u120 Z1234 120),Z2406,Z3881,Z6458⟩,⟨Z1509,Z2806,(R Z4901 u8 8),Z6930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16504 ok16504)
