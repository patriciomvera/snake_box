import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s25756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783712106397941788) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 7084387479601361141788) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 129751768203276) (lf 5839167571) (lf 5839167571)) (lf 2089207)) (node (node (lf 1206988891270258692) (lf 1116985075893731368) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564851) (lf 8855473075661373751336) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 129752707727386) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415)) (node (node (lf 7895918115861830975622) (lf 1116999922454822970) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 1135009369001033786) (lf 139100906021045) (lf 139100906021045)) (node (lf 843877) (lf 8707854102468317904964) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 103914386137229) (lf 1117018065000661092) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561454579844) (lf 1112503470323793988) (lf 116561454579844) (lf 116561454579844)) (lf 9372026984762366017710) (lf 3490145))) (node (node (node (lf 1204359) (lf 1035935127148740636) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 1116978477548699676) (lf 4094009357) (lf 4094009357)) (node (lf 117112149942421) (lf 107761669537806) (lf 117112149942421) (lf 117112149942421)) (lf 16980599003)) (node (node (lf 1171597) (lf 1080958477897957420) (lf 1171597) (lf 1171597)) (node (lf 8120705081) (lf 8855274919476792344620) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 114361826410556) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743073)) (node (node (lf 101715094446217) (lf 1080971125838446656) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298023808194401632412) (lf 1117009263874277460) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 925737) (lf 3326251)) (node (node (lf 10671546511) (lf 1135039060579942512) (lf 10671546511) (lf 10671546511)) (node (lf 663623) (lf 7674512142180183867400) (lf 663623) (lf 663623)) (lf 141303419363565) (lf 3449251))) (node (node (node (lf 9463472261) (lf 864777999202385950) (lf 9463472261) (lf 9463472261)) (node (lf 130853629116558) (lf 8855211861385427648542) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134471) (lf 8191048004439824875540) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700)) (node (node (lf 14161240211) (lf 1116988374428614702) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9372026947921477763116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 129755660517446) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 8043492070650799079562) (lf 1135023667417153620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 12013600776) (lf 17114341567) (lf 17114341567)) (lf 13429734148749317144620) (lf 3408193)) (node (node (lf 105563720745112) (lf 6862999526919656341528) (lf 105563720745112) (lf 105563720745112)) (node (lf 1794243) (lf 7305793433487435923464) (lf 1794243) (lf 1794243)) (lf 2056439) (lf 85771235647516))) (node (node (node (lf 11208302727) (lf 878296496611885096) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530132) (lf 1080950779504492574) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16644735128) (lf 8117450179329202356244) (lf 16644735128) (lf 16644735128)) (lf 139104127525053)) (node (node (lf 6641530511650192507012) (lf 1080962875944468532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860085) (lf 9150422829054728552500) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 140753327095916) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 10537361557) (lf 131950724382816) (lf 10537361557) (lf 10537361557)) (node (lf 12953559225) (lf 13960110160) (lf 12953559225) (lf 12953559225)) (lf 1957999) (lf 3342673)) (node (node (lf 15369347205) (lf 8412471988117571960860) (lf 15369347205) (lf 15369347205)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (lf 16980582645) (lf 83572212629528)))) (node (node (node (node (lf 155655) (lf 837755301926486044) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 7674728317161321299980) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515448)) (node (node (lf 1206988891270258692) (lf 1144006673658003496) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564823) (lf 9372026945722454507560) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 8117414153830718210074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099734106302)) (node (node (lf 1261021641035644936) (lf 1144021520219095098) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557138589) (lf 1080969471202164800) (lf 106115557138589) (lf 106115557138589)) (node (lf 7584145449) (lf 8781587036667273412678) (lf 7584145449) (lf 7584145449)) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 1144039662764933220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 9372022478413690945710) (lf 3178861))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 8855464061865049227292) (lf 12684992653) (lf 12684992653)) (node (lf 16443416773) (lf 122055320911886) (lf 16443416773) (lf 16443416773)) (lf 17114816699)) (node (node (lf 1712271) (lf 1135001673426501676) (lf 1712271) (lf 1712271)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 130854501072956) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590881)) (node (node (lf 1515673) (lf 1135014321366990912) (lf 1515673) (lf 1515673)) (node (lf 4362592303) (lf 1080990361923141728) (lf 4362592303) (lf 4362592303)) (lf 909419) (lf 3506485)) (node (node (lf 14966841503) (lf 1135043458626453624) (lf 14966841503) (lf 14966841503)) (node (lf 5436383241) (lf 7674539163777948139528) (lf 5436383241) (lf 5436383241)) (lf 140753663541484) (lf 3219847))) (node (node (node (lf 10000375941) (lf 86870747512862) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 6862999530218191224862) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 107762072190996) (lf 14430036119) (lf 14430036119)) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 1144009972192886830) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 8412553062806469427246) (lf 138001528610971) (lf 138001528610971)) (node (lf 1585337444088922192) (lf 122059750096976) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304224751857)) (node (node (lf 1286173) (lf 1026938372113596502) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 16577036300) (lf 12819226783) (lf 12819226783)) (lf 139104127639781) (lf 3547567)) (node (node (lf 12148088995) (lf 8486340027006813945880) (lf 12148088995) (lf 12148088995)) (node (lf 1925259) (lf 9445615746041636225032) (lf 1925259) (lf 1925259)) (lf 2056403) (lf 878287699444989976))) (node (node (node (lf 13355835527) (lf 864783496760524840) (lf 13355835527) (lf 13355835527)) (node (lf 16443187381) (lf 8855211866882985787432) (lf 16443187381) (lf 16443187381)) (node (lf 6376087579) (lf 9445669795834234535956) (lf 6376087579) (lf 6376087579)) (lf 9445872513899808129212)) (node (node (lf 7822230220957683957892) (lf 1135006071473012788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 8781532987974186729532) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 86322065875085) (lf 136352529055840) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 16577822828) (lf 565315) (lf 565315)) (lf 110621361578709332567638062) (lf 3539287)) (node (node (lf 1026915284316078212) (lf 6641602571436743295004) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 16040714439) (lf 6936669403027247153164) (lf 16040714439) (lf 16040714439)) (lf 16980549861) (lf 1080947482781679640)))) (node (node (node (node (lf 548883) (lf 954870333855924252) (lf 548883) (lf 548883)) (node (lf 101166412513416) (lf 9150449837458353291292) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 9445624755439914237964) (lf 1744981) (lf 1744981)) (lf 1153058410315284664)) (node (node (lf 43433863667727) (lf 864785695783780396) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361316282518) (lf 7084360466799689891884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766813) (lf 8117504225823265783834) (lf 139103053766813) (lf 139103053766813)) (lf 2105473)) (node (node (lf 1261038683667202056) (lf 105562445185088) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139101174472861) (lf 8855464081656258527296) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121098341) (lf 8781641085360360095824) (lf 8121098341) (lf 8121098341)) (lf 3293467)) (node (node (lf 52228882915343) (lf 1117019164512288870) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035945575865442498) (lf 8190984947447971807240) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129856946257) (lf 3285391))) (node (node (node (lf 1597603) (lf 1135014318951071772) (lf 1597603) (lf 1597603)) (node (lf 129754989961356) (lf 9298239962830412316700) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330671253) (lf 7231970431693979353102) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 1712265) (lf 837765197531136046) (lf 1712265) (lf 1712265)) (node (lf 12953526441) (lf 9298113870836938735660) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 120959433146436) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 50031738740763) (lf 116561319559252) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1135043453861691488) (lf 4228341791) (lf 4228341791)) (lf 16040943843) (lf 3506487)) (node (node (lf 12953313437) (lf 1144052856904466556) (lf 12953313437) (lf 12953313437)) (node (lf 745539) (lf 108860778528776) (lf 745539) (lf 745539)) (lf 140753663525072) (lf 3441021))) (node (node (node (lf 13221666949) (lf 1080950781316562974) (lf 13221666949) (lf 13221666949)) (node (lf 1532083) (lf 8412553054010376405022) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 122055723565076) (lf 16711868629) (lf 16711868629)) (lf 141304224719069)) (node (node (lf 83418980840616371454885892) (lf 954862086377865268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 8486529190285791756334) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 122060555403356) (lf 15504007331) (lf 15504007331)) (lf 1157564759124410608)) (node (node (lf 33537051025421) (lf 1117010368419266646) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581121) (lf 16577101844) (lf 1581121) (lf 1581121)) (lf 132507057823917) (lf 3162443)) (node (node (lf 15369412771) (lf 963853889584152600) (lf 15369412771) (lf 15369412771)) (node (lf 7449747535) (lf 8191291192222633558024) (lf 7449747535) (lf 7449747535)) (lf 2007157) (lf 783709907374686232))) (node (node (node (lf 1122313) (lf 92368305651752) (lf 1122313) (lf 1122313)) (node (lf 466967) (lf 8486367057400671240232) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 9445723839029763080212) (lf 14832853147) (lf 14832853147)) (lf 70927023726687)) (node (node (lf 5838675991) (lf 864793392365174842) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 8855473082258443518004) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143297191) (lf 8117459212916736180292) (lf 131407143297191) (lf 131407143297191)) (lf 3293453)) (node (node (lf 121506572230797) (lf 139647305891936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 16577839214) (lf 1614019) (lf 1614019)) (lf 132507192058031) (lf 3293533)) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 8191048000041778364428) (lf 16040714383) (lf 16040714383)) (lf 16443547829) (lf 1134990678310223896)))) (node (node (node (node (lf 1204357) (lf 107212853477404) (lf 1204357) (lf 1204357)) (node (lf 1342130966160048162) (lf 9371909845535072895004) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14295916741) (lf 8191345237617185357836) (lf 14295916741) (lf 14295916741)) (lf 8523833403)) (node (node (lf 1216014783430770703) (lf 107213927219244) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 9297969755648862617644) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944732) (lf 8191345245313766752282) (lf 138553297944732) (lf 138553297944732)) (lf 70927023841345)) (node (node (lf 1253527) (lf 1035933476740448320) (lf 1253527) (lf 1253527)) (node (lf 139100905906333) (lf 9298239982621621616704) (lf 139100905906333) (lf 139100905906333)) (node (lf 8120999977) (lf 9445795929609149972560) (lf 8120999977) (lf 8120999977)) (lf 3490079)) (node (node (lf 10671579287) (lf 1144040762276560998) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489704943750) (lf 5682263782215928414216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657969261) (lf 3252619))) (node (node (node (lf 1409359877) (lf 774706006654812190) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 6936669407425293664276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 70926889361469)) (node (node (lf 10403094675) (lf 107214061436974) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1144008871808598060) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530023070) (lf 140750642741316) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 70926084087873)) (node (node (lf 10404369013426366930962) (lf 1080980471888609364) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341855) (lf 9372026979807314968678) (lf 8523341855) (lf 8523341855)) (lf 68727060930661) (lf 3506491)) (node (node (lf 1286297) (lf 6862945483724127797272) (lf 1286297) (lf 1286297)) (node (lf 1695939) (lf 129751499767816) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 3408255))) (node (node (node (lf 2617368583) (lf 1135014319085289502) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 864777996316704798) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644751572) (lf 7231970434992514236436) (lf 16644751572) (lf 16644751572)) (lf 141304224522429)) (node (node (lf 117110136283283) (lf 1026919680415924276) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738222026781) (lf 837768493180338228) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681093) (lf 129757271130206) (lf 130307497681093) (lf 130307497681093)) (lf 1157564758855909568)) (node (node (lf 51129237020685) (lf 125353654517856) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865320508) (lf 16577429564) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1080994218402152620) (lf 3342667)) (node (node (lf 15369412777) (lf 6862900449926877265948) (lf 15369412777) (lf 15369412777)) (node (lf 5302181903) (lf 5682263784414951669772) (lf 5302181903) (lf 5302181903)) (lf 8389566549) (lf 878304192119652376))) (node (node (node (lf 1155211) (lf 1035920282600914984) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 8486466136592473571368) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 108861986488346) (lf 14698569883) (lf 14698569883)) (lf 141304358985951)) (node (node (lf 14429642899) (lf 107214866743354) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 8412670162993851039802) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365720617126) (lf 8191291225207982391364) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260687)) (node (node (lf 14832345237) (lf 1035953271707844708) (lf 14832345237) (lf 14832345237)) (node (lf 1613893) (lf 17181892736) (lf 1613893) (lf 1613893)) (lf 140203773452495) (lf 3318163)) (node (node (lf 11342766215) (lf 810733701276532764) (lf 11342766215) (lf 11342766215)) (node (lf 1513271053890756686) (lf 108861046964236) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1040503) (lf 878288799225069596))))) (node (node (node (node (node (lf 155653) (lf 878297595318222876) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 837755299040804892) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 130851279847436) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 147336437276676) (lf 1116999921246863400) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466535) (lf 9150620980841263448104) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 130852219371546) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824383)) (node (node (lf 1253401) (lf 1135009370007896122) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 9150620990736868098106) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040425) (lf 8781650085962545086532) (lf 6913040425) (lf 6913040425)) (lf 3408153)) (node (node (lf 121506572181645) (lf 1135032459752079460) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357547602052) (lf 1112519962998456388) (lf 125357547602052) (lf 125357547602052)) (lf 8855513644349823500462) (lf 3514795))) (node (node (node (lf 1335431) (lf 1080949681804935196) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 1134992876326617116) (lf 7315365933) (lf 7315365933)) (node (lf 14832804037) (lf 108861181181966) (lf 14832804037) (lf 14832804037)) (lf 16980598971)) (node (node (lf 14026924173) (lf 1080971124496269356) (lf 14026924173) (lf 14026924173)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 120958896275516) (lf 53332690001951) (lf 53332690001951)) (lf 70927023743041)) (node (node (lf 10268876937) (lf 1116998270033264704) (lf 10268876937) (lf 10268876937)) (node (lf 9298010295745849426076) (lf 8855473099850629562452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 991273) (lf 3375413)) (node (node (lf 14966579351) (lf 1144046256076603504) (lf 14966579351) (lf 14966579351)) (node (lf 5436399625) (lf 8117233999950018412552) (lf 5436399625) (lf 5436399625)) (lf 132507192107217) (lf 3506553))) (node (node (node (lf 10000343173) (lf 954849991749959710) (lf 10000343173) (lf 10000343173)) (node (lf 130854635823246) (lf 9297933719155262193694) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134423) (lf 8781343814799604269076) (lf 14430134423) (lf 14430134423)) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 1116999921649516590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 9298276000423524368428) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329681) (lf 130855172161606) (lf 70925010329681) (lf 70925010329681)) (lf 141304358969585)) (node (node (lf 8043618172539944263818) (lf 1144030862913814612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 16577003528) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314407980) (lf 3440961)) (node (node (lf 1368227) (lf 810731502253277208) (lf 1368227) (lf 1368227)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (lf 2023635) (lf 102263910064186))) (node (node (node (lf 13355786375) (lf 783718703467708456) (lf 13355786375) (lf 13355786375)) (node (lf 12685090997) (lf 1116979577060327454) (lf 12685090997) (lf 12685090997)) (node (lf 1794139) (lf 9445624759837960749076) (lf 1794139) (lf 1794139)) (lf 9445872513900345131228)) (node (node (lf 7822122132367603810436) (lf 1080971125033140276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064438813) (lf 9297996781644673400884) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 140753461313646) (lf 15906676933) (lf 15906676933)) (lf 3514795)) (node (node (lf 10537361549) (lf 131948912312387) (lf 10537361549) (lf 10537361549)) (node (lf 17248559293) (lf 16577593424) (lf 17248559293) (lf 17248559293)) (lf 69826572574767) (lf 3359063)) (node (node (lf 15369412741) (lf 8486258964412544385052) (lf 15369412741) (lf 15369412741)) (node (lf 14966989007) (lf 8117234002149041668108) (lf 14966989007) (lf 14966989007)) (lf 16712114405) (lf 107212585041944)))) (node (node (node (node (lf 286727) (lf 864776899690758172) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 9297996768450533867548) (lf 2751782921) (lf 2751782921)) (node (lf 14430134419) (lf 8117450174931155845132) (lf 14430134419) (lf 14430134419)) (lf 17249018101)) (node (node (lf 11611119757) (lf 1144021519011135528) (lf 11611119757) (lf 11611119757)) (node (lf 2023615) (lf 8486285994806401679404) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 8191201130125690634266) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099733975230)) (node (node (lf 1261038683667218452) (lf 954868683447631936) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472885) (lf 1116998268757999680) (lf 139101174472885) (lf 139101174472885)) (node (lf 991335) (lf 9445723866517553774662) (lf 991335) (lf 991335)) (lf 3162395)) (node (node (lf 1302559) (lf 1080990363735162982) (lf 1302559) (lf 1302559)) (node (lf 6912925767) (lf 7231754255613330292744) (lf 6912925767) (lf 6912925767)) (lf 1974385) (lf 3195245))) (node (node (node (lf 1597579) (lf 1116999920441557020) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 9150611967044938924060) (lf 15906349229) (lf 15906349229)) (node (lf 14295802005) (lf 129751902421006) (lf 14295802005) (lf 14295802005)) (lf 16846250171)) (node (node (lf 1155209) (lf 1135014320024813612) (lf 1155209) (lf 1155209)) (node (lf 12416622761) (lf 9150449846254446313516) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 140750105870396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590849)) (node (node (lf 32437673631771) (lf 1144019867797536832) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 1117024657037197408) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 3522869)) (node (node (lf 122608365592719) (lf 1144050654123114616) (lf 122608365592719) (lf 122608365592719)) (node (lf 565257) (lf 8117261021547782684680) (lf 565257) (lf 565257)) (lf 132507124990160) (lf 3375485))) (node (node (node (lf 1155205) (lf 107212987695134) (lf 1155205) (lf 1155205)) (node (lf 434227) (lf 810734800788160542) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 108861583835156) (lf 122609976631495) (lf 122609976631495)) (lf 139105067180221)) (node (node (lf 46732801155093) (lf 837768496066019380) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 9150422825756193669166) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 129756331606096) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 15944730714125) (lf 1035945571368353878) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 936847138179645452) (lf 17114325167) (lf 17114325167)) (lf 130307900350637) (lf 3260741)) (node (node (lf 15369314467) (lf 9150422813661565763608) (lf 15369314467) (lf 15369314467)) (node (lf 1053962173398139018) (lf 7674737322161552801800) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 2056371) (lf 711652313336627224))) (node (node (node (lf 13355901063) (lf 878307491728326696) (lf 13355901063) (lf 13355901063)) (node (lf 12685058197) (lf 8486285992607378423848) (lf 12685058197) (lf 12685058197)) (node (lf 14967087323) (lf 8191345242015231868948) (lf 14967087323) (lf 14967087323)) (lf 9335178535360133824700)) (node (node (lf 7822230220957885309060) (lf 1135014320561684532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311925) (lf 1080962874132398132) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449927751) (lf 9445615774628938547260) (lf 7449927751) (lf 7449927751)) (lf 3195149)) (node (node (lf 103914386186389) (lf 138547794247776) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 15972810803) (lf 581699) (lf 581699)) (lf 132507192090855) (lf 3178845)) (node (node (lf 1026919682362589316) (lf 6862963500321660567580) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 13893165199) (lf 7231817308207136849932) (lf 13893165199) (lf 13893165199)) (lf 16980549845) (lf 1080947480969371672)))) (node (node (node (node (lf 548899) (lf 963856091493089308) (lf 548899) (lf 548899)) (node (lf 3959808045) (lf 9298023790048298139676) (lf 3959808045) (lf 3959808045)) (node (lf 51132995510293) (lf 8117504218126684389388) (lf 51132995510293) (lf 51132995510293)) (lf 2056315)) (node (node (lf 1215997190170861574) (lf 878307491996762156) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 8191291202118238208026) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401)) (node (node (lf 10268893333) (lf 107215269396544) (lf 10268893333) (lf 10268893333)) (node (lf 103915996946589) (lf 9298185939426093072448) (lf 103915996946589) (lf 103915996946589)) (node (lf 925797) (lf 9445723872015111913552) (lf 925797) (lf 925797)) (lf 3326235)) (node (node (lf 52231030431759) (lf 1135033559263707238) (lf 52231030431759) (lf 52231030431759)) (node (lf 963883583311200390) (lf 5460875831733246869512) (lf 963883583311200390) (lf 963883583311200390)) (lf 8657969263) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 1144000076588236828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 8191237152325639897102) (lf 134704470204565) (lf 134704470204565)) (lf 68727732019293)) (node (node (lf 114358739894408) (lf 864786795295408174) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953526425) (lf 1080958476085887020) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530088654) (lf 122058944790596) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 70926621089889)) (node (node (lf 10404224882845128286226) (lf 1026937272601968724) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341883) (lf 1144050653250650208) (lf 8523341883) (lf 8523341883)) (lf 16846282987) (lf 3359035)) (node (node (lf 1302681) (lf 6862891440528599253016) (lf 1302681) (lf 1302681)) (node (lf 876611) (lf 114358336749576) (lf 876611) (lf 876611)) (lf 1007733) (lf 3539325))) (node (node (node (lf 1613957) (lf 1116979578335592478) (lf 1613957) (lf 1613957)) (node (lf 1466531) (lf 8486340030305348829214) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 129752305074196) (lf 14430150809) (lf 14430150809)) (lf 141304224719037)) (node (node (lf 99516071190675) (lf 954870335466537012) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548349) (lf 9150611976940543574062) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 129757136912476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171700928)) (node (node (lf 51129237069837) (lf 1135024763170685014) (lf 51129237069837) (lf 51129237069837)) (node (lf 1441187619047702584) (lf 12013748250) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104396091565) (lf 3195211)) (node (node (lf 12148121769) (lf 1116976278525444120) (lf 12148121769) (lf 12148121769)) (node (lf 5436465167) (lf 8707800026287440527368) (lf 5436465167) (lf 5436465167)) (lf 8389599349) (lf 810731505138958360))) (node (node (node (lf 2751668233) (lf 107213658783784) (lf 2751668233) (lf 2751668233)) (node (lf 516119) (lf 8855301938875533361192) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 8781650059574266019860) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634747966)) (node (node (lf 5838725143) (lf 954865384912748602) (lf 5838725143) (lf 5838725143)) (node (lf 33538661785629) (lf 864793389479493690) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846534) (lf 8191246189211708604484) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326221)) (node (node (lf 121508719730843) (lf 139646433230915) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 17180917811) (lf 1630403) (lf 1630403)) (lf 140203907735759) (lf 3342685)) (node (node (lf 3154452519) (lf 783712103512260636) (lf 3154452519) (lf 3154452519)) (node (lf 8781650092566125265038) (lf 9445426597056309575692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443416757) (lf 1135014318682636312)))) (node (node (node (node (lf 1335429) (lf 1026906486276390940) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370924) (lf 1026906483659112476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916693) (lf 9445723834631716569100) (lf 14295916693) (lf 14295916693)) (lf 8255266875)) (node (node (lf 11745222791) (lf 1026915282369413164) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 9371756731943835041836) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 9445723842328297963546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808625)) (node (node (lf 10268876937) (lf 1035935129564659776) (lf 10268876937) (lf 10268876937)) (node (lf 7084401006900703232156) (lf 9372026958916594040896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 827433) (lf 3162411)) (node (node (lf 10671579279) (lf 1117024658312331376) (lf 10671579279) (lf 10671579279)) (node (lf 5436399685) (lf 81372987424776) (lf 5436399685) (lf 5436399685)) (lf 7584194641) (lf 3375481))) (node (node (node (lf 1409392645) (lf 783713205909569566) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 756691605259616286) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672278) (lf 7231817312605183361044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 1026916381881040942) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 8855473077860397006892) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915261587614) (lf 114362497499206) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 116061638510497148122693696)) (node (node (lf 102814874558611) (lf 1117009265149542484) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 9298276037806919712880) (lf 12953575611) (lf 12953575611)) (lf 68727060930605) (lf 3522875)) (node (node (lf 12953297049) (lf 8855193843688383250456) (lf 12953297049) (lf 12953297049)) (node (lf 1794255) (lf 130851011411976) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 3441023))) (node (node (node (lf 4764852231) (lf 1144001176099864606) (lf 4764852231) (lf 4764852231)) (node (lf 11363464596172608782356) (lf 954849988864278558) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14363033752) (lf 8117414150532183326740) (lf 14363033752) (lf 14363033752)) (lf 139104664527069)) (node (node (lf 99516339658901) (lf 1026927929504596020) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311931) (lf 8412553066105004310580) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 130856782774366) (lf 15906676963) (lf 15906676963)) (lf 1157563659344281792)) (node (node (lf 51131384569877) (lf 125357412614240) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441222253865320504) (lf 13154803780) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1135039063399415980) (lf 3178833)) (node (node (lf 15369314437) (lf 7895918118056491204636) (lf 15369314437) (lf 15369314437)) (node (lf 7449862223) (lf 81373255860236) (lf 7449862223) (lf 7449862223)) (lf 8389566517) (lf 864774700667502616))) (node (node (node (lf 1171595) (lf 1035935127954047016) (lf 1171595) (lf 1171595)) (node (lf 1515687) (lf 8855401018067335692328) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 114359544709146) (lf 16846119067) (lf 16846119067)) (lf 141304358887647)) (node (node (lf 10671546503) (lf 1026922978950807610) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 8486457139288823463994) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870067985174806694) (lf 8781587035567761784900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293455)) (node (node (lf 12684861581) (lf 1080989264223535204) (lf 12684861581) (lf 12684861581)) (node (lf 6778691653) (lf 1112511166368432188) (lf 6778691653) (lf 6778691653)) (lf 140203773452463) (lf 3375457)) (node (node (lf 15503532199) (lf 8855247889082935050268) (lf 15503532199) (lf 15503532199)) (node (lf 16174948559) (lf 114358605185036) (lf 16174948559) (lf 16174948559)) (lf 974951) (lf 756690508633669660))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 8486340029205837201436) (lf 15503515783) (lf 15503515783)) (node (lf 14698586323) (lf 140746884644876) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 147337511018500) (lf 1134999474403246120) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466519) (lf 9371981909726180720680) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 140747824168986) (lf 68725987057693) (lf 68725987057693)) (lf 140203773386943)) (node (node (lf 31337759285257) (lf 1135014320964337722) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 9298276008120105762874) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121098343) (lf 8117504250012521594950) (lf 8121098343) (lf 8121098343)) (lf 3424537)) (node (node (lf 121508719730837) (lf 1135032463510175844) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 1112503470458011718) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372026984762365821102) (lf 3539297))) (node (node (node (lf 1597575) (lf 1080949679992627228) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 1144000075715575836) (lf 7315234829) (lf 7315234829)) (node (lf 16443482325) (lf 114358739402766) (lf 16443482325) (lf 16443482325)) (lf 17114816747)) (node (node (lf 1171593) (lf 1116987274916986924) (lf 1171593) (lf 1171593)) (node (lf 8120639529) (lf 7822284272944942678060) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 122058407919676) (lf 69825498701855) (lf 69825498701855)) (lf 70927023611969)) (node (node (lf 12416393353) (lf 1116999922857476160) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 9298276022413756923988) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7449976939) (lf 3391797)) (node (node (lf 12819095695) (lf 1144046259834699888) (lf 12819095695) (lf 12819095695)) (node (lf 581641) (lf 8191020976244990836744) (lf 581641) (lf 581641)) (lf 141303419363537) (lf 3539321))) (node (node (node (lf 1122437) (lf 954870333990141982) (lf 1122437) (lf 1122437)) (node (lf 1071961176664227982) (lf 6862972508620426952734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038151) (lf 9445426601454356086804) (lf 14967038151) (lf 14967038151)) (lf 141304224768221)) (node (node (lf 1220629) (lf 1135002772938129454) (lf 1220629) (lf 1220629)) (node (lf 138001528627387) (lf 9372062976718496792620) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010313297) (lf 140750776959046) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969537)) (node (node (lf 8043618171440365453450) (lf 1144030866671910996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 936847137911209992) (lf 12819325087) (lf 12819325087)) (lf 13429788191944845590572) (lf 3506497)) (node (node (lf 1859747) (lf 7822257240352062128152) (lf 1859747) (lf 1859747)) (node (lf 1925339) (lf 8117450172732132589576) (lf 1925339) (lf 1925339)) (lf 2023603) (lf 105562444947520))) (node (node (node (lf 10134610055) (lf 810740301231980584) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 1134993975838244894) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 8117504222524730900500) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131196)) (node (node (lf 7822230220957885309074) (lf 1116991672963498036) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723570860077) (lf 864790090944610356) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 7305793462074738245692) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 12684861595) (lf 131954482479200) (lf 12684861595) (lf 12684861595)) (node (lf 17248559289) (lf 16577708126) (lf 17248559289) (lf 17248559289)) (lf 110621361578709332567834702) (lf 3408215)) (node (node (lf 810742502202294404) (lf 8855193845887406506012) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 16040730831) (lf 9445399575458545303564) (lf 16040730831) (lf 16040730831)) (lf 16712114389) (lf 1026904287253135384)))) (node (node (node (node (lf 548871) (lf 878307490923020316) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 864776896805077020) (lf 11342766217) (lf 11342766217)) (node (lf 14698569875) (lf 7674737324360576057356) (lf 14698569875) (lf 14698569875)) (lf 16712114361)) (node (node (lf 774704907278172292) (lf 810742500255236140) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1368215) (lf 9150368781461153497132) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 7674728324857902694426) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881518900173848766)) (node (node (lf 10330428896601853558792) (lf 954870336271843392) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557073053) (lf 1135012667535917120) (lf 106115557073053) (lf 106115557073053)) (node (lf 8121016361) (lf 8191345275000580702288) (lf 8121016361) (lf 8121016361)) (lf 3195163)) (node (node (lf 17044242358287) (lf 1080990367493259366) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821735768159698950) (lf 7674476113383164837896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584211053) (lf 3309933))) (node (node (node (lf 1335443) (lf 1134992877333479452) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 9150620974244193681436) (lf 15906218125) (lf 15906218125)) (node (lf 16443416725) (lf 130851414065166) (lf 16443416725) (lf 16443416725)) (lf 16846119099)) (node (node (lf 14026907785) (lf 1144008872681259052) (lf 14026907785) (lf 14026907785)) (node (lf 12416622745) (lf 9298023798844391161900) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 108864805060676) (lf 140202699612375) (lf 140202699612375)) (lf 70926889525345)) (node (node (lf 50029859676187) (lf 1144021520621748288) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523358271) (lf 1135039055815114848) (lf 8523358271) (lf 8523358271)) (lf 15906726115) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 1144050657881211000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 663561) (lf 103363220307976) (lf 663561) (lf 663561)) (lf 1153054011731837136) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1026907585788018718) (lf 13221601413) (lf 13221601413)) (node (lf 483379) (lf 7822257243650597011486) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 114359142055956) (lf 118211661586583) (lf 118211661586583)) (lf 139105067049149)) (node (node (lf 46732801187861) (lf 864790093830291508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 8855301942174068244526) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 130855843250256) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 33537051025429) (lf 1080981567642140758) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 12013649934) (lf 17114325151) (lf 17114325151)) (lf 139104127639725) (lf 3342661)) (node (node (lf 12148121763) (lf 9297996766251510611992) (lf 12148121763) (lf 12148121763)) (node (lf 5436465223) (lf 8117459179931387346952) (lf 5436465223) (lf 5436465223)) (lf 1859763) (lf 878288798956634136))) (node (node (node (lf 13356032135) (lf 954855489308098600) (lf 13356032135) (lf 13356032135)) (node (lf 16443154581) (lf 8486313014205142695976) (lf 16443154581) (lf 16443154581)) (node (lf 14832853203) (lf 8707854076080038838292) (lf 14832853203) (lf 14832853203)) (lf 9445872510601273245884)) (node (node (lf 1237015) (lf 1144013270727770164) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 1135006070466150452) (lf 35738221912093) (lf 35738221912093)) (node (lf 108203214782563297027211302) (lf 8781541995173441486908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244301)) (node (node (lf 121506572230805) (lf 138546787385411) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 15973376110) (lf 680003) (lf 680003)) (lf 140203907735787) (lf 3195229)) (node (node (lf 1026919682631024772) (lf 7084324429206577840156) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 16040845519) (lf 7674539165976971395084) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 1116976279800709144)))) (node (node (node (node (lf 1106053) (lf 85771235885084) (lf 1106053) (lf 1106053)) (node (lf 7181131823) (lf 9371810766343270563868) (lf 7181131823) (lf 7181131823)) (node (lf 64327672045589) (lf 8191291194421656813580) (lf 64327672045589) (lf 64327672045589)) (lf 8523849851)) (node (node (lf 1216014782356905990) (lf 954857688331354156) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543157) (lf 810742497369554988) (lf 4362543157) (lf 4362543157)) (node (lf 138553297944788) (lf 8707800036183045177370) (lf 138553297944788) (lf 138553297944788)) (lf 70927023841393)) (node (node (lf 84122774184073) (lf 1026926277485690944) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100905971885) (lf 8855473088855513284672) (lf 139100905971885) (lf 139100905971885)) (node (lf 7584129065) (lf 8707863116264642429008) (lf 7584129065) (lf 7584129065)) (lf 3440925)) (node (node (lf 10551816850382935736334) (lf 1135033563021803622) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035941177349128326) (lf 78074452492296) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584211025) (lf 3391859))) (node (node (node (lf 1089541) (lf 1144021518205829148) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 9298275991627431346204) (lf 3154436111) (lf 3154436111)) (node (lf 9003002017000365523092) (lf 9445615749340171108366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926889492573)) (node (node (lf 1812111379) (lf 963865987097739310) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1116987273641721900) (lf 16711688377) (lf 16711688377)) (node (lf 1004422578034032798) (lf 129755526299716) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926621089857)) (node (node (lf 10404368998033204142098) (lf 1035944471856726100) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228243487) (lf 1144052852273938528) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 3391803)) (node (node (lf 12953313433) (lf 702645111196188696) (lf 12953313433) (lf 12953313433)) (node (lf 876635) (lf 120955406614536) (lf 876635) (lf 876635)) (lf 958515) (lf 3359103))) (node (node (node (lf 1006706695) (lf 1116999920575774750) (lf 1006706695) (lf 1006706695)) (node (lf 1466515) (lf 9150422816960100646942) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 130851816718356) (lf 16711868569) (lf 16711868569)) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 98965375418420) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026805) (lf 9150620984139798331438) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 130856648556636) (lf 1876069) (lf 1876069)) (lf 1157564759124410560)) (node (node (lf 51131384569883) (lf 1144031962425442390) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664705601592) (lf 1112511164086730778) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104127590573) (lf 3260747)) (node (node (lf 11611218053) (lf 1134990677303361560) (lf 11611218053) (lf 11611218053)) (node (lf 6375989319) (lf 9445669789237164769288) (lf 6375989319) (lf 6375989319)) (lf 8121131093) (lf 878300893584719896))) (node (node (node (lf 11342520455) (lf 1026913083346157608) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730989123072213014) (lf 8486457129393218813992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 103364428267546) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634616894)) (node (node (lf 10671562903) (lf 963872584167505978) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 8855301948771138011194) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720846502) (lf 9445624786226239815748) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162383)) (node (node (lf 10537312397) (lf 139651063988320) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 17181335680) (lf 1728707) (lf 1728707)) (lf 140203907735727) (lf 3162463)) (node (node (lf 6912598055) (lf 6862999529118679597084) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 103363488743436) (lf 1712209) (lf 1712209)) (lf 9298276040562678857908) (lf 1143997877564981272)))) (node (node (node (node (lf 1597573) (lf 1026927927893983260) (lf 1597573) (lf 1597573)) (node (lf 1342130966965354530) (lf 1035913683048071196) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 121510330785989) (lf 81373390077966) (lf 121510330785989) (lf 121510330785989)) (lf 17114833147)) (node (node (lf 11745353871) (lf 1035922481624170540) (lf 11745353871) (lf 11745353871)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 138553297895580) (lf 107764756545596) (lf 138553297895580) (lf 138553297895580)) (lf 70927023808609)) (node (node (lf 12416393365) (lf 1080969473014235200) (lf 12416393365) (lf 12416393365)) (node (lf 9298023808194401697964) (lf 9298276011418640646208) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 991345) (lf 3195179)) (node (node (lf 12819095707) (lf 1117024662070427760) (lf 12819095707) (lf 12819095707)) (node (lf 581701) (lf 7231790284410349322248) (lf 581701) (lf 581701)) (lf 70926084186193) (lf 3408249))) (node (node (node (lf 4630618117) (lf 810734803673841694) (lf 4630618117) (lf 4630618117)) (node (lf 104465350049934) (lf 6641602572536254922782) (lf 104465350049934) (lf 104465350049934)) (node (lf 12618104422856248573974) (lf 7674539170375017906196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68726792364093)) (node (node (lf 10403111059) (lf 1035923581135798318) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 9150666019036560490540) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371950412022486253726) (lf 120959567364166) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002361)) (node (node (lf 120409073868947) (lf 1117009268907638868) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 9372063014101892137072) (lf 12953575599) (lf 12953575599)) (lf 68726792429613) (lf 3350935)) (node (node (lf 1581213) (lf 9297933715856727310360) (lf 1581213) (lf 1581213)) (node (lf 1925327) (lf 140746616209416) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 3309953))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 11363716799950966136882) (lf 963857188119035934) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 136353804877976) (lf 7305793440084505690132) (lf 136353804877976) (lf 136353804877976)) (lf 139104664527037)) (node (node (lf 99516071190661) (lf 1035926879670681652) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504365) (lf 8486340042399976734772) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789637) (lf 140752387571806) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 51131384569869) (lf 126453166162016) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575613) (lf 16577495108) (lf 12953575613) (lf 12953575613)) (lf 1135037413930598572) (lf 3211601)) (node (node (lf 12148121733) (lf 711654509474201628) (lf 12148121733) (lf 12148121733)) (node (lf 6375989263) (lf 6936642381429482881036) (lf 6375989263) (lf 6375989263)) (lf 7852564533) (lf 954846693215076376))) (node (node (node (lf 1269899) (lf 1080956278874701864) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 1035920280117837864) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 120956614574106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 1035930178205564986) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187757) (lf 1080966172667281466) (lf 106115557187757) (lf 106115557187757)) (node (lf 7584145509) (lf 9445669822222513602628) (lf 7584145509) (lf 7584145509)) (lf 3326223)) (node (node (lf 14832345229) (lf 1080989267981631588) (lf 14832345229) (lf 14832345229)) (node (lf 11953940565910645915652) (lf 1112497972765573188) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203773255855) (lf 3408225)) (node (node (lf 11745419427) (lf 9150395794262824747036) (lf 11745419427) (lf 11745419427)) (node (lf 16107839694) (lf 120955675049996) (lf 16107839694) (lf 16107839694)) (lf 974935) (lf 774704907143184412))))) (node (node (node (node (node (lf 548869) (lf 878300893853155356) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 8855274910680699322396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 8117414146134136815628) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 147337511141389) (lf 1135014319756378152) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564839) (lf 9150666016837537234984) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 7231970438291049119770) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106334)) (node (node (lf 10330428896601853558792) (lf 1144016569262653498) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557138605) (lf 954868680561950784) (lf 106115557138605) (lf 106115557138605)) (node (lf 925799) (lf 8707800060372300988486) (lf 925799) (lf 925799)) (lf 3490073)) (node (node (lf 121508719730829) (lf 1144039659006836836) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276495052932) (lf 1062963873282097232) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9372026984762097385646) (lf 3359079))) (node (node (node (lf 1204363) (lf 1080971123422527516) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 8486529180390187106332) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832803989) (lf 120955809267726) (lf 14832803989) (lf 14832803989)) (lf 17114816731)) (node (node (lf 14026924169) (lf 1116999921515298860) (lf 14026924169) (lf 14026924169)) (node (lf 8120639513) (lf 864785692898099244) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938719) (lf 129754989428796) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590897)) (node (node (lf 1253513) (lf 1135012668542779456) (lf 1253513) (lf 1253513)) (node (lf 4362592315) (lf 8855473100950141190230) (lf 4362592315) (lf 4362592315)) (lf 893035) (lf 3424565)) (node (node (lf 14966579343) (lf 1135043454868357240) (lf 14966579343) (lf 14966579343)) (node (lf 663621) (lf 84671522357256) (lf 663621) (lf 663621)) (lf 141303419347153) (lf 3187075))) (node (node (node (lf 13221568645) (lf 963857191004717086) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 783713203023888414) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038103) (lf 103364025614356) (lf 14967038103) (lf 14967038103)) (lf 141304224768189)) (node (node (lf 29139004497941) (lf 1135014320159031342) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 9372080991117006307372) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922204) (lf 120960238452816) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358904001)) (node (node (lf 8043618172539877081226) (lf 117657073090646) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 12013633548) (lf 17114325179) (lf 17114325179)) (lf 13429788193594314358828) (lf 3522881)) (node (node (lf 11611218083) (lf 837753100017549336) (lf 11611218083) (lf 11611218083)) (node (lf 1794187) (lf 8191237149027105013768) (lf 1794187) (lf 1794187)) (lf 2056419) (lf 702645114081869848))) (node (node (node (lf 11208351879) (lf 837761898996252712) (lf 11208351879) (lf 11208351879)) (node (lf 12416622741) (lf 8486276985408123666472) (lf 12416622741) (lf 12416622741)) (node (lf 6241869851) (lf 8191291198819703324692) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345000124)) (node (node (lf 7822230218758660702340) (lf 1116999922052169780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221977645) (lf 8855301945472603127860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820260036) (lf 8117450201319434911804) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3383707)) (node (node (lf 14832345243) (lf 136348770959456) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231151800) (lf 15839158380) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110620845065368920025317422) (lf 3490135)) (node (node (lf 1026919682631073954) (lf 9150341751067296202780) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 14966972615) (lf 84671790792716) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 1035911486507892760)))) (node (node (node (node (lf 286739) (lf 954848892238331932) (lf 286739) (lf 286739)) (node (lf 12416524425) (lf 8855301932278463594524) (lf 12416524425) (lf 12416524425)) (node (lf 8043744303020015894674) (lf 8191246158425383026700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018041)) (node (node (lf 1171471) (lf 837764098019508268) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 6862999537914772619308) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 8117450182627737239578) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9408965512754617893054)) (node (node (lf 1261038683667218440) (lf 963875882702389312) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472877) (lf 1144019866924875840) (lf 139101174472877) (lf 139101174472877)) (node (lf 843817) (lf 8707854109065387671632) (lf 843817) (lf 843817)) (lf 3277083)) (node (node (lf 34636696870927) (lf 1117019160754192486) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023044231) (lf 8117197971152999383048) (lf 127008023044231) (lf 127008023044231)) (lf 70926084202605) (lf 3211631))) (node (node (node (lf 1597587) (lf 1134992876326379548) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 9150666010240467468316) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206597) (lf 140747018862606) (lf 134705007206597) (lf 134705007206597)) (lf 9372081034554964132026)) (node (node (lf 1712269) (lf 810743599766863918) (lf 1712269) (lf 1712269)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 114362363281476) (lf 140202699579599) (lf 140202699579599)) (lf 70926889525313)) (node (node (lf 50031738724379) (lf 116557561462868) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1144046255204073568) (lf 4228341807) (lf 4228341807)) (lf 16846266603) (lf 3424567)) (node (node (lf 1302685) (lf 1144052853146370172) (lf 1302685) (lf 1302685)) (node (lf 745551) (lf 107761266884616) (lf 745551) (lf 745551)) (lf 140753663541456) (lf 3416479))) (node (node (node (lf 1220741) (lf 1035914785042776094) (lf 1220741) (lf 1220741)) (node (lf 1482931) (lf 837756398552432670) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 120956211920916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085)) (node (node (lf 83418980732527781374738436) (lf 878307492533633076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450842) (lf 1080959575597514798) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 140751448047696) (lf 15772475619) (lf 15772475619)) (lf 141303956250817)) (node (node (lf 51129237069845) (lf 1117010364661170262) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371810785588751483038) (lf 9933086740) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091621) (lf 3162439)) (node (node (lf 15369347235) (lf 864774697781821464) (lf 15369347235) (lf 15369347235)) (node (lf 6376005711) (lf 8117504215927661133832) (lf 6376005711) (lf 6376005711)) (lf 9224480056518695862450) (lf 756688309610414104))) (node (node (node (lf 7305658333200028598407) (lf 963862688562855976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 8855247895680004816936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 8781641052375011262484) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 2080579607) (lf 1144021519816441908) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311917) (lf 1144013269855109172) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143526599) (lf 7674737355146901635140) (lf 131407143526599) (lf 131407143526599)) (lf 3260685)) (node (node (lf 103914386186381) (lf 138551552344160) (lf 103914386186381) (lf 103914386186381)) (node (lf 811075) (lf 15972884590) (lf 811075) (lf 811075)) (lf 140203907735783) (lf 3277149)) (node (node (lf 1026919682631073924) (lf 8855211860285916020764) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 14966972559) (lf 8117261023746805940236) (lf 14966972559) (lf 14966972559)) (lf 16443547861) (lf 1116999920173121560)))) (node (node (node (node (lf 1138821) (lf 85768349966364) (lf 1138821) (lf 1138821)) (node (lf 1342104577880981538) (lf 963856088607408156) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832804051) (lf 9445669791436188024844) (lf 14832804051) (lf 14832804051)) (lf 8389615675)) (node (node (lf 1216014783430647814) (lf 94567328907308) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639465) (lf 8855247897879028072492) (lf 3825639465) (lf 3825639465)) (node (lf 121510666338460) (lf 9445669799132769419290) (lf 121510666338460) (lf 121510666338460)) (lf 70927023841377)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 139100905971869) (lf 9150666030031676768320) (lf 139100905971869) (lf 139100905971869)) (node (lf 991333) (lf 8781650092559614853200) (lf 991333) (lf 991333)) (lf 3440927)) (node (node (lf 10551960982613777399830) (lf 1144040758518464614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 7305550239107557474312) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926084202577) (lf 3539315))) (node (node (node (lf 872488965) (lf 756691608145297438) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 9372062967922403770396) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 84672327663636) (lf 1761367) (lf 1761367)) (lf 70926889492541)) (node (node (lf 10134659219) (lf 95666840535086) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 1135001672419639340) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088606) (lf 130855037943876) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 1035944475614822484) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341871) (lf 9150666050922397696102) (lf 8523341871) (lf 8523341871)) (lf 68727060930667) (lf 3440955)) (node (node (lf 1581215) (lf 711652310450946072) (lf 1581215) (lf 1581215)) (node (lf 1486246157188972610) (lf 122054918258696) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 1543626759) (lf 1134993976845107230) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 140747421515796) (lf 16711852185) (lf 16711852185)) (lf 141304224653501)) (node (node (lf 117108525670547) (lf 107214464090164) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026797) (lf 7084387492795500675124) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 140752253354076) (lf 7315693637) (lf 7315693637)) (lf 1157564759124345024)) (node (node (lf 33537050976269) (lf 1144031966183538774) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 12617932860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1135039063399416036) (lf 3293515)) (node (node (lf 15369347241) (lf 8855473066865280729112) (lf 15369347241) (lf 15369347241)) (node (lf 7449731143) (lf 78074720927756) (lf 7449731143) (lf 7449731143)) (lf 8121131061) (lf 837753102903230488))) (node (node (node (lf 756688309476966532) (lf 1026927928699289640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515699) (lf 8855392010868080934952) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 107762474844186) (lf 14967070875) (lf 14967070875)) (lf 141304358985967)) (node (node (lf 10671546515) (lf 102263910301754) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 9298023806540972556346) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108012517094375590) (lf 8117504248913009967172) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211535)) (node (node (lf 12684861589) (lf 1035953267949748324) (lf 12684861589) (lf 12684861589)) (node (lf 1859779) (lf 17180917879) (lf 1859779) (lf 1859779)) (lf 140203773485231) (lf 3211615)) (node (node (lf 11745435815) (lf 7084360458003596869660) (lf 11745435815) (lf 11745435815)) (node (lf 7584096337) (lf 107761535320076) (lf 7584096337) (lf 7584096337)) (lf 991351) (lf 711654512359882780)))) (node (node (node (node (lf 1138823) (lf 1035913685531148316) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 1080949679992864796) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 103363622961166) (lf 121510330785941) (lf 121510330785941)) (lf 16980599019)) (node (node (lf 7600842271574514024582) (lf 1035935128222482476) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543129) (lf 837764095133827116) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 108864268189756) (lf 1826911) (lf 1826911)) (lf 70927023808577)) (node (node (lf 1253525) (lf 1080969471201927232) (lf 1253525) (lf 1253525)) (node (lf 9298023808194401697948) (lf 9372062987713613070400) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121098281) (lf 3309867)) (node (node (lf 14966579355) (lf 1135039056821846128) (lf 14966579355) (lf 14966579355)) (node (lf 4765294601) (lf 7305577260705321746440) (lf 4765294601) (lf 4765294601)) (lf 8657969233) (lf 3424633))) (node (node (node (lf 4630683653) (lf 837756401438113822) (lf 4630683653) (lf 4630683653)) (node (lf 130854635823270) (lf 7084324430306089467934) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967038163) (lf 8117261028144852451348) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658419772)) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 9298239971626505338924) (lf 4094124059) (lf 4094124059)) (node (lf 53332690051153) (lf 122059079008326) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002353)) (node (node (lf 6862900449933387776138) (lf 1135023663659057236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 9372081028500401651824) (lf 12953575583) (lf 12953575583)) (lf 13429788193594314408036) (lf 3375425)) (node (node (lf 1581209) (lf 8855220865286147522584) (lf 1581209) (lf 1581209)) (node (lf 1695883) (lf 8117414143935113560072) (lf 1695883) (lf 1695883)) (lf 2007219) (lf 83572212391960))) (node (node (node (lf 10134560903) (lf 774711504212951080) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 1026907583170740254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16644751512) (lf 7674728321559367811092) (lf 16644751512) (lf 16644751512)) (lf 139104664395965)) (node (node (lf 117110136348821) (lf 1035935128759353396) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 8855274923874838855732) (lf 33539064504349) (lf 33539064504349)) (node (lf 134706081079493) (lf 130857722298476) (lf 134706081079493) (lf 134706081079493)) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 126456924258400) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559295) (lf 13289021510) (lf 17248559295) (lf 17248559295)) (lf 1135039063399366828) (lf 3293521)) (node (node (lf 15369412781) (lf 9371657643955939688476) (lf 15369412781) (lf 15369412781)) (node (lf 7449731087) (lf 7231790286609372577804) (lf 7449731087) (lf 7449731087)) (lf 7852433461) (lf 963853892469833752))) (node (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 1080956277062631464) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525)) (lf 141304358756543)) (node (node (lf 14429642887) (lf 1116994971498381370) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472891) (lf 1116994970223116346) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121016421) (lf 8191345268403510935620) (lf 8121016421) (lf 8121016421)) (lf 3227925)) (node (node (lf 14832607389) (lf 1117018061242564708) (lf 14832607389) (lf 14832607389)) (node (lf 125358554259650) (lf 936856486645727300) (lf 125358554259650) (lf 125358554259650)) (lf 9372026984762366017742) (lf 3440993)) (node (node (lf 15503515811) (lf 9297969746852769595420) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 122055186694156) (lf 1728595) (lf 1728595)) (lf 2040055) (lf 878296495806578716))))))
set_option maxRecDepth 524288 in
private def p25756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21443fa886510ce2574352899690cf133427b48658a36261c352895890a314844c584f7099a146c4bd47f584f609e413b8297049601f43f4895d0d62043c4c987010c3a1b9c16886890e5a23f42ba8327117a07cc13a47e98ade13e23edc7db1ae21f8435c86a50fd21fd430e86890ade143c3f348418e821f7e3d787248fa718a434547318dce1cb413a42938bfe2194308829305760ad413c80ed003e005c03b873108a2243c4a386b10d721a944a9894d12aa1874344856f0a1e252a398c5ff0c220abc15d827d04f201f403d802b004e005c073845b07021f4c46a892f0fc2032c0778073173a1cc442447d38bfe184415d845b055e0ad413e827900fa01ec3ef8841119a1f4c35280ef11da35e441e4841802e00ac1c080270bfe184415782bb01ce0ad413e827900fa01ec428890b0fb6032c077807310de2102398c7310359214600b802b0702009c2ff8611055e0aec073827d04f201f403d86b90d4a219c0778851108635e44a148678a1e219a3c3c7b70f0d214603e807b01de032c428885b00e621be0d68b9d0e63111439848518c3a1a2434584b110a2143c2b7884e8fbf009c00b80e7078e01f403d8d71092a03bc436886f01961f7c49388570d4a06b425889ae8fbf12043ef486f927e1ac4485486d91d21ac446648658052179c00b88378bc607aa3efc07317451006014801f0d121a2c2ba856f088e35fa149c0ed05260ad415d88370802114448787df10ca01cc19382d51b22043a200c0ed106e0aec15a829304f209dc03e84010fba242c49780730d621a9449f8943021e187438282d10dc223cc3a1832705aa0d4a41bc2af05760ad4149827904ee17fc03e87d3119a235403986b90d621a9447088e911da043c30e870105a21a2437388cb0aea15bc396824d064e22bc46e81f30ecb17ec13a4401804e005c15782bb01ce10042fd886701962d3a371c7250dbe1c0c0854401856a09ec13c80ed00f61d94371890f10ca10040f988b5048e15c42bd894d0d462552371c0ed0eca005c157860d056a00ac01483810dc6148428d891d122a13343b3c4e70aa20792371c017003e0aec03b80ed0eca143c43380cb0bbe009c15780e7052609f413d82790bfe0efc03e807b005621b42e384f709ea35440d687670d721ac4371861d0ade267a3b3c76710911b8e35886a50dc6188c4d747658a1e009c00b82af0576039c13e827900fa01ec3b281ad106d21b613c827700fa0b44076850f10ce032c2ef829304f601ec43686e312e223dc351840112c207cc45b8571048d1b8e12586a5120e042c16a870704be1b8c394486d84f209dc00b82af0c1a17fc014868b087e173c26681ea90cf0aec15a82790bfe1f6c3f387e11ae21ae435287e90fea18742b7868890cb09e413b807d11ea0b44314862312aa1a644a94837803e005c3f3884f019601dc3b3c07317251d960138017055e0aec073802b003e143c3f3894b0196111403b838100e62e74398c39d173d10062ef824b05260c9c16a82750e5a1b9c391825c81db01f444085ff1b1a21f443880ed10d235cc35285e11112184430e827704f20a4c15d82af0d161a2416887cf10ca127c2ba856f10ce092c4318879064e17ec0fa840110de1144258886d106e032c077810b087b09d46998700880317ec07882750e621b8c3b3838b087903b64388d8d10fa17fc03e8029003e0ad430885b90b7e17442f185e10bca179c43a888510da219434b824b11120d04345868905a2127c2ba856f10ce21e410386170bf6132c14880ed088e21bc2008765087536461a98d8f8e0a1e843a14d8d90e217fc35c86ad10d2221415a8d8b8bc21842464c8c9115a084c4834d898b960a426c3c027003e111c0d18100974b18742e74b99878e0efc0da84b4972701f403d8b93174a06445cc4d85824e01da6c1c3c7077e06cc22a84b49b03248c35c89669aff081c1484d7d8dc61c1a6bdc9a71abe23fa6bcc4b1035935de4b383c7077e248c6a286b10c0235da690c2511a4135de4d3861d0d0e1a241a684b49aeb094430086290b9d35ce44288690d6221c26b8c7e10fe21ac43ed4d6f996a18d46584d6d824601da6b5c9a713561a644914d218c5234826b4c029002e07a26b3c07b00f2049c0594d65844a149c2a147638f6e1d8a121c61d0d11090612082870485358e0e182069ac311c40a0466d8cda16e43344d5f84a2188c1674d5d84a20b2a6adc5eb0cd51346194835b04ea34cc39f41ff8c0607fc26884f49a6334c43a84d59961e2cbc35a8b3296772c5c59d86991679355e0bc8431092d35562f784e69aa70adc1084d51888a0e4a6a7c2b10422353614383669a9701341c14d498f421cba6a3c373072935164d589670d4a248a44ec89d0a1a217a38dc7a70e35350e26b85409a831bbc3b7c7910edd34fe20285ce8dbb1b7438f4d3d8a560f2a69dc11b01c134e623985ce8e3b1ea438e4d279a4e1c723cac47707951d962db87650f5e1e523a7c7a70e9d34de29385409a6b09d43918d338f6e1cb2698c7a70dd134be02d80969a5b1ba437ac7a70de9045e08b82909a571e9c3854d298e1a349e3d486f69a4b1e343bc86f084e709c413983568f0312042ec86408e8b347426487450f061e0221dc4010875348e30181fb052134861a382d09a3f0fc404f4d1d86560d6a68dc1fb09e907560e381d50065) (q (ReplayFast.packedGroup 6 0x23dc15288b5049a212407783311746244416b820a97470f1c0de849690db1acc35b886d0c3a06f4495486d843e00a400b886d037a24744a6c54f03d121b633285ed0ecf087c014801703c91c0e0768427084610944a6817f0e0619345d181c1187221b435986b710d224744958601069a1a242b7876690db03b461c8871122225c435a8601069a2584344856f10d930e634e869f12212e8e014801706160c3c0f24b4f8aea09024a6c029002e253410f8b4f128607925c9c07d10f3094443c4b7b8c3a19925a7c07d04ae124c6af8b4f0d661a7435b892b10d2247430e86650a9e146448a4b4f80fa01e4488881511ee0b5c6238c7502962fd24a6c079129a225c5a7825716ab244435a895512c12d3e03c8029002e250c11881eb132e15444b586a712c125361e386b30d521a740d88943129a052424c8029002e262c30e866503ca265e01480170aaa07aa4c5c079134625544564943849e0aa413741b1928606c24a6c079129a124c41187fd12ab154c118494d80f200a400b88a9133e08c44a5c55103d5250e359869d0d6e24ac448891d0c3a154c33248e186160c5445ec8910d6e225a436c50d12b91d9e28689188e4b084c4594703878e126412b86df0612040a36fc8710d5222121a9c8d50d5223a212dc7df0f39095e0d8896b0d5624420d8c6a90d6e249a081c51f0a1a146408186a912b225841a9895c8207267c4c18353132503b607682570206239412d87670372259c3f681b1019624ec24986de8363259c0d886df934e1ac40de892283631fb414b824b092624ec22e85df0362214c077810b0e061b7c39282608ecf096c1e38103092e1094211825701da1484287851b1336263c4bf8353899a0d4a3b2c21311810d4e01480170ecd096e12b80ed0056005c4b3825b024e047c1a9845307021d9443686e1133606fc6c0486d934e1ac449181bb11c222f2370c5e90a9e139c2e3866286a7096c12b80ed037e36046a28d7710da266a12dc25701da040c12d882906a611740de8967124636046a28d770d62266c2b789a7131e18742f586630a9e140c4bf435384ae03b4081825b10521fb44b388e500fa01e401380170362214c0778943037a248c358832b134e18741a981890cce10b40734353852e0b4c1a987430dc21c14039810e928706f46a241b18362252a12dc7ed11ca0a5c0a480c71286096c39286df0e06042c07880ef129e214c0db894b9a8a22d61a688b484b70b4c14b824b04b5250e41488e500fa250c17b82df1af5250e41488e500fa01e401380170fda03840638bdd121f30e40a98c5a84170d4c39f87430dce1b84396870504ea082c087490b8bda199a46ec6e50e8d22be08f80e28547052c60c410384ae0a8c08187ed024e095c07682a302061fb4457811f055a005c0158381049e00a40dc88e10bda09bc18a88dd03d12386414801700560e0449d83c700fa01e44d3849b090e0eac6478c0b02963182457c2ad049e146c4bf85f1115e09bc4708309062e248c47ac9a711db1ac44b348e1802e00ac1c0851b12fe22f446ec5210a1e266c4c7854f119b133427348bd905224ec1e3807d00f2269c24d848717562e3c0a58ba2915f005c01583811276146c4bf85f1078e036c41485210a1e266c4c784cd09ce077c135854f114a269c24d82f9090e2efa081c10308c122266c7810e91031e84382487986760b2a3b2c51b12fd0a8e2f9824f04ae03b44b38879129e181420182a31246351435889a70c3a173c287851b131e13344bf42a381da095c43c894f08a61fb415180730c0a22044cd89670be6093c15488af134e1a5c4d58341080218a447f88b510a603bc08787010dce1cb43b2868d0ade15d44c788c10bf622223b2c62911fe22d44298331049a171c3028445088e1a042798291131e07c43b248b580fa01ec07e8d78915f0aa42f9824f0052005c457487984ae22044cd8967049e0f1c1df807d086e21e414585c10c020b4425989ab1a8a23fc34b84a1134e2d5418582bf16f522064b385f3049e1ab43508d81134e26ac154830b0c3a09bc213866690f3095c4b385f3049e03b4014801710f20aa444089ab0d2e269c457c30b04de109c336854f0aa607a2440c5fd0be601ec1a088810fda03c445786890c5223fc44482411181222612682a30552093c0f9832f04ea1cb43738701111209bc062810a915f0d042ba88c1115e0c1c17d88a5042623fa457c2a906cd22261838213114922061a08437173221b43464879886e35146bb886d8ade143c4c74293835e20a212bc0ed077e00ac00f85ff052610dc12b87db10da17941c9861111aa09ec15a850f119a237435c86a509f223842b788ec90db1f6c12b82930bfe03b446a88790bc6184415a88cd10da1ae435288e111da153c30e866310ca199243cc7db11aa10dc0158027078e103c2ff83c90052236443c861104ee09e415a88cd10da1ae435288e111da18742e786890ade134a43cc5ff0b72178443688e90d5a1a5c47088ed06821a242b7850311b920de2ff85e310ce09ec30847db8bfe179c157861084af00a412b80170bfe1f6c41b861090df032c0854865878e05fc24b48518fbe1c0a3fac27b04f21a242e384f48fb70aec15a827b04f20a4c2fe84370bfe03b41df802b003e0e4c3ed80f10a1e1fd448c88670a3624523fac073077e007c015839304f6) (ReplayFast.packedGroup 6 0x2394159860112ce03b41e383bf00fa20a44aa81c1056e049c1088283050e0b4434588c9096a114c24b8b5512751d96076891103620bfc1878311061623fc4528765037e23944148027002e1fb407080c7036e25824b8c1f7047925864d58967078e0efc03e84b910a612940958c408ecb244403d82470ec9255601380171129225e1e388969297117c22c81230869225e20b8496848f0d2c2ba81f7048d06c60d887db01da06c412782ab0bda09bc1e388970c3a252c33348c991fe23c435b88f6912f06c4076824f055617b40e9826f00fa357c1598367023e0cfc19e889701be1182450c5c90ccd225e1df83c7097223244aa88a10d3a225a4aac8ff0d3a23da450c07d114a259c429882905c622824a5c427123b05e424b41b181da06c4488c5ff0572362a456c34b0b0506c607681b1113a0ac448888ad12ce1a8443489aa915b03b40d8889d056222b2488c0ed03622274158899b115b21a44a6489d913a25844cd86b7123922766c0889d0d66244244ec6b50d6e25822e5c28704f20842105c07912a906c62e5861d03620f1c0148017113a125c333866d0bd2082a44ec1b10dbf06e423045cb836203b415985cb037611822e5c2b300fa357c1e38497115a227433642b3856635120d8c029002e17ac0d884930cce19b42e0861d12961b7c2e5494d97461acc34e89a29297253407645cb8052005c4b389ab0d42172c4cd41b18bd601f46af80ed0052005c0d8894b0c3a19944b885cb133621c46c049718c0225324a5c0ed129635144a9c5ff129b0ae4308494b81da0ac445688bd8bfe1842456c2b1078e0efc03e896711fe239441489ab05be0d9c19f885309722286252812b1915225608f80e0836317ac0d886670cda187444e41b181da17ac0d882b100fa357c03c88950c3a192445088f706ce08c419e88978e06225a450c2b100f21a741b38231067a232244ac5eb0362199444a889d8052005c36fc6df0d661a742e589a28dbf00a400b89710d361b7a44ac0ed10e30ac4434c34106cd06c6159861d0cca00a400b81b112221ad436fc9610b97153c105c55303d906c601480170d661adc0d8891d043e040e2a781ec81db040c076820b056618742e5887112221ad44b086010a1a14644ae894d12b1172e07686b70416040c15986b3123a18744344401832e09d46a48716856730e46bf420b837e082a103c15b17dd040e10580ed04ae1b7c6478d79056618041a085cb023206d420082070522093c081420781da323c6bc820b04ae0d040da8b4f0c020f1c1df8029003e081c699868d0d1212d42e3844509e5172e1a08601056604644488b990d161a342e58d3305212246015801708a60e02446c8150d5220b2200c601078e0efc2dc85bf0d16100425a472b868e19a2372c6e50e55097e125825e910b180430e868690fb093c18582a90bda09ba436c0710165217e3018866908f01dc05947678ece1aac353891c8ecf267c35a89268cd301f4303c2510c520b421a9c0f101de211a124c079046200a400b894a841703b403c8029002e082c3b3824910e21f8444b82a50c0e251c3348257191e0d045a788b703e60d4c11883670aa20aa40f5435392d6174c12b85f705a60c1c18682fd06a6205447b824b018e0cbc69a825e8cd3225c3038029002e187442f89110d6a25842a986690cc6238445e485f861e19b433385ed132d181e6bc89710d3630e4303896084931d9c10580ed0d661aa434e889110be09246b988ad061e262a42fc88510be21f4303c30f0aa619b2124c891068203b435487670bee01f415286071152323c3f88b4f118a07cc3fe80730492043c38086e70e5a09d4197890304a20bf4165424980fa0924125824d06a6240c18382ca8ffb03c40778953116a215a303c89101da1acc3b3820b0052005c30e860711420c3c33686670aaa17b40f5460791220d04300861d0d121d9c10580ed0c0e15bc3fe845d0bd6199c187889c8ffb22441a086010c3a1a242b78767041603b403d8079003e005c45a886d0ffa17ac33180770b4602ca436c3410c02093c15484008ffb009c00b80e70ffa19b42a9889c8ffb01f443682ff061e22543fe888f107222345aac0cd090604ac61f489181da1adc34e86b30ece082c30382571122247449585530c3a19a433183190bd6117445a81c08ecf03b43b38c3916aa35fe49586b712e12d56076876716aa148c4384d7b8e8635c63d0879e96ab03b412b861d0d661adc48e886990d218042868519123224544a6c56f099a13d414386888ecf082c076894d16aa35e43b382fb1ae1251e07880ef128e22d44244d799ae625c4349896a9ae71aa434e89ae9ae3323c6b886a912062d3c10988c4969f01ec5a74d7180f623dc1098b4f116d34ce014801f0ade15d41034c8f991e2584354899e991f1a9c359896a96ab03b4105894d043e00a400b830b03c9253610f8b550d661aa434e8c8f0052005c4a6834106ce0aa40f2494d843e00a400b89af129a19b2647c3c91346267c336861d0ab2316e2f486669747258434d897096ab2e4c47b876705520d9c19e8703842622da105c0ed0e060f1c24a8497041621b40de807917462d5444b4ba38052005c0d885ed117b17a40f5486d86220c6445e420b81da181c381845d078e125c10581bd1871082e03e83c7092a21946af84970bee21b443887e112e2))) (q (q (ReplayFast.packedGroup 6 0x333c05983f700ee06e441147dd869608f2268c29f09a11d1603c8c050056005c3ee8ccf074e32e41c0842b0e8a00ec62b474580fa321403c8c050056005c3a247dd80fa321403c8c050056005c0588bbd006e0eac65c874587021f7421187448fbb108c2158cd718ae119c05a80830f6704d469586e88e9b109c24b40938de61cf43a6405780fa321403c8c05002e009c02b81490296054c62b8cd70366109c0714057831601ec6178b7716e606dc0d781b30f8e202c14f87dd0f521bdc02b83df07a6338c66780930f66200445a82351026016607884d080af025404c805900ae13423f3c079180a0f1c01e803b1972355c62b47dd80fa321403c8c05078e1bac3868083000600f401d81351972315c2338d5719ad024e0d981af031601ec00b801f04660d2411e81f7012601dc5de409380f630bc03e8c8500f2301400b8027006e015404986f70f521bac0418151029632ac62b87cf84d603823d9c079180a0f240158017077e16142c585a319c2089429380870de21de43c68d430a8232e426a83828f3f08541db477582fe12623a2c15319ad1c0e3ba87a70eb50d4e6968094865301e403d81b90fa222dc08784c900e20a4e1fa80b2848f091c076807d00f630bc6428329035e0d4c0c6829310ad0d4e12380ed065206bc0dc807d190a01ec6178b4f00f20d4c45b88630fa220ec14e8d1d03221d0c3a287a107ea1c140598071021d0d4e12380ed065206e45bb807b185e2dcc11a835309a20a7c3e7432980fa091c0768c8500f230145a783c70932335c0a987fb06a62002149c24701da01f4642807b185e2d3c138818d052620ec19488b70fce03c43e84353853a091c0768b7700fa321403d8c2f16e607cc268818d05261ff442b81b30fe10a4e12380ed00f630bc03e8c85031a1cac19487dd128e03c43f3883f05b60a4a194c3c7037206cc24c87f70e062122149c24701da084c30b8cab00f630bc03e8c85031a1cac5a7832906b61d1c3a487b30e861e843cf8b7706a21f744a380f10f021f9c0e08353108620e41898451107a0a4c2ed86088fcf0f1c0d788b509321c0c40947dd878e1f2c3f081af0f8e1264381c48519ad0e563a387490f65091e3f3802b048e180415c86110bca005c2f183870fb6007c1df80270e06359c2d780e70ade0e543ee87ed06f61f9446c80cb074e31a23f6ccfd074233d23eec9330a0224d2381c2470c020ae430885e50bc61f9c0158017070e16e42e887db0e560f1c03c8029003e0efc01383f50162125410881ed050e07ec3458689072a127c6c185a301ce08c416987ed125e23cc3ee88d10992093414f87028e4f1e8439347ed8fda0dec67a83a517911fb64ac89830fca236424080cb18e11f9e12387e70c020ae430885e3016208440fd888f12ba14044ac47e7848e180415c86110bc617942e887db0e5601ec03c8d67016616bc038856f0fce219416d88668fcf1f9c3f6888f8d62260c280899290cb23ec28088fc8fcf1f9c28087e48fdb0a7c4a3810f0e0e1e0c394892f11aa1fa6065825e848f1cac3f488ff134e0b6c47682468e671edc399424780f630bc03d824711821cac194829380fa01e403d8237180a32141ac8ce30e8615bc3d0870510ca359c05987ed00e20a7c087811101de052c149885290cb00ac00f83bf01620e545de83a519891fa615085f70e5601ec12383290fd22194481886706ae1d0c3d0879f0c12145c2eb898303b223a2433c2d505ae23a40e988a890cb0a842fb85d30c121e7c3d0874306ae0b6c17582ef1196074c4474329864e0ca445847e986a2095a3bec34904791d960a98c3a860301f41808d5e8dc707ec27b4669804e005c45742b7818e06c6371825e820703b408181b1122222720d8c10301da0ac40d885e9117a0adc4cd866912990ade07682b1036217a445e81030cd2253415b466987920efc03d802b003e180430e83410d16090c4b8858303f6354443341b183620c3c00b830b005207b218dc5ff1b150c464cd82b793561a844b34103836200a400b831b061e0c2c15b81030b510ade0d8831b06160c3c0148017020606c418d831105fe03b415882b707920efc2d8835d016208440f8828f03ee07ec2c4861d0d16127c334470384ba1f7c3be4669837e06dc38186690a16207a381c50b11f919a633484010a16213a200c24d066204ac20046698a161f9a200c5f7054e03bc200431b856e03b448881b100f60acc123872b119219a4143834d0e060c6c30083c7077e15bc3f488850e4b111425a470391c21c9435b87028dcf049c0e0466981da2444159861d0c020adc0d883c9078e0efc03d8079005600a4344868b0ade219425a81a30636093c15585ed062e1b9c14888970cc6168c10680b286372444159872b0c3a1d9418d81d70cd1219607689110566187430086890ade0adc0d888b50eca0704229889110ca1b84334476582fe24ec33446e78c3a180412785ed0b9e076426946698cd21adc48a84ff123119a64ac84ff12b90c1620b85ce856f03b4488807b0eca0acc12388c103620adc18a830111490ade07689110eca248c03d82b3048e2304194861d03620b4c472824b052a0c1415b88b5069a35dc4a786690ade17f418d898f03ea075c4bf85dd04ba1c8c373872d04ea03c40d987ec860b0c6418288a5914a084c464493b8bd2153c33142b790a6) (ReplayFast.packedGroup 6 0x894042406180c20a424b3c4d50a8d2586112808883df0dc421180530701079e31e848c803707bc00d81e692bb11b42e748a98dae22a436c470d8f521c324aac02d01cd253e1b883808dd71ea4375494786ea0f2a49dc37100a60e0a49acce70c6a33aa495c913125a1a744924927924e30640aa8bf0924f05440ae8c9890cb066c43249238c4e1a2a48cc8a50931241e20185ce920704e4007821c91fb01240b480b901d123de01181e88f07008c0f247198f061c6247ac4d50a8123ce01283ca91e3122c476c76d0eb91e661b88495085e107446846ff8f321bfa474cd710efd23960fb823e859b094416648e188d61262468c3cb119714cc29885ce8f1b1e3404248c986e2011c1c1478d8de21de43c68d42918300bc1e548b78d0a12e245ac67b0b0922c63fc81b7101922be11889ee9153178433548a58c460b3244bc3770b9d2246260848c911f0ac41b34329875e0ca2379c73d0de522360a8808690cf108c24b476d8f521db2432c0b91ac1218e01b808490b7181430084b2908f0a0c2e684f49087180430787f49083052c1944791844a021a387c7910e1d20fe0d3883d8cf612e2329c6470ca6173a41dc0631a8d20e611e85889067047c414c42b01c5208e31e822702ba150c692808690271f143b8480b86be0d94148480984aa094c01947fd810634942a147fb8342347a3f6c60f08b91f9e0d384b4886301442188380834306840d282908fa700ec04487d19a4a15023e2c7790f1912de25d83bb096d1f0e1de83c509691efe2b9856d07951ede30083470fa51a2e300868a8f6b0c0c31186648f47011c1c2479f857208423cdc24f01b60ab4137478b80fa0b2e12882ca8ecf099408e80e08ec335ac3b389270d2624aa12bc2570ec205240f8811f03811d9e34f86ab135d18463b38923134e1abc4cd42578ec218440a48017004e06cc3e740918122095c47a47618ec205241e380790f162f6c0a7849917f91e2e3b08149078e054c0a58499189d1d860a483c700fa01e45f38761186e056424c8c7c8ec305244aa826b0c211d6637985270e7a1c1e3ac83b68c2305241e3861109321c1a396c6f30e7a1d82308c3c7029201e424c872c85970d1416541f1878e01e40de84990c2207c4383872d8e5a05540a98bf48e5b2ff40a88ca28e0f01f403c878a83e318445c981b7037e06f403d882d0f8e1fdc40480ef049a0cc43cf805706be0d943da86c5105217dc2e982a70c121e6c3d187b70f061cb43838275021e07c4038823d100207cc10887fa8f6b1fdc40a83c700fa0efc25c8833094a329415f8c7e8f3f20b4348879f0e3e0ad44344611878e06f424c81bf002e009c1b1836100ae184440a882d111a1f1c41488bd0bca179c071880f100a12040658c4e8c2318441b1805706ba0d841e381bd093206dc0df807d077e1ed430087bf0f86120c2608485127e1fc442b890302562d4c63f8d87096a0a4422881f10802269a3e1c07d00f2005c0138bfd18fa052c3e78c4e8f7f01f403c8017004e212447b812b17ce31f40ac87cf186d1ed6308836300ae0f1c0de8499036e06fc03e8079002e009c6bc87b50f7e21244b388f702562f9c63e8159186e1f063ed80e08f7f01f434b848510b6241c0958c7c8f6b0efc1e381b7097201f44b58857120626bc09584a518fd18461b1805706ba0d841e381bd093206dc0df807d002e0efc01382510e560b4417d84b91af217042dc80e10f6a18444b5882d0fe223a426080c718a1184602b871f090a18444b347b580fa01e403d8c2717fa31f46688c4f0322052c3fb479f911a20a23c5cc7517ce057463e4747847a080c2bf47458f521e2a081c69102051c7e40a869710651c2e361845e8e0b17944a942c1849a04ac16044d1849a0b0210ac73f031b1edc3da413190820d52048c2571245020623481910269015e1e3807d00f20efc03d8c05190a30bc02b87450322337425c872b031a1f9c0488149037206f40bf8179026232ac62b8221057e02d404086f10dd21de43d3871f0e16086c1da8138812306343f38057077e0f1c03e8c8500f630bc3a2819119ba12e43958079180a126410a812b02a204b43e18cab0cc233841128527010a1bc437987790e7a1c7c3ac821b01220eda10acb79078e015c1df807d190a01ec61787450322337425a818d092e100c5ba84b9093218742f585cf0c621f9c3958079180a0f2401580291012020c15f86f119561de4330878d19c208942938545042a1354120857b09a5063666b8079180a01f4642815303190ca605a8134846b024c042418d80ae01ec617807d190a0f1c03c8017003e0efc0c682410fda1d1440a81910372337425c8685169e08f41fe81f7108d063602b807b185e01f46428079180a0f1c1df87450322337425c872b031a06e410a418f8cc212620c6c057077e0f1c03e8c8500f630bc3a2819119ba12e43958079180a085403e8c8500f630bc0c8818d031e06f409888b111661f4415f829f06b21d0c3a387a10e921c143c28328826301ec617807d190a06345bb8079180a2dcc11a80910f3e0afc655817718ae00ec26880831a6204c2268c7c509a21efa3cfc7d709a223c2098c1310f3d08563e088011012024410a821302620edc69880868fdb015c03d8c2f00fa32141e38079002e007c1df82410e8a064466e84b90d0a2d3c11e83fd03ee)) (q (ReplayFast.packedGroup 6 0x394e03b8455072504361308851021939463ed81e49c9f15c410184f48e13043c26487090f09393623b81429c9700cc40481fd0521392630f862107950cde19b86729c8f05f424b4e458c321342721c699065a0d5a720c56f0d190cae19583569c7f1efc344479b8bda1e6a71ec0ef10dd35ee35582a10c1235ec1ab4e3b8a56156a71cc61d0d15224623288909c2706442348e13012938de2358e3587da0f2a719c72f0f12150a1a2c3451881388e2358e229c63059c23884969c5f0f1424b4e2d8092060c0464d1d882e10946e8443388663472094c169188104660948119052135de1f68d769c57054c233848a825f1c743758527044a1d4c0438085025e001410e4e29876e1dbc2444e2782c2067c6204dcf8abe156430f8dce9c2f34b46ca4e0d9c1a10ac0268175023e385c0464e258cf612da711c3ef096938863a285409c3f149c70ec0370a82349669280849b1b02d46c64d8f834e363a70dc03b010923461b988d09c33008403b4e1783be039270ac52b0b09384e37e87069c2302dc1484c8b99161d42707cd91027138360248d929b8b0f5c6e24d4b9a961502705c05b07b20252704c449072523461f488d08433149c10c4e0780c617f61b985fc9c0b08dc5d143478c520d1c3444345868a0512701c5290acd137e26c84df0b9d38063c986fa8eef1c343bb4dff8a4e15126fec3db0e5d0ab6156826e9bf708e411d82909bf30fbc1e54df78796051431582cc9beb07440194df38b1a149411285408e771c8c12e45b78e7616da6f8c06500ce0a426f7c05308f611e467383849aff01446bf4ded99ce23226f5c02303d51e5646587949baf0dcc6eb4de9831602526b6c0431ad9379e08a82909bcb01b41484329865202526f1c0b90086109c09180e29bc310fc2074ddf812a34b4041479580fa1e526eec49b028a0d1439e4ddb898212226ecc22d009602326ebc52b13dd024e0498c8e8f5306443d44dd587ba064404c4dd380fa02e407081c9006537462978dcf8a5a173a6e6c0b5029602026e5c1e503d213841374dc992ba173c29783ca9b8f0dc41e54dc58a521d4a6e1c441081d37061ee88a4905301444144db387ba36ca075c4e312750396075801901c936de27084db1b6d36fe32485ce9b7b066c04f4dbb88f2173a4a3c65b0c9225744a385ce9b73013c0f4802d01c536de4ae8499092e19241824db5831621021c3c053070d20ce02888329b67064404a4db180a6138c1c347778eee12aa6d7c383129e0f2c26c84df080a11d42e74dad8c9e173a6d5c6550aad002e37886e90dba1bd40054da989c623226d3c2ab04dd369637480889b47014c27183849b4318743474d9f835e027a6cec3470c521a3a6cdc4cd09e9366604780b29b2f1af43334d9587be22da6c9c42b0709364638783b69b1f0fbc25c4d8d88d21c1c38981349b17106421485ce822f049408b4d878de6020a6c1c449020136060238d7f8856253a6bcc5eb0ccd35de33d84b29ae702d40a7813481f703dc07d80328df31c3c37c80948f5f06743d781449ad717bc21a479587da1e526b0c0630065355e1e287a69aa311141c84d4b8e5e1e226a4c7210e0d35160b08c409a671ba4043438d8b1212dc2748437071934c623287069a5f070c0194d1f88ce04da68ec4210b9d346e0ac803b011133ae0288384907f058441f4ce789ba13942e74c9988ee1e9a647c41306f92d560278b5499171e4c2b34c7f9a56119c09a80110e5d310605c8140987700dc0414c398a4e1cba60cc4690f512fc602a8094823b044c08e829092330fa41c948b780aa08dc04b48a580aa025a253c4a70e5d21961f58069013d20fe05c80e2907b18a41a382cc8ff70644040800901291fd601680e08f7b11ac1f684b88f67015437486f5012d002e04b800b04311ebe12889188f5b01ec3fd47a980761eca3d3c3ed10791e861f8883e8f2f0fb445b47798c021fd22fec3e71aa112ee1f184ba89db17ec276437d86d20df221cc5fd087110ee2fe843a8c1317dc30446758bf219d2339c5f90ce50e361b5838c84bb092c12e4261849609823a4c16110c91cf612888a48e771d2439d47098e921c2213ac7a104e91c8639e87208e271cf438946fd8e7a1bf23a9c7a90ea51d5e3d787ac8e6b1ebc39a47558ef21ef2397c7a70e5d16de3cb85b6876f1d541db47538ea60eda3a8c757076d1cbe3a883b684eb1cbc13a4ba387b234ba3d1c3710f451b8e30186e28487180412148718d8e21c25ccc07d1ac1050e03e8142827f01f409f414580fa05120a3c07d028d0e661b9839887230dcc1c84b9380f6347a04fc07b013d1a1e300868685a3094416842cf84a20b3a347c6010d1d1a263008688828301f40a0440f86ea103a046c07901191a36300868c81870954061426f849e09ba27bc60309ed13ee30184fa89e7180c27948478c06346a27ac60309e913e630184f8872f0dcc1cb439386e60e4a269c37709a50dfe1b8837e870b0dc41c2438386e20e0a227c605089d17162e2884688630dc42184b778d922442076c69101d92dce1b88d4a8f67052c05a87b301112d56148811d04ce03824f7c3e907952576237895c935f11ac4d5c3e70e49219603d886493470eec24b47938ef21e4a1c3c37108460e1a4cfc4d5132f149c11287d2931f19c42b4498b808e0e061b884230701018602f806092e3) (ReplayFast.packedGroup 6 0x3b94426430180fa0bfc6af42a5848e01644c186c1130e1b344bd8691066618641af86730e8e158c45d429d80b2260c014801706060c040f64271848e1a441938358842b01f402c89831abe23ec1238691064e0d5414e82a110ea25fc5bb821480b3091c34880590c0209c448a83410d8a1b1c4bf897b0ba60fdc1ab87b11ae2182475182a7054a141446c87e510ea25dc12781fb02310fde1e4863100b2091c13889150d8e155c39588fb00f20b4c172823111350d5e02c824704e22454362897f0ba60f2431886c70aae25ec4ac872b11f6185c34880790c8218fc242853b1036226c186823084e3256402c8631048e0f1c00b801f077e09c4361897b06ae1f9422b8455024e0e14499849507260ff424083f719ee34141cf8bce86af256402c824704e21b0c4bd872b11f60c9c16d86170d22005c00f83bf053e0d5c3a1874111021d5c3c0893308a225241c9838307fa03c41fb8cef021d09c602c872b11f60c9c16d8d7b12fd08564bd8959077e0ff41fb8ca080b3380c48a80591176085416982db11110166701891500b2085417785b5113508561238e030c621b544ac8915130e1854348821504e20a7c3f2845708aa24cc4a4878108761d8c3d54215842a380c48a8e43130d08561238e030c621b544ac8987122a0cb439f8215031a24cc7708451094225222dac2eb03a6236210ac9871c0624541968615048e1a4439f8741031a1d5c7708781094a0b4c16d884d0f1623ea0f9c2150ce901667018915130e17e4123869110ea07cc14e8ef30b6a174c2ec897f1266114422b894900b21f92779ce03122a21d414e8987065a091c3488ef310360d6c4ac873f031a3b8425281af10993bce7018915053a261c1968615048e1a4417883550e821d5c320848512b11d1e1e483bf00f61d1c1204e038c6207c2123c0570206260c12389870d2e2562123c057020607c402b810313062454357824712f5222670188fa865703bc14f888906553bc622b80e0862b0894653425784ae0c5435e88d912fe0a5477442579306095c18988d9052a3bbe2ed825c84af095c40d425f8bb6097a19bc619064e01ec19b43958542174c16d861706ae0e5431f4eed91ba0d5a775c73f031a0cde19b8673117615841204ee98bae09724a6c17f12993b9e2eb8ea29dcb04ac40d43378ac61a8c30c83369c0701f47014ee38c2e1342770c6990c2a19d276fc3430b091c6e3e28d6486a70d4c61d430380fa0c0c6af4217865a04c209cc71b1a56086c10b83b5001e04e276ec6090c821d5c3ce46fb87be1bea6bdc5d31af5253632c84988623253418848b3916606f44004edb8b42090276cc2af04dd25ae18a849a925f17cc06f8942901f203c4b58487125d3b5e1e384969c070d0c6ae493f8cc2156a006c00d012d063e0bf818e901f203c2418485127d203e4078481105921a615a86c510d11e4e3c98e029dab178c4a94ec7808a098c10781e4830f061c7634ed382e20232762c6511d89197e32f85ce9da301a40194ecf889213c41484bf187ba2fc2766c0af0b613b1e0258ec69d97173c46583771c6d3b261e185889d8f08a40464ec58c8a173a6a8c3e71aa11bee37d80969d87111474e4ec18232117a476c8ed09193afe1a083ef0d193af615d831a9d77385c43148f7802a23da37dc6fb0f2615a2388c3e110750ece26684f287631bdc3758e5880230ec400883b31d760afc38886dd04393aee15f81550271066605e819902813ae613581e49d6f05dc1b183249d6b08340e181e49d67350404345658a521592758c4e109b6173a757c72d1cb13ab625f83cf07f13aae1b185ae9a070f441e78d029d5318f429287fc9d4f070c5aa4d8787e201a42778d4691830f442c883f88ea301f423d82c711811c3e2938223057e0edc3a8870f0dba04e40078e5a8ee712346c387729d4b01a42fe486f8cae157a088c29910dd0426088827102113a8e14d86089bcb01ac6f2428d851a0842750c7fb0dd13a7e1f083e3089d159633885649d3b11ac1f384b29d3705443fd4e99809a0e1274bc12308c12556027895503d927be1b989ee9d2b01a41f58392918323040a24e93802a37aa748c25b04c13a3e02780e71d1b00b40f54e8b888a11725f8c19117e13a260ab8082953b061407245f78baa182213ac5f7054e03bc13a4a9199ce0dfa547c2ed05e60b8c56b49ed951e0b7c4f482d513d90b7e54782d905be2a42547c9eb151e0ba454e4e8782fe0c82742ce85155a2a6416a8aa29d0b3a1454e82e115213a1616d82eb151d3a0e01e80849d030f4c04b4bc1978233bc5e14e7f82fe196424e4e7d8eb60fe23fdcd2b0dea0f743fd4e7b8b4238ea73cc0f9006539de30186010b1110ee250843a8ef706343bd4cef87560e946774bc1874e0e841d68bc09ceb27e450182e114452a0e283851d0a422a0a739c3d3184539c61e283bb1cdf180c300857e9bab013c07040819baa34a40404e11809e0394071824f1c2139b603080769cd70f942d283fc902f14941e8872e8a6f205c29b872e86a701541a94e6982ee0d8c0e04e6782b239646a0848a9ccb11941e787529cc711441c94e5d8dd61bd472e80829733059c5cc4e6188ee067c25a4e5f8c7a123a6b9c4671ae51cb639683f88f5f1ebc0a0426584ca038272ec0010129396e293821c9cb300ec0ac80829caf054c72ac03d0105)))) (q (q (ReplayFast.packedGroup 6 0x3c8a79ec24f04a6079279dc3e107f93ce60a280c10b9d3cde0ae8151192136964bd815d1b492d560b08b548e1f11a40a8870e9e6b067c4d5488d846e2232799c6351a49383e3188d259a4a383a798c3dd0e5d2f561d58bd49e5f1f6c0f545f18466002a156c5f105590ede1db8f2d8ede123a6c8c4691b223732795c5250b1e14fa14ec60105392d5605c8b549e53055c0444f278bfe180436c4d25807a3492767c3e90db61b5c307867d1bca0e4c7678d469e4b37942fe4f2387be3c8611b800b8016021278fc949028d3c7639e883d0dad3c6e08f87f4911305744444f19831626aa09cc2bf02a204e46d24305884a0c126c9c26b1b253c5e15f81389e2b0e9c05288fc9a8714942c68d429e27059c6bd4e5f8826119472f4f1186c605940e04f0f884e127217fc33b05fe1cf2786c16708e2263a776c11f084e3bb2785c1591e1318d43fe4f0786ee07140194a29849e039a3bdc519145119d633a877b098d3c160d088649e0705fc24e4f018b2a337a77fc46b0f2d3bf61f781a7013d3bee216826d01cd3be640985469def099c0724ef58c0a180425b4c8b8a52322a775c0691dd53bce0528b889ddb05e407147ad84761eb2395c1770e553bae22281a7096e0e642bd809e9dd3202c0e04543843e150a772c19b17313b8619e83669db717fc22f4ecb8c62127275cc3410d193a8e20d8ea2953b109c54e46518c8a1944765462b8c560b3a75ac49508a21b42754c4f107313a8e05d87aa9ca707142694de1887e35da086c0ef021904860908de09c8b0c4c0f54e4388ce205a71ec71d043138b605e80329c4f093c12981ea9c27149c6a14e0f89ae151a701c67b0db109c623480b504e137f612782530b7e173427381ea9beb083c10682909bc705ac0a24de184ce37526eec46702aa1c3a6e9c343047d36ee022820f1b75303601681e4953b09ac54e4b8584762192547c3eb151d25ae1d3839d170923f61d58bb282d30e9c606412991fa05a42388e2d12d604a20d5c23b03562e4a6ddc26703c9364e05c816b1ba935ee238814297970e741d58bca981b0e746064d419a5e19444ae4d2f89321274212895c9a0b01ec02e8045101133be0f18df49933093c12981ec9927350404444bd8c0218140d384bc991f0f142ad4a8f8c0618140348398931f066c0a149878c060e624c1c557078a12524bfc4690e5d25ee23285291bf925de2338465192525661278251064503de12a8251028903d607b80f51ba905ce330817308e212624a4c47b1b7524ce1e2855c925f1d7475649158e5a020a47dc4410b9d238600e803103c92366131801a91770ef42ae48ad8c0a03f4148489b8cae38e244bc66102fe2382446c3db131d085e34b82169113089c754410d8532043243ac3dd1c25082e442820a872b1aac1ca456587b6159216fca8f05bd21360318e528f5311a43d4481b853238f2407c149101d00460098010807f00fc74447e5844e22323eec03f191d1eee14d8ee88f73011475a47ab88e637823d2c19f19311e6e1f781ab0696027a3c5c04d129d1e061de855a8ec705b46f1475788e2059c24c474380c60dcc39a45f9809e17e23a0c161033a095c19d81c08e7f17c427347358086046c0b08dd300ed1cae13580e48d7f010c08d883e8ce722b42bf463f899a211a132c11d04c918660278eb8812700f40498e588bf309ac12385d9823a37522eac04d011916d60b282c3033a04fa2c3c19f08ee05940a0458188ca399a2bec3e307f915de1f083928ac70f7411988a481a7034c019418386ea225a094c183017211c46ee81288a7708b42ae445589aa0dfa21dc0511b250fde23b8e2686b711c40b3886686b311942474357808e253a19bc04d07010cce222845a86030f7404a40498092023216cc4651bf90a96292858d0a810a861f383ed09e50a762c383bd0b0109c615f85291c1d095e05c813e848f0dcc0368d2e842b111c25a420b8d1a1edc1a08320831b15dc2be83ca80b301f4123869100b2260c10a82d31abe23ec0c6889b05ae0b74171891511b2206c365820b125e1e6c4bf87bb12661f946b882a70bed063602c8983048e1a440c689150d9a1b2c4bd897f04161eec6b8851f10ea074c77388d8841701f402c8983042a0b4c6af82a511f5063602c8983042a0b4c105805913060854169807d1abe23ec16a88d905b2206c3cd87e5053e095c4c38333048e1a444bd835b0e7e063419b425780fa01644c1821505a6357c47d82470d221b0435e891512fe0c9c1ab82a10f4a23741ad421580b2260c12382150cb20c0448a869100f201ec14e88fb064e09c439f8733031a095c4c386191c8a19cc2b082411176084c11b889b17ae309c18c81531035095e10a8301122a0a7447d82710e861c9c1238059130601ec35e86bf12fe25ec12b851f0a0a226c43a8977042607ec3ee88ba842b0c0448a80591306091c348807d1abe23ec1938215130e1af41ab897f0f4a0a8477642158602245403e80591306357c47d8327048e1a4403d861906b225ec775821486b301644c1820b113601f46af88fb048e01e403d8bf5044a084c6538edb11750d5e02c8983048e1a441e486bd0d7e18744bf897b054218242e885d70baa147c46c893310ea0aac13781d3084e15646ad4303884e09ba180c24700b2260c3608987060223ec19982a50f721cd472281b7037a) (q (ReplayFast.packedGroup 6 0x1afc5de83a9106632e2181ce55010e30ec65c8bbd1b520c0a460c8c1185e267c667856319ae12fc23287fb0dd21dac72a8a33091632e45de841106ad33864608c2f012a315c0bb8161195632143fd86e91caa021c65c80eb1f29230646080a51779230604a8c5711823ea44cfc09518ae35fc65c80b11cbd17e6642815d017232ac2dac5b50bf123066bf8cb8908302bc0558fb4902f205c46043a38fb611821cdc39b199e025462b8d7f197202c41cf8bbc87370e8c1cd8cb887470e8c04a8d8118ad0e8e1d18bbc812b3eac65c809510823eba3bbc1910eed21064208cdd012a381c0588fb1199d21064208c05012a3eac65c80b1199e011c7d68580908302ac04a456b9b9a34a45f84095812a335c2b1cfab03de32e204ac47f177a3eac65c8fb5015230bc02a8fb7198a02bc60281591cb21ba437a8d2b012a15ac2b188410602321423b8cdc8ac702a46178bbd03163e846428f1919ba158c7d58cb9015230bc5de856b19c63eac65c80a9185e3e84642847b03163c6466e83c5015e301479d858b07c22dd45bc85a319c236844cf8d8b09de351c2c480210b6a248a4cfcfab1972267c1bf456b9e760f841b88b7500ae2de41e58ce30a6614c42b58d8b1f66351a671cd9519c53c6623b89aa812b0ebc2318465012a3c6466e4fb7874a2ef279ac4771e693ed666783ad17793e867d58cb916ea2de40c5819119ba17f44d58d51002a3e827d9c015129d3ec61d08cc49f5f262c66b4fad8822253a6a4c8cb1a913eae72f80b1074e333a7d4c3a9199d397e1d58bbc9b43338466b846519563e5431e8d1b0dde1dbc72f848f197210445c9c053129d08ee11d8b92809308bc0244303844a3382157c2af06052cfe12782ab05210bce1a58da085cb1af444242e385c60b7417a82f314150b8e17189f505f22b8a171c2e505c627fa56bc2f505ca2b5a59dc2d705de0b9c5714b19963e2c6459d8b3f16353e9e0be8dd89f17011c7b5c06300ed0c561108314963319bc58c4f5f8d3e3e2a77dc0531ed53bae1f38eea9797013c77d4395874e2f2a193c327072937161b58dc49c7b136c71e4a01856a28021a2c0b90689177e0298f5e84c3177c1304eff83523bfa787c1791e1d12f61f784bc970f3db45c3438d87da0e322fcc1770bf137de03e8df69f4b18941e54fa3816232827d0c475129e3e041c14f9f80a2047c215883e9733062c5cc4f9d894632927cdc19118613e661d38ca09c7b07142778e3c9f2f15fc3398922877b0ef42ab4f21844a3c827cac22719c13e4e65a85991971159e2c684eb0a4a0f5c2b34f9198ee32cc0c88c209c8b39140f44f8f8aea0d2c3444f8d8a4a21d258ccf8d16762cfc58c4f8d8d361a8c34a8b1c967f1ad434f8b3e96331a6c3498b18967f1aac59f4f8b8d261a745864f8985623b827c3c1911ae634a47054f8582b6397a7c1c3ed0b12160c33d85b09f0313346c54f7f9e2a02ca6d7c371002a007c6d74f7d807a0da4233872f0dd21c4a75ac01500da366c1c1465188d635dc33d843f0ca23ad273dc5fd002a0e0272dc11f0665301e32b8e7a9467054c61d4a018d9e22f2130c299019609824f6ca33145e1a7450f42df93da0b7c50089f505ae27da500c2e705ba280258fcc07163e2c2c3518b32963f1a8435c8b1e980f1ad4359869b161d2fa6027826b03d92f766038bdd029e2fa271ec52d09a538de71e86f69bd708947914d4986e238da481c0451bd601da390c04503d20aac6fa80611c591c4e0a9808281f3102c07c80c286030154180412f8e261c84481412d87a604bc37b8527044a25c404380050002001c04a812b025a352472d412f8dd625c4003812e9ef701a41f58d469eeb05e408f8f74826b1c3409a4f6f850609dc1088f6e9ef305ec6ec4f6d874e3db45ad48f380f60fc44798b92912b093c12a88949eef010c69d4f75884e03920a3c47704a209540a348b587da22d27b9c6611e053dc6129824f009e07aa7b7c253049e012c11681e49ed308ac7b44ed180f6094c12a83731da103de0b380f69edb03ac5b34f6b850609dc1088253049e138c0f54f65850609dc1298f64828f067c0a34f6984a2093c330817f0645160625f858080bb01ec02e4f6784560c727b2c24f042207927b1c3b5091d010603c8040901301e41b8804d101139763ae8e5d0eb501060208d6091831d6c4604f6184423c8a7afc253049e138c0f64d6184a609541b98d6080bb01747aa4f5d94260b845004f5b8086048c5144f59844a2d9a07bc47101ed36961108da49eaf13542088384899f133c27a46f38de6021a3fac4e3087518663fa86189a3b19544c1c9831a3a155a6f1c0b91bc53cae31a8f2a8eef11a43bb88409eab0dc402388089913052c64448a18b7a22826c4c6710b2e130c597490f921e05440ae8c3e8cbf051c0a0816505991936326865e8e5b28345118699144917062e08d88883f1cb40424137883e02ec071413382ee1984787400f826604dc00783b50439392e08f8a9c8e9b11c43a6457780c615da100ce4b04020a427a9c02d02813d460a987fa9e9f018c03b895308c12476235891c9e9b00f40ae8c931e9718e44484f49878a126a791c5291e451c961f087249e8f02e40b080e09e8b048c6c94f4384d618640168d3a9e8319842ae4d6d80c635b279fc3410b09086e693821a945309545144f23807a) (ReplayFast.packedGroup 6 0x254c54442458a520f5c383412d8a4a0f7c38340ad88ca12fc3b9406f9a5a0c0202ec67b115101060378b610fa20914020883b015901062e6828309ee01bc5b08f6d00ba01045a382250b3604b2122c245168201bc6534245877e01146b080ad96be01bc1d08b6080df01bc0588b4080df01bc1d58b5a81470a0c13b82111bf901be053828304ee0a140588b411df608445b38253048a087c2ef80ad168e20240518f3b00dd177e1f280a707f902b65b685250b1a3872053c0a7043e1ecc0568221050609dc128824f123a177c108801b0a9e0c740de89588bbf1ecc29a8f6d16c2168c2e280a7043e177c5ad871119511ece0568f59014d02b605680a7043e0a0c13b8b4704a602ac10840ad99462d1c0568f6e84a717342df8253049e079400d805309cd1c0e3d98862814f2c8405480a6848b1354141827709ae2d6c464821111e9029e0538cb916da2d341228b4114d61c0c75d8b468e0713543814a6b969a09145a08055014e2db45458b670a4a0f7c2c58a8d012e388437b4245814e2a340538a8b19720a0c14082451642162c5b68b670a4a17143888b5f15a2159c535851b1c421e3a545c0a705060a041228b210b7e09dc2d385c5117a2a345454ad196da13ac5af4a8d96da08dc5a64a8b951614042858a8d0aa22b4a545ca8b15aa154428b8ad09973029c59085c504ee0a0c10887110502091465c81d716da2d345af84eb046e2a2a65cc0a7164209dc14182110b8a1c444648b5b19530e745af4b53849e09547bb4b21814e2d847b685350b55029e0538b531641329e1d68b60814f02bc0534b538156029a2a0cd271d01029e2a080a716432d843e8c3ad1681029e2a08ca3170e029c2c5812d96c22d345a383a716b62c840238d61119201f426a8b530a4e1f440964541816209dc14182110b46162c5b38b471682218c37887c507562d6c293854109aa23d60298e26814f162c141827704a6093c65385a316ce2d1c29380a71682084401b83ab010a2d6c37880530f8a23d40f54ca796c23c545908b5b00a63b42651c5351eda2d82592c50b1301017678a805d16b51c0e0258e2689570f3c26183f90e0612aa590c3a116bd1cc637882350f8a1044765854681fb12c41a680fd0d1617242274335866a03bc3984aff95fe2c942438b20993f12b44914aff95fe2cd434d8b2c95ff1a4c3538b2e94c72bfc0958a62945f2ed45c481591735279e64f89e70a4228ba64fc5230a3a27921bec22517ed08d601e823506f92fd61ba8371093210d25d6cbf514422eb450f4bf597ea28d43568a2e97eb1acc5fa462f8c5e060a605c4771bc530161a0868a97d7189c69c4bdf97d6302c0a78bde97cb301431a8c00944f01145134bc1872a2f025eec14f17cd2c965988483164928b61e383c10065289e1068bdc93c70f746c848e981f2030c2038458917722ec0a9814f17c922ee60d814b18e119d61e1855c8c2b22ec49984b88673185425283390ce90b0619882c0898f23a426349e193c228b451549e1944e278427f89e2944f143428c8a2699130ee47644c8593c2279c28889e48a2b28bc28a8a2a977f1aa434b8a36975732840ad815518792e3e5d58b8f02a22efa63ac91d02ba05545f34927924e3292623ccab194a130c6504139844204e261dc69d147130be5108a230d26289260fc06d07d23aa25fac6a914612eb63538bac97bb070c0f4490f8782125a103c20717ba243c0ac8c8897bb081c5ee4be387be14947904bd98bfe18043684bbd977a24d46534bbd8c7218dc6804bad946a1acc5114a8786e2139a541ca871506142c2918a80966f091c27a4a058a162812543ca83166e143c5434b5989aa2eb45ac4207977a081c5ec815517c5081e0a68206977b055c4874a2d945a140c4f34bad8a32144443f4b599106267428a8980942f121c242893093b7089c31e89f089530cec16644a393b6128c50b84a91449128e25284a31431276e4ee89db0942277a06eccb70b2232ba069c0dd01a52d5e29983ca923b24747d18b57123a02ac5fa80b11942011c5de8ca31b02253c62384110b02329448e80b11942381c1d08c9e923b2eb448e83ad194124765d680a9183e30bc64e8bbd19462d645fa8d7f188e056472c86e90dde1bd43b78c75193e24746528c85194e22446558e6b1875224631a8890990b30bc0758c9c98eb0e945d64b59815e2d6262bc46b02fa219a5decc5713162ef262bcc2f03de327261dcd95195130be1d58bac977b02c47cc8c9c96b332841d68bac96af0e9c64e491d87c2381c5d68b5916ae0ff40578bf5177a329c2fc891d075632725dece07175a00dc2228e6118ea35442fe820516b22d5c29a8bbd1d3a12dc2598ca3035206cc231871302a63794199845f0dde1044307876f091e18d46554bbd8ade16a433f86c31d812de623881808df708dc37d4b758c4a1a1a4cfc5a71e7524761f385fd1b5e01b42678d50918310ac74b48418826399a419c4c11ccd17e62d183fc8ac7262c663439b80f60fc469e430395da0b54586418186e60f841e540498302012204ac4271239015e02b8cdd012a32e41cd8cc51c0e397a0d1c1a3035237d202bc84100ad025604a8d7f18ad015e2b18cd70736331404a8c5716ea015c5bc8c050606054c2fc430399c2267c667856319ae12fc232809518ae230464280b906061bbc3b7848b0822))) (q (q (ReplayFast.packedGroup 6 0x41c18782d3066204ac12589d515da25b4077810b0e2a1c5c39b815f032a065c16083dd08ca186c714410b85322204085424b820e04ac1a086c7037e3314124830d0192039406282d315a21cdc393824b1386097c14d82b713a5092e39381070c2e0d043638cc504920c3406282d305fa0c3c0db81f901de1c6424f8eb901e623543df40f38532097a064c24b020e032409583410d8e331412482d305fa0c3418781b703f206fc4ea86170fc21b1c1a087bf1c7e3ae4312849f07961c6425780f313a1092e08380c90256092417e830d036e050c61b86c70682331412482d3061a0c3c08381b705fa0324077812b03f2031c57688d50c2e1c6424f87bf1d71032606483410d8e331412482d305fa0c3c08381b7037e21244db8a4b14ca296c14c80c70c2e097c39187290e6635f41028a47065e0426268810b021203c452e845114c6145c0398a5f03ae28ea102c3410d8e331412482d305fa0c341878107036e07e412540c986821b1c662824905fa0c341878107036e050c0df8411093a08144db8a650192121c627424b9f1e18942764205825608144e189d5019a121c61f4205819230da0fcc14306821b1c0df8351005e0074070849903f21a242dc8bf5040a1f8c425881912de24c4064812b142e30fa102c20504950a9e0958868840b126400e802f01c2050c15382051089092e3e488b1100e20c440882991036032c428825e83f3126400e802f01c2050c126856f0aea07e412582a710421f244588807100617ec0fa833101de0a6421e881a854f120c62780cd01921f52125c1f9003a00bc070824b10b21fe43e688450c2e2fd43e885e510a9092e00e802f01c20814410881117ea17942f7882b09fe2072102c499003a00bc070812b186e08143f9848518f9081606388eb11a6185c5fa87d10bca239a0fcc24d0fc6257c42588d7103225bc45c80ef0bf607d41988299018e34d412f4107836e0924187830d05fa0b4c1a086c7198a0a9c0fc84c715c2240452a8a09160a23fc125829901de031c12f87230e5235f408380710996171c313862509da2b2c19a8b030ade390427d8a8d040a16b477e822f016513b636385751d7237e412044cb9f1e1a24565856f16060cd62fd8334898f07e41a086c704920c3417e82d3198a131c2e985d10b7217942f18f8f0d12158426584ed0a022b6a276c24905fa0b4c2808299049617ec57c8ac90fd207d466b44cb8bca178c2e88a4913b229445268a450532031c26587e903ea1c8c39487871afa13b41d281088ba71b1c38344c78d8e0d0438385d10b721794344856f15ba294c57d82990f6507e615383410d8e06fc12482fd139607e44e4856f0d8a16e438341f98d8e092417e81bf054e272c0fc849f180a16e44a9850f137107e612482fd06821b1c0df8cc5054e272c186830f056a180415b89cd1366271c24287d70fb22704053849d01ca27140668c6b08b6393422380f90522143c0fc89b8856f179450042a786821b1c0df8249061e0c3417e8cc50c261a2c344849f0ade0a9c28589c8854f0b4c50282a701de142c52942a7854e0adc5718ad90ba61aa424284c70c110cd60fa83348c27092417e83410d8e3314309829b054e2702309c24905a60bf4186830f06821b1c662861315b2280c52788f3138d184e169861313ea282c3548ee70f3a1f7c3dd46138c26295c4e089cd0bae1aa424286410f6235c47734cd7866a1c8a52bc7d114ae2b8c479c0ef056f175c15b47d18d5212143e8486981de1c62124c3410d8e21c4662824906ce23cc31386250c3a16e40de81bf04fa21a466b8cdd07f616ba66ec3cb005e00740708bf508c1335e30e86250c4e16e42e485730d020f2c4f7802f003a113c0708bf508b913ee2b78e4109f60dcc1f383ca91e70d043638cc510e206f40df81b710d2335c3458f8f0d1215442d1856d1bb223cc256845e91e723cc48180b299af1b1c667cecd04613316154830706cd32e62bf82030b09303e27185588e9b05b43a64b9187560e745c88711181d2aae1f183e119e527a617089e894532aac5144ca9889e3a7c25c470588b61c1422f4ca78c0a3b6a651c65704d608ac75b4b6d88de392424d4b67834e070220fc3d3083d2d365958b2d0d562c225a3c4231e052cd659a814b174e2d1c0a58b4d18f52d86277883a96bf15bc36a4b4d82962c3c1d3898b18ed2d1e0a58b3501622e9a59ac14b161e07bc1d58c76966718143018390961f052c0ac8c7c958f2ccc59a86ab161d2b0e4ae841d1196371a556c54907952aae5618aad0d262aaa561c69f0d322b0a514cac7155e1aac56241379452257409b8dbf09352d06325865d03052c862d1855a95ab119431a8dda8e7317b41374719866213440cb87190e711506235894c84331194798400b8a4a0f4c112823700160014000854104311156208845495a712fc75746c58d8a1a22568c61705812a361f183ca95172fc40c88469016a04d609a86f694d7173c0608f1e92b3256451b86a51441256634f86b7144923d603684f11a8d20263ac89708673120434b83388fa30a9c2e98edc8f67206c42887e88e0f0ad445e45df8682248a130c5db05d60972088c26110a204422e6c47509650f5e2f38ed881ff03fc73c43bf880e035c09d80c283f307e40ea428596ea22142ad42538ac21a442c98671110a2ce4285850f167a) (ReplayFast.packedGroup 6 0x1874758439787862d04590400f857e003a1c5c5050a12220a1aac51f10f50cd6371886a865b180c145828f0c0220e215dc5e909cd07761f7807b08ea2d5a0e6c1cd03ba00ca14bcbed17c2053c609425d9eba0b541758a0a84b301f42388dd684a7067c7264243809e09ac11581770c3107ce76a8e50826f047c2138179026d030612a80c11d6107c663484c118cd076e63884c318d504c62cf805681972c3c3b28c6080e732e442f857e806b01cc1d680cb00e60fd40278045009600d400a84e30c622f041d385fd17162e745e381590159032e0398253008a138c1d683a7178901ce0398253008a138c2a780cb1e7633dc1d58bce8197032c5e283a519e1032e1d5839d179901ce027804509c6153c03980cb18be2e7479d83a518b9032e039804f008a153c0658f3b073a0eac5cf40cb809e01141d58ba080e7005c2a4801d009e17a42718253019610d420283cb07fe100c12181e3008a076c02580150aaa153c26a807305762f0474a80b280e72a0c1cb83fb0996115c5e0857d03f204c42d980730a42141c2008a6d14e22a1453c82590d720cb425081f306a901ce0f8850f16722bc458a8b2713ae0a5c35284a101e201cc38441f195122a0453d838b09422aac0498b90826304c4257840115122a045398a6f14f60a541c584a104ba07c421c40cb8486078c0ed85550bd2153c20782bb07f6131c20a84cb0196120c19a44cb89962ca42878a7e899714842838a7c898f131c290850714e9131e591850f14ed032e09884af14ee120c06541318a42141c2008a6d14e22a1414a86b90261032e25789e514de032c0dc89ba895f143c59c8af1162a0a5c35282e702630cb4098825c881f0114025801509c618c426a840f0fba1d2c3b7841317820eac2fe8b8d17a205641ac440f808a012c01a801509c62dfc5c08c0902b22f042fe8cf9081e3ac432184ae881f005400c8441081e0eec1c944af88ca30243188cfd095b13043b9433583f211840dd89e6865f11cc75842e588ea3ac2129c54f03b6094c54186030c92136c02083050dbe36da15dc3fd07c20f941d942a185420b9455c869b1569094e324865503c601140ed801d002e006426d84e30a9215542f4854f09aa17fc18d827704f60aec4ae8eb1060a116c1e587ab088213dc32a831b04f61c1c3308bc107ca0fec19a8cab194a0cbc129839d19d90cd620085210a1e2bc41738334880310042838a7305ce29ba200ca7105ce29b21fdc3fb14d2141c53343fb8a42143c55d432f995632941298ce885cb1a843598ac485432af4560869d1565090e02082430c3a18040ed84db0a9217a42a782e51d61090e30e84db0a9217a412186850cf601041fd42438a92076c26d85e90a9e0a8454186bd063609e412142a18c02007400b85c505422fac1e542e58c3a100417288850d1e0cbc5414401809e012c00e8017080212b432b86550d7a2a0c2bc83cb08f2062410389e6895b18741fd828704f213dc18d8a82887b0a1c27b86728803005c00a83e9072610246eb43fb9c72007400b86010d122fac71a41ff83fe366c0f543359622217c58a432f850e19f427a405980b2144c28b899a85fb1e2c5b9841109aa3be424742c18c3a178435e8664856f2c3c5ee8bfc8533124c6bc42298452175212fc6230cd509262f184e6845f231c35588c2840b36ec016812080bf01f402f8e2c83630a6406385db05ee06c20fcc6cb0e0d07c63728768832f178c500415f837a06dc251410b9bca0e62064c6c70192177c25681bf08be116c083c5e50e0d03260648b4f0409032636382490682331416982fd061a0c3c08381b703f2042c1b080c902be02cc1fd81f1032b3e9471f4027804e005c070415f8d8e0d0430080a7049615cc75f410b845e02bc0ca85ac8193042406483410d8e331412482d305fa0c341878107036e07e40a181bf016202ac75585b10ade154424c87bf004e005c02c80e10216065c095810f090a097c4c988c503ea057a12fc4c1097e325a0cbc85310ae1f2c30b87d082bf04ac0878485134e10043f8410b8e0e1794407810b0256043e61f8b3517dd042e280884e82130d043638cc504920b4c17e830d061e041c0db81f906c206fc1a8810b02be16e4345819702121f1c3df4109814e18042ba8573049617440ca856d0ade093414c810f01662a3445987f70212207a087c5750ade093403887bf11661fdc40f80ef066a1c04087424b9be2027a0cbc8050f7d057e1a086c7198a092416982fd061a0c3c08381b703f2042c2ba856f0f7e06dc083824d06821b1c0df8249061e0c341698cc506a21f1c40288b30fee207c14c815f0211065603c87be82bf176c2eb8a011469042e1a086c70d12189475c8cc504920b4c17e830d061e041c0db81f903e22a342d740c986821b1c6628249061a041c0db824d037e032440a89b513ba27e410280ef053227cc08580710162043c3808335143a15bc2d7410b84920c340648815040a27cc1878a2306821b1c66289f90bb606fc4da82d305fa041c0db81f9049a042c75c86890c4a2a342d6822f07960fbc059410b853227742b78a1d02130cd439d40c9849206dc08383410d8e06fc187830d05fa0b4c66280c9018a03940858849136e292c5328205053203cc30b8a470e461ca419787331afa0422085c3410d8e06fc6628249061a03240728411018a)) (q (ReplayFast.packedGroup 6 0x245c018801d082a24944888f2e882b009402b869d125a02341a5c4ff123508be109802b06ee0dc415d802b06e20f041bb8d550929084e1c580250056015c1b88031003a084c11789290cda0c5c18c81e503da17a43708ed50cc612344904213842608be02b802b06e235ba109c38b004a00ac02b83710062007427b82130cda0c5c18c81ed0bd21b8420a8662842713dc290805682df015c4d4869f136200ac1b88025080232d445585df069608bc304822304263274482816f1a410d2e1a5857511c9177e015837706e200c400e81e90e7e079227bc4f70bb700ac1bb8371049216fe018801d0fb607ac1bb83730dc616b62df899489fb00c400e850d0fb607b227bc38b005619b418b8319006200742f081ed06ee2a1a1c5c0250056015c406838b09ee20ac40c86b10d4a20c441a85e10c3a198a27bc025101a13dc02b438b804a203402b838b105613de35b881887170094406833d0056015c1bb83750bfe206435c86a5104e20d4053864d05810cf61e08498861f0f042f28bf4860f015c00e802f01c203a422b843882230cf479f4109803a176a065c0ef022102361bb83730b5900961b88373011a17ec0658025005608c2046c37706e6032c012854909ee00ac1b88f93199e26340588d4f09fa0e2c4be85e30e0d0096065802b06ee0dc41b98025011a32d42a485b1015e13dc183810917ed0c1e430850f113d0236065802b06e200747c981bd114602345fb8cb50213089c64e4025819600ac1bb837106e61b8c7c4888f1f26353c1a08025016232242d884e9117d032e015805707820dc400e802f06e606f40db81bf1f2605042ef8307061e038424c8109019602bc2fdc0ab178104261e08827103220c408486971069177e0158371003a02342fd85df0ffe18261be8cb48bbf0074046802f078205041b885df0197032c5ef45fb803a00bc3e745df803a0f041bb83710062125c24c8d55061607b22bcc5790bbe25d4349896e8bbf1a7435489b0854f212c40c88f9054e1f8a2edc1bd011917462f58434881f103c4d886a512dd0d561aa852193521adc4b74511935a1a644d444e9996e08dc61043fb9eda2dfa1cbc6a912250d5635586b112d1009601283b9036e027a015c39706aa0fec27485530a9e00ac1bb8031003a0dcc4c886e303d100ae1aa84e90a9e154c053839707860ddc018801d00560ee428885190a42180430e89471682242c0f645ad8ade13ca290c0a700ae148434f869d066a257c1bb83730c0613dc5a0854984f63532290c37706e62664371888a866b0ddc1b98335123514462a780a700ae0ddc1b989790c0613cc27b856f168209ec143898906ce1a7c48b44e986aa0dcc1bb839707f613a427985a30a0b0dc465683a1195d13ee0528c2089d3015c4c889950d52257a265c37706e625e4371887687f70ddc018801d06e61f6c1fd86e3106e07aa21ec929125a1a5c489440f8d621a644ba43fb86aa00c400e83fb0aa6153c48881e887f70e5c02b899507f6266434b895e87f70e5c4ca835507860fec48d8197019215721fdc0570d62257a1aac39700ae0f0c1bb837107720dcc27d85050b262d6c65b835509da09ec15a860d09ee060c2bf891b0c3a1abc4ca435586e2015c2828b5b09f60e5c1bb837306aa10042078b41099610f43718b5907f6245a21ec9910a2225e21aac37100ae14142c98cb7087a13ec1cb837706e613a413d82b109ee0d544c8443d87860ddc1dc8373087913a61b88b5b09d2015a282c05709f60e5c1bb8373131a1b8c27b828304f60a1c2768b5907f62484274c367168210e21cbc5490bb617442d680570a9213ec2ed85d1071613a41e18371077214842cf850516b615cc6578925130219cc158836703ae0e5a290c5490bb61744285899c89f70f0c1dc8e6f0a410e2e1c584fb1339174627685d1056a2484284886a8bb7152402b85db0fb6174447084fd0bbe142435788770aaa221a2efc4fd12fa15544d086b112c913f627e850310fd176e2a483fb0b5b13fc27e899c87f70d4402b85ad07f5174615c84ec87f70dc41ba899d080226042078b5b16ba0fea2d6c0570d6a1adc4b2456d8c0218740c145498a9215b42d68675122216ca2d6c5ad0aa6152402b8501130a1ac44ad4261852a09822d6c4e90ada08ac2d685af0ba215242e9c501122d17467c48871191116fe28089848b671404592456d8a92143c2b645ad8b4615ca2b6c031003a21dc27f8f2f110515262a8856d0a92153c02b850f110e220c35488728adb153c2a88ed50ae6168c27081d90b6616b427484c706ee0dd46ba85bf063a15b22dfc871037a0c8a2d9c37106e632b22d6c0570a1615e64d489ad0d2e25a22b6c50b074215b4650457386e20dcc65b84eb195912be25788868adb26a417789248a9300c400e8e508a430dcc1bb84f306e22df45c184eb0b262632286c031003a07ca283ced503c913ee286887e89db0f0c18d88bd0bc6155a268c2770b7e22f2265c3c306ee00ac1dc89470c3a316a250c4a11329131e453850b113d12be43586ab110512864c886ab1235123630e840e880310044d0899d0d56248221cc43912d225bc3538964887310e44d086b3135110e635686a91339105630e840f134a1a7c4ce440f881e1a8c35a89ac881f24b434d89248803100449486a71249100635a86af13510ffe649848c87f7) (ReplayFast.packedGroup 6 0x9fc145836683f30d8c36d41f586e6060e1ce83a7075632ec0588bb0803b029c3618183003906ee2f685ce836b18742f08d9683630afc63d41838bc215b20b7c2211239051665d84eb199903f62eb80fc82571eec12d85f681bb3c5406e8cb4821308dc612410784fa0a3207ec29b1d223b9a046c5b30996145c4c8401d811a007449440f386d60912078c2ef15ad03be1f48b6081d30f942fc40cd8bc207e2064c3e911e90076318801c818f093c39040319e4e3b3a017c03b1e1500ae285887a803b0234063801d1226015c356892102de245c012802b06f62432015c16f122e17944a9851b10d50076063803107820dd41dc8373003a0a241408341067e0cec083835d12ea242442e84b90bce113c477895705c23e7200ec0c7056a0d9c00e802f005603341868cc501d20c34063830f02de00c401280c9030503360de80c7019a1f6c19140cd81de141a015c0c709fa031c15a836707820c346628499060e0c3c15a802500ae1c1c27685e3019a1ab4413802b12fa285c26b8c6c819b259440c80cd12b6285c29c8c6c818f015c06386a9011a244c02b80c70d520f0401780f3029215e421c8341019206dc0df8899109605043f182f901e223e4126861706622b441538737093e09d475c8e410aea257c0fa88b881e706f440c40ef86760aa417d8366818f00c40468925135a0d0406382a9198a0d9c0848309105600bc1e082fb028a24040db896909322154242812b04d6043a063c8e7011a249406382f70361031e046892511ce03bc07e87ef01e6031c0d8c1bd105503f604681bf124903c61a0860681df02344928031135a0d041e0802f0e461ccc07787ef036a06ec42a814110562b44303890081df00c44d68373036203bc078885501fa25420d8c08d124a239c0de81b1105500c602b866f006215e2083c3c307820a2c19d862e8063015c01881070d2a1a5c4b2410793421a844b7403182de16fc0b780570d2e256c02b8697006208bc0838930845f0dec01240318cde00c402b408d845e02341b982af1daa20dc0b78887132a14244d042af811a16fa109c50f12f1060e4c4837b1289023611780570d62103c1578183011a256c0b7c16f0a190236439808d0a06257a0c1c0570d62009476a895312b617941bd893082df154412440cd91ae0334498402b92720334471402580ae0094109802b0063103c21e402b8582084c0c180250056015c018801d02de0ba45bb824903d50ba61a5892d0d4224820b7c31905e20b0410981830bfe05bc0a4802500ae0f041bb837106ea125c48988d708ae0d2c17487e3014e031c189431983061784178816f029200ac1e18371077219b43318751082a3122178c2c1030605bc0a4801d005e03a2109c1830fb6060c0b78149003a00bc10980e99de203a2109c02506320bc44678929030605bc0a4802b00ae0ddc1b88375067a2ef418f8d750bca243424382128633060c2f084d10ad90bc60c1816f029200ac1e08371003a00bc160831908ae126c07482f102de052400e82c1005e060c18c845701d223ac4a080cd08010c6618c816f02920b0400e802f01c20cf4015837105e332d402b863502de0bc41b88c61090624d218cc16f02920b0400e802f01c21fcc47580c708010b063ed8182855f0b044d086b912dd060e02b838b06aa0e2c0b782af0306015a157c38b091a0e5c1578319049e17b42b64397845e0e2e0128057124a0e5c0128925091a01042b685e9122e146427f8334855f05bc0a4801d005e0abc1c5448d80ae0094246892a872f0e5c49442af804a015c12785ed0ada0abc12785ed0ada12321c5c0e9084e05bc0a4801d005e03a42f580250056015c331861d091a0abe15789128633015c1bb837106ea1adc34f86b5063217ac21a848d12ca180430e80a706090c660b7802b071619b42008319090705bc0a483c1005e10540a285870f6d10561b88cb106e2053c63b440186e231221c5c16f0292243a18cc945019a23ba189c64d18b1060e0a483c106e20074017848d12d2180430e84f7014e060c2f585ed092e03a449e88e70906084e0668c6082df00ac1b88057062605bc1bb84e70bd2177a0b7c16f006200740f68213071600ac1e0840109260c64723823088030c4c2fd422f86aa015a0b7c313045e0e2c012802b00ae1824200816f095e10543558511011a12842908503130114861bb83710e7d105602b831300560e2c290822e82df00ac1b8805706260e2c1178609196a07640e9816f0d56260429e88a6862700ac018801d06263cbc124c37706e209221a5c4150d721a8c4ba431380ae0c4c117820906960b042ed431384260f045bb83128a0f00c400e850703d91486290860980ae0c5c2f68b7b091917ee02b85df86aa08ba27bc6b90d6e2672246c48d12ea1a7c4b4448d8d6e1a944d6434b845e015c488834a882b26943528964869721fc35c887285831ac43578964855f1a74496422f871600c4117801d055e39140128917042600ac1e08371196a0b040f6831906962494189c9530bca1252160c317062624a429e8892855f0094117891700560dc41608929196a14f444982af124a0d2c0e9851910d50d2e48b8377006200741b981eb0dc60d2a157c2c1045e084c1e08031003a12542f282af12a607aa160c22f004a00ac02b8913082a248435086b3125a0b044924415804a))))) (q (q (q (ReplayFast.packedGroup 6 0x10b42e786e70d063b842c246bd84f20a1c02782110d733c6c0f54349869a0d242c245d9805a070c2ec46b18a6a3db41f4852b1cde013c08f8f471baa03946ae8021005a02dc05d81eb1bea1aa434bc69703811aae3208caa8d2f0fa473186968d5339bc447836510160936691824c8d2f14d47b683e90a5639bc71e80b3036e02740d38e150d361b6c34b8927123a1904261813116991906354864118351aa60ae815119351a6e2f58ba48d2f1b6c5d68cab064f09744fe89f713fe0c9c4fa4115816e112408a80f502011a5660b8d1318d2024c67e468f8d1e304c0ad8be08d1f05740ab8c648b0f3cdc2c38c128a73304c29c8c14883702ec20d80e68ceb106c7584673806a316c186802903c9194617189f113d227aa326c1af1b05191658f8d5916561a7c584464182aa2fca28fca210d36289228acc850a2a147c3bd44ed994a32ac26184ec86a3013c12382911bca112408e810081e30d4474280f115d20b7457b463f875a0e9c5e442f58c7e0bd457682e716190bd617a82ef15c918fe54a8ab705d62a9a1a8c35116763a12317c8ad1bca2462316c3ab195d188e32e855c8c3718b4166461988221e2a30bc1af096d184e41e8edf059918260d48685096d181e26184c519a117560b185d48c070b7c48e45fb9292375a219c4330aad09960bb82648bf301a46de45f789620e622f9c44108920a6a2f6c15b1e95179e0aa87fa8bc7015c6638f4d1991177e0a98ea11cad176e0ae891485370fa459980c90b42202c14d80308baf0f4c26187fb1cf9174e04880568b4f12fc23288f11d59030606085a68b9b32bc5fd85b718f516fe3308b4682d305a460445b7807a04e22d3c1670b4d16ce11588d88b5b0c344854435880610d22d3c4710f5d161e0aa8bec872f35e41cb457980f202ca2bbcb3502a230f22bac03b1e510e8e2138f0f1eea047c32a83a2886710cc6754573845613cc0168be88adb066c0e042578336095a29ec1a90f2d10ce18684328a73130460b453381d614ca160c191058114ce1d0852d873a32ba291c22b04d62552290c10301da075c71d451b817602e423e42a7861a0a9c33345198066144620680c2865f0cd40ee832e8a1f02845fd44c7823e131a286cce7087514265d38153171d141e0a98ba6849714bc18242018402092a282c11f1b2513ae0ae815309d513ce13581771ba90dd6215882909e61e8c0ec83748a0716dc77144ff8832253a27ec15d1239120e0ab8483166913de09184c689e710ac09180e489db256450644eb98ee364c48e41858cc20614115826b06460c9419d82d089cf08ac7a0448d84561232265cd8b0d0217321c6c5a10719131e215872a895f192c19244a982ca0b1c0a144a180323a3224dc52d1ca5124e0f68107167d12362d0886e890f31dc6248baf0ec632c209ac1351c151216732892e890705cc48e44578c7a3d8c411443d8dd2396221ccd571169073602d86f50e9e025c0e68e0a882b130c659440f88ca12fc4768eac880314c4182405d872201721e5c17b04510f0e2cd8f008783149c43a43b989aa34da1cdcef71c2101ce1f68072872f242c072439187da11d429982f6871b14ac6d5438b8caa2f6468e437b80be0a42184c0b9068a0c221bbc3ed1ce2216a1bac0191c310dce1f6830d07da39bc69c82f686e31e9c23a84731bd90d562ce84c5122907360c582330719007600e81cc80bf007402f41dd803a07721a5c01d15590cf600e8b6c832b00740ca40fb803a03ea100c01d040103fe00e80fe81a700740694335803a0e6a063c01d018d0cc600e8cee863300746824313803a37220c6c01d03190c3e00e8734861b00747244309803a37da183c01d0f290bee00e87be85ef00741e541d5803a0752019c01d00650bce3ad8eac8087010c7a142f19a5e350432282e9860a125a160c6f91a3d04be31682ce802300446ee40f3825e03ca14ec603053905360a68a8a85770d043608e3880e719ec03942af879219420f3c15d03cd0a9e2de847c8537190c6d6429588c2085c22f428d803a02e4028803284eb15ec179425782c2095a130c19107ba054c6ef425b8be6250a124c07d08f62342122c4090816375c59b42178bde241a109c5770e2223241ab863f08a63e2a104c5270a7d07d612b8d4508f612a2095c01d12463e94345408d95aa015a015cb5f0db500961f083931d6a0e4200ec1f5004a09d414685a50ae60dc413a81f5004a0a342d3801d06ee0dcc2d284f30056082404681d7098e355429082450d2226544c888df126e0a6c17a812a803b0ddc1b9827503ea009414685a509e6169c124801d0a36084a00ec275051a07d401285a50ae607d40128275003a096c130828d0b4e09241bb83730b4a13cc1b88cb510f625e429e81d3113d007613a81f5004a1b3c14685a70492085c13082eb0039098613a81f5004a0a342d382490d920ddc1b985a509e616b212dc275051a07d401285a704920ddc1b985a509e6236c28088de803b09d40fa80250d9e0a342d38249042e0a5400e42178ba60cd200ec27503ea009414685a50ae609d40fa80250d9e00741bb8373051a169427985a70492096c4af8335042e0982146c1f506e61412015c02b0a46143c4c8402b8056220a13ac1f506e60dc465683a106e20ee41fe81f5195d096e4c48501133109360fb8582848b0ddc1b882ba845f) (q (ReplayFast.packedGroup 6 0x28d434f8a3881eb285450986931421038e2db85a10b1606940318da9003a029419d820701ea06dc345887110f2246407c80570596075430a865101c50b2e38f882c81eb007419d8207034a02942db85a1014e162c1f48063054236a4341820f041a20ec48c85710ade03d42248df5069e0b3c2dc89531c0e007448c80f9040e015c3b081d514520efc48e40f5859618bc07a81a91956311c396433b834a02942db85a1014e162c1f48063054236a400e8683041e083441d85710ade1aa4353888f0676050c7268933043e015c3558c470a721ab626284c3074e33fa355c91d1cea1a3c1d38c2119622fdc62483d31d5d1aa60ce862e8d4f011405e89331ea607b205ec07d014e0fa403182a103aa375c09e80bd069e37d234cc29b12391a2e0d28683808a3daa219c3e906922e12193c83d1dbe35720d2c0b30b6e168403483e9064e178c21981a48bc70aa40db8ee110c9069600e83d7016616dc2d081c1034e06940cd820700ae178c34586830b72369a2f1c5e30e591a0e2b789e08bbb144419a4327816616dc03483e9086602cc2db801d0bae06dc19388648baf07040cd8207059603d448e45b78a56155a1fdcb4d07f62cc435a8b0c87f71abc35686a716150b6e31f8bd519f909767b683fb07562d1207ac25d13ea27fc16d89f6803b047c00e40d7816606cc5c2401d81ae03d400e83e90b42242c186810300ad007606b85a101ea099c136804f003a035406f8f4f05bb06bc05383e9016601a454782dc803b0074295855c81b30fa42b7883a803b007406c80f4877f06841108bfa83430e9c6108cb30bae31da071cca5195632841d38c310bae321a06cc1d31ad900760598a8f00d201ec07a826701ae029c027801d01b2091c3d681a0803b035c07a801d151e013c0718db9016e172c0648b3e85c3181c02b401d80d201ec2d087db003a048606c8460821b2adc54a82e1153d03d608685b702420a2402780f502363d1c03180d70b420fa40de81af107615c42b7834f025e357c16784b90b72254c7a783bf0bba093c326c0570bef181c66384c11991093e16b824e8bbb075419fc2b300ad043602780f502363d1c295802701ae375401681ed13de04bc231855301ca048405280631b5216842c580c507d214d441d89190ae215bc21b845101fa0cfc08644ab8bc630ba086c0711c0e043427889270d5612ac1d38f90821b015c2f189dd13f226d450d85dd0219178e5df8c3b146903f6360834f035203f22dbcd6d01e9048607a852b01b6035c05381211ada37d405b811b00c6193207ac0f501ae13b6059806909d9161e1f4856f193e0e62276c3e9016610ce6cf83278ae23dea0f5c3e90ade17da07ac04f01ea172c35c40f581ea14ac02780db01ae168405385d903d6353c059811d814e219411c811d038103d607a81a5016503d607a852b009e036c06b85a1014e0c0c6ae842103da07ac2a98d4f0256254c08f842d01c904ae05380f5060616841f485350d8202cc03d81a7025603f616b80fd09e2130c49340fd864e03f2210c02d1d4d0c0e027807d0172091c5aa42d7958e3d7c598869916150a863028986849f0bd465540fd89da328206dc3e9151e0cb206bc0db0a5610cc06d8063060624642f184031b52114412780d70a560fa421083490476058413c83411cde0a040628e3d1c0e17cc21685cf0d061614119834300b216dc0ea80fd0b0e0b5c58b8517162103f654b8abd054203f22f1c0db00c60c0c127852b07d210841a4823b02c209e41a0811b0502255410f85e28b6f04c458f85b71941178e03189191b5238f41f4852b1c0e17cc2308953122216e43098587053614e41d38415882a015a2c3cca1194a32ac09883a7098629847cd8c868a7314e42c1c5e3195d108602783e90a5639bc06d806306060834107891908920a446b08f5b08a20162181cd6d01b50a6e14d830316010a6e14d82eb05c22bca14dcad905b62b9206dc3e90a56160c2f5824f07d214ac73786a90536099c06a80db1bca0fa42958e6f01660b7616e8d9e853717ac1f4852b009e047c362829b0f3e161c747429b809e17ac12781611aba108408f86a90d7a035c14d46c584f6070c12681ea85370fa42958e6f016606f403d80691b3e00cc1198f7b0af61b140e3829a8d8b01a415e82dd9b0637ea14dc29b0db22474362813105ae2b9c16e8af48d8b04c454b8aa105aa2aa235ec11f08c116de64b8cfd0b6e305a2f5c2830bd51ac665c823d0b090b5e17382d715bd1aa60d7824e8bd709dc1088f708b0f1e7c7498e6285371734650424f853614ac219824f0a560fa42c1c349170a02ca127c29b0a56093c219c4331ad913c62c38ca08867074c2ac442187d214ac7378e3d1b4610cc2ab84210d361d1c2c2424f8536099c12780b306a30fa42958e6f034202dc1488dfb09e2160a0d0c07b009e091c0d08350849b041c1268210853738f42f58281053517ae1f4852b1cde048435e81070d6232840278e3d0a6a225408f8f47004e37540728587004202ec7318d5d0d520c9c2f5830d0b9d1af602786b88243013c090820d041e045414882551a75045603181148243013c71381eb005a070c07081211bcd1ac671e85351eda1ac414dc6bd0236375405d829a86830d7c77083411c290a6e08d829b01c91b066558641064d0a6e29583e9069209e41448e6f0536) (ReplayFast.packedGroup 6 0x16842a8854f037a034c43c8e07123a0b8c328810d09e21ab432040d5804e0fa402c8063054214ac08881bf037a04546ea8d6d04aa37d2013c02700b2007405ec1d91ad9009e02c8045003a138471e852b017a009c2d0854f01a6035c06a80f1107a04bc19f89ee81af3b546b640d581b2093c7038c46804f02f4013801d07d2058406a80d70ce6316c76a830d113a015a06bc3e90a560c9c0e740d580b2046c1f480630542007406a864301ae010475840d7808a106a06ace3b017b016405e801c804f016400e84e101aa16842a8854f040a22f408a83e900c60a8405382050f720a4471e82c90b4214d408d802701b2375c097883b0ae203f206ac01d00b214d405e87b9040a03541288f6d05be328206ac11507d2018c150852b05220d2408d81c081a70fa403182a100fa358416440bd83ae35b202cc01d09c238f429580bd014e034c06d82c90312081c02c89430b42065c71e84e1014e0b242a78551016606dc0348335065e08ec2c38d5d0ca232ac6238c2e80b3034c00e84e100b209bc0e881e304fa02cc03d80690a320cd202cc0d3003a02f42a780b300b2175a069c0bd0b42034c00e8551037a353c05981bf0bc6057c6ea40d3817a13b400e80bd0b42029c059807b00d20cd406a802d01ae1f6c069812081af007405e80a701660cd406a8e3d09c22a3c164812f0a9e15442d0815f0b963b54095811c81ab02cc547806900f6013c1988a2d1baa035c2ec40bd817a06f406a41bb8c7e1a52073c38f08bd035600e83e91c7a14ac73780d5013a138405e82c903110356059806900f602f400e80e701aa0cc2073c52b07d202cc05e8161064e06ec0278f6500f606e400e80e7039f03c448e40e7809e0fa42958e6f09c238f41a58373061a146c33a80e6837702f40de80bd1c7a007427083e90a5639bc29a84e304ba0b2419381890aaa07840ef81cf016601ec0348d9f066a0cbc01982330a36189c36b81bb05360b842e641bb988e1a620afc019181905062e582b1049902f6175801d09c202cc03d80690632027405e814107ae09bc156833104fa03e4061840708b9050618c801d05d602cc04e80bd040e14ac1f4832700f639bc2708e3d028206fc0af834b06e6033418681bb054d057e1f4852b1cde1384647865102be32ac3838bac82bf06dc432823900d20fa43d0880b194a11241cc857b02bd050618c801d05d602cc04e80bd0a560fa41938602817b01ec1f4852b1cde138471e89490336263c1a58199028220f405e8019005a0ae41eb894306710ae60f282b905620ce658c86d300ad0c6629580b3086601a417583e91cde013c44a8351023e09f41338f4701c2039421083270176079415882df0d2e3282175c52b07d238f400e84e11cde14d4271825d059207840e780b300f601a401982eb01f22462175c0b30a560fa400e8335039e01ec0f080690066103471e84e11cde14d4271825d05920cbc23e8627197210cc2aa81df03ae0d4408f839b1cc60af41b282db175a13c41d683a70a122e2a16ac693165d0b2603e85fa85331a3c65041b581921e7a063c5530b5a006a05ec6130c520b2465c85c0803b007405e812700b3029c05980d703662a3c02c40bd803a049c29583e91cde007405980d7013a06cc02cc8650472046200ec01d07d202f402c818900fa031c1868299036a199a165ca9f152a0b5455342ab95fa2c2416a8aea836b178423040c7803a01640c4807d017a38f43278643036a01140318d61018d06d60de85a11e4e06bc0c48e3d0a5602cc2198f1d14d6027629a8efb04b9016605e801d07d2027402c85a10aa62ddc0da8045041e1ce40f68029061a35e423041b58b420fa40598d4f00f60cd40e081a703360a9a02cc09d017a0fa40da82ab041e01641a0836680b300746d48059123a1a3c1d3813d996205745fb4059803a083c39c80630a56156448c8911003a04f407c805903a904f6488852b00fa07544f7813d123a0bac28e851314550aae05e809d036a00741f4852b0a6a02cc2e581071a9e01a439e83190596303c12e824d0556180a18ccd4f0ad90bbe2c18bfa85d7283c50382d513f5096e1d68bae836b027405e8e3d07d214ac327864304b6018c106883b12320bac17781b5019a16143be81c085df011403189191c7a01646b085f285d7083c1f48e6f063210cc2e7844d1a45096e05e83e90a56027400e8e3d0a6a02cc2e5810700d21cf412d82cb181e097412682ab0562180a165c07b0bba075212dc25b0336095409f409d817a0fa404e85a10aa6006c4858d6906190276341809c84b714ac737864f0c8625243098f38818f17cc48c409d816602f41f4852b018e06d40668585013a0702063c07b07d20c3429589ef1c7a39bc219873d018e06ec77582a6837714d432781bb1df634fc6d141bb84ba06962e780e38812101422e40c78336263c09f84790c4209540dd84a0817b00741f481a500c60a842db85a101c606240de81af0d0620ec2b8856f017a185406381c980ae24742fb82f481972b9452c8b070196273a07ac2f501ea28fc5528339155d04ee54c89bd1562032c52140f585d62a6c51e83391525031e03e80450392031c019813b069d038e00e80e307ae03d412d846081eb007407183d70b6e16841f481a50d16074c41d856f00ae28a407a891d05f20bb45898517163903d607a891d05de))) (q (q (ReplayFast.packedGroup 6 0x65e0ae89da82830a3c145823d053903ee07d81ac818f02ac0634137837a3762097c127060a118208bc1bf022d04463ed812712050406221810081ab049c22f401782220354464801682572fe427e8cbc802f14cc00b810e824b12846ea4121856e312a08ec0f11ece00a208bc0451cda01dc1548782822b180431381a4822314cc00b84e3021f32ec085c3a71959041e6858c1119ea024c63140ff8816009a06dc96b16f9035600b80c781d62f02014cf9919c9009e07f844e80371f6c38380f0802f01041f4801700c60a8400d8e3d004e00a432d864912ba173c03181bd092e100c1c940c3837a1262014c01b07d2005c03182a1004e38f40de8d2e804f0fa400b80630542006c013865b1c7a19240148655008a359c1828f4e804f009c2d08030804f00a400b801b0a56030c2ab83c700c60fa441d8919092a15bc228802681871384014801707d2018c02281271e9e398c2e94029802e0fa403182a1003614ac71e894713de11bc2368eb10aba096407381d512323c3c07c401d82221ac200bc01b002e007413c82810512036c11682590a56031c71e80290b7a196c2ab8f0f1a5e030c06a401d802e036c116801b071a14ac27382590a6a041c13b8283014e3db45a585eb09a208442ab8ca10aee00742488514803b08b400e41078036005c06d82590a5608b40638e3d07d200a432d84250aae3c3c69781071bca02cc6cf80d50ae203e408541078c1a09a42fa4029818e38f401440db803614ac0638e3d07d215642ae80a7128e01ec2bc40c78516041a00bc4e109c6006c71e852b0a6a005c116825d01b600a64ae801d866a02ca00bc01d018e006c1458e3d09c20a044ae8dd70052005c13c81370b96372a063c0c7020f0fa4295828f151e08f473b40c7803601042708e3d12ba36dc19a817d0165007600d8f69030e138471e817f0cc212644ae8a8f0165006e00d8e07003a006c06380450456326451383e9020e083c087835d0219043e00e80c7091a1934063801d091a015c00d801d0456031c02283e900c60a840878c991c7a20ec48c81150cba192c47d41158abe15bc16b410f8036041c10783e900c6029400e822b0156031c2468da90fb60c6c731855f064a049c291858b0292059448c84370c9a015c0d08c2519922fec63d8c4d07ba1dda083c01b01cf0114069c0631b09031e00d8e07003a0fa400d80c701a60fa4052835d01ce029c083820d021b018c150804a820f0d74022822b1e7a038a073c22b0a56039c2ad40e387d2018c15080c9022e01da069c01d0456301c00d84e107d2031c45e8063054201146d4822b1c7a049c7a780d3123209ac0bb8b53095e085a063c045041e213404ec20f04c60d8409282bc81232cac16a8b2c8037006c00e822b1c7a14ac04885590aba029c32e864b013a036c2e7409d87d2112c23984b513de12cc00f81ea812300747bc801b0a56027408380e301b6031c29e809081c70fa42958e6f01c5041e13f80e3865e02ca063c47305c902461f48de5088a12d40f584b2806b0fa40648b330095006e00e8f79012200741158c0707d214ac04e80350aba192c1858c05018e006a01ac01d013a02441158c071c7a0fa429584e10e0e038c32580350a9e0c2c6028e6f022205040f28cb90afe173c3588029048a0cd4202811908b9038e00e809d012208ac71d80b3151e0fa41ae8361036e21942b88dfb0892042a063c2b1018d0246083801d0456301c1f4852b012215642ae80a70cba192c06c810d08fa170c2048c1f01c6354c2d9801b11ee0c5c1cc8dd90ae23c140594091803a08ac0838091180e138c16d410d8a5627bc19a8578820f00741158e3d0a5601f46eb80db08f211ec04e89491d62188a048c01d0456301c1f4852b012215642ae865d0c9603640838dd708fa102460f80e31aa6006c47b8317073237642b880b303662192083c01700520acc0f485cb1c71039e44d86b0812300741158c0707d22ccc048864b006a153c7b28eb10a42375c204840508b23af422d4091803a08ac048826b02ee0c92048c01d0456301c71d822b0122039c07ecf790165039e1f480691ef63a542b880f91b3e0cc41924091802e00a40f9809081b31f6c4a9801a81af035c14b8b3503e2319206bc0d7098a130c08782a303b5035e45d8bf3166a311206ac1b905b9031e2e581070422348c0fb8588817b1b4c58c81ba80b318b45d9404b9bca3824148401d803a02ac00e80791bae14ac29a80c709c6097406d804b08e60162025c0c70096153c00e822d00f2375c6ec8163025e05d40de80bd07ae073a05ec0c9018e012c2a785a10a56007411680791bae37640b1812f037205d405081bd09c20fa40e7826f04fa09e405e823d1246039c2c4404b8a56007411680791bae3764063817501b614d4271825d03720fa42ad830d1d621024202804b07ae1172025c52b003a08b403c8dd71bb20fa40258535018e138c12e80db0ab60c34758840d048e101420481b908ba1e7c0f280230725031e00e80791bae012c1168dd907d214ac29d8559061a16840638d79121606d40f681c31aa6058c74582a681a7018c2308919080635aa05ec3310a22375a02cc3911d61009e3b08056803b0164093802700b2018c022801d09c2138c71e8919088235ac02085f31e9d009e02c801d017a009c02c8045003a13842718e3d01aa) (ReplayFast.packedGroup 6 0x1d4c3c78f7d0ad231ec11985f8818f006c65740c38b2602f2060ccbb07b601ec29482210182059c772819b0e923c3401680ff189a0d1c0ab80891432277c25386e8818308842948c7b036211a40a880f281230fac650836907b601ec29482211d061ba4397897f08c631ec17b8f0d0a5e0b341a185f880df0294048401b8182006c03780288183006c01480a107522fda037c0a11de5006e060801b002e00a405e80a5123a19c41ed84c30b2e030c3488b2f00de36745d382bf15f9006e06380c1005202f433883db0986165c061891d0036087c7a680a51769006e05e8691002e36243468d9d1d721a1c44282870b72171c2af80f109ea006c0ec8a82818f00a405e867107b6130c2cb80c1018e030e01b83f9122a1d743af86eb0eaa021448e82f905da1aea060c0c3017a08ac01e859709860f6c3388691002e0302061c22b017a165c26183db0ce200a434880170186031e0528bae818700dc060c9150292082c59740bf9d5e312205ec017017a3332030c061093102f60148017017a0ea40528bba817b005c65b40298d220104014406f965e22143ab405f80de218a021c4c50bb500a602b80431ef200a46ec81631abe005c0be88a1035e06e40ba81bd045a221405d85ff0bc20f5c6e784e31ad617dc48e80cb05560b2c35182e715dd010e02b8043074600a402186610c9202cc00b888500be02f403a80bb05fe06f40db822f111e35ec1888289008a04bc4748f06817b010c014865b0cc219240598045002e02f40de8549045e21f40ff81a512ba0ba205ec04300be005c014888501772c7c32280bb0d6e1a9459e40bb8c8a2c7c58d869d162d01de09880be80bf00a433083d7122202cc01485ff0cb6011400b831b04f6040c06981ff07e606944ae89470696153406c4043816600a400b8043037a06fc05e80cd017601dc1cb82ff110a171c310884700be04c43038b2b0a162ca203bc017110a033418880171ada0fcc03b85ad024902ee0df81bd0cba192c135857309e6039427184db017606d44a540bd808606fc01480bd1142033407585d108c102f60218029037e02cc32e8361063603ac230843501a901de1868c5a808702cc01480770bee005c44286450bc2199c3108045002e244407580d302060fcc021834b043e036203bc5f7002e00a44428645005208ac059804506362444093807681230e54657405f836e06f40a184f113da147c35986a1146d010e48e82ef074232f46568bf91e9a32fa014c0291f4e00a4021805f045e030c030c3c508de11b4758855680bf015c014801700be2c6430886010d0e17242dc85c706260fcc00b8b19050a2dd405e855680bf00a402180170bfe017c1f98061130617fc26d84e103ae152c4ae80ed05ed01862af855b09c2024406b405f802e00a4030805f016501863c0855f191e156c26d84e1079214bc03040918a5e0b34315828b018101862ff87db12a60c4c0af83051b8500a601481370052018402181b7037a06fc06380eb002e3ae402b84ab0122073c14c83a1021d031e15a870706ce16f42f28289089e116a014c061018e00a205fc593199900a6030801700521a345ba868704f216e431388bd002e0fcc02b861105ed00a608680db0166011400b806107e6010c2ff87db00ae17dc014812701ce071c107820d12a616f42f2891d08b60a6c2278289017d039e08880b2805303ac3ed854b09c2075c01488bd01da09e417b861b0535036e03080430166036c00b855f09c2138c073868d1b3a0d34343828904f21724227811704de046c0e080df020d00a607e8028822f03c408e80fd87423282073c043021a036e3ed81c880c3010c00b80611bb208b4142855b037a058c2af862b09c2043406bc01b1239024625584f1124e130c2cf809080c302cc03080e7041a0ef400b883b099e155a030c061017b02f405940bf86f6357202fc0bd077a039c4a985bb00bd02f602281d701a502de346868704f216e445e4061802e1e042af84db0166039c02fc8471075010e05e80430456157c27180db07422d8a021c22b0abe136c021893f02fe092c7a440439ef202cc07e835d037e010c6fa806100be015a030c0b709e5017e07e835d04563de405e80b3008637d4022855f0396017c0ec84e10e0e138c1ae80171d72157c0de832305a217246b580d6808703f41b0822b1ef202f4059835d00c2005c75c855f09c21c1c1d984e3191e010c0db81bd0482358c14880bf033235ac02b80d7975a048406b8aff0742331a07ec22b0abe138400b80fd12a6076418e8347021b2c6402b40fd84563de405e80b3002e157c27084e301fa0a2413c88bd0086015c58c8687041617242278d6b020f06e422e404382ee010a07ec22b1ef202f4059855f09c6135400b868d01fa2c640938243020e0e8434a40fd84563de405980450abe138409388bd00ef3b1c0118076817b3de405e822b0f020a8403180fc817b08ac6478775017a0d741b08de504561e04059810d1a8e07ec08b40bd8456157c26d8781002e02f414384f5038620ec2e540bd8456157c27084db09c613543c080170d1a070c423895303b20c940bb883b0179070e07380b2820310fc0e140bf817e046408041d187763e5a0e7c16103e9070e1f787e681ff006407f41bb8c021a6a091c12306e906d63028216835b01f414641a589b6126a0d0c0171f05)) (q (ReplayFast.packedGroup 6 0x313405281650a5230944f18c7a819b005c6668cc907b62fec1b48ca1019a19541d18757189a15dc1388c7a819b32845fd803d06d233346d28cc68197035c060c111195d02f61158320806330940c88c7a8017002c0188ccb015602f205bcccb075232d2018c00b006207bc05b406199960e84660403180c2002c05b8ccb19a630040208031017b0eb45dc40318742330402b8b69006236046294031824e12fc23283cf007605642c08eaf0ee610441e1863108b6032405e8030816f332c056c3a719690046111801080b3018c48c400b8016015c03080b7009a016405580ad07020482056c0590082032c1d6804d0f1601e45b98429018202ac25f8465015a03545dd40cb80b202ac08940b780c2015c00580b700b20e9c12d40b78156002a02cc05907962d8c02080b7084605f417884dd1d31030e2898544816f2474663863d08ca02846128b730f16383426a8411189a056c24787710ed61f142f38c7b0baa087c6ff405981560162056c59101fd014629380f312e1002e066800b00c202dc0288057018602b40618bfd097e11941b180410166166c065814281bb0eac5c440c39cfe030c06d8e6300d202ca056c0cd0016018405b8051015a131c06e8121875a2ed206ec05706c6010405980cb0b360482056c057019a002c028836300c202dc1e78041015a02cc78a8cb1189212fc75780cb01b902b61e78177023e07047bf80b303362ebc6588c77006e119425f8a3302a602b448a85370dd103360058113016d002e03080b700a2010402b800b025e05044c58bfd08ca12fc2cd8b4906c603340a1c963102e300a0a0c00b026f0e9c5fb412f80c2015c02880b7001603961d08bf88017002c4c580db018639fc06b80631cc5002e0728041014a131c0058116824b089420f400b86c6049c65380cd0b360484613800b19a904861e78465097e3abc07f8c54822f0e841e78cbd189612fc2cd8eae822b3d1463c40e58082035c1b18f27019a166c1d38cb71962119425f80fe81af0e8408540b780a2015c03080d7022a039405b8cc681cb11940598bfb022e039465d4117976600dc1b583d5101104567bf8cae81af014402b806117f6035c2b18bfb01ae04540528c2508ca0d8c5b18041019a3334292858d098e31340ac8e590dd23d447988c7b02ca209208acbfb01ae32ec083c3d5024e0294612805b098e31340ac8f870076377c63d818b1e21035e65780d71cfe030c08880631cc6036e1dd894c81af32bc78a8c25198e035c65d8caf1e2a30941b18b630082033408b40d787ba00f402d826118f6049c788818b1bbe05647a28c4c80a3015c030810701b6014406b81ef04b5044e1d083ad1761036e028898b014a2fdc06b8051123a308407e8c7702ce2fdc112807108fe247424381570b3622ba06bc051195e247406b8cbb01ca2fec61280fd06b631ea06bcbfb123a0dac1ea835b0e1e31ea028c0db00820f3c48e83a101ae2d245fe8bf917ee119431e84bf0b360fe4207875d029231d40ad876d17b612240288411107e044c1818def0689035e48e80c719620eb45da80a5184e247406380fd18fa08941d08cbd0b361d0c627803b1c36107c37880d70f8a335415284d51191036e6578bfb044a2474663815d010e1ba4695846516c6010408a80a5176600dc1d28cbb07d601a47bd8e95089204746668d7f0192313440580db1b7a21946da8c7a81b737ec30780da823b1634444411597f62474663815d0c7a089404386ef0ede0d6420886f10f8a02cc3d184d51bfd041e1d3806100ae041c47e891d1e2a30945fd80fd18f6059c11281150221045e6f58ccc822b018c74186f10f8a2d8c02084d71a8608d466684111232127422080ef1d8904461ce8cba821f1cc4741410780c20e9c08340c7844a119425f80c6821b0e8448e8cbd025618f420741079e2a0da448e8cc717f63094232815d007a08941ee8759011103fe4b1881681c737d407140fd9d361ba43f240f1841a059c23881991bea202c0ce86e6804f118422f8403004d03563c58b730bde106403c84dd01a9035e0938063123203bc078844106ca183c23080d700610336031891901de110406640f3800e1212078c127194e018c4c583e901de246401a844106be19f40668031115208c430f8ac10692129452040cb9e4e032a073c63d02b6103a072c07b00a60e0c4a784e50181036e36d82750db1035e0dd86d881ab05042e783e9119619dc186801d0dad03065478ed1018103363298030819700c474a8d870882194a063c15d1d66079a061c65903f103061f580691d2a3dec7318453099a030414a406199920184664805701860eb45db40c399b202ac023804117fe030c1c08cd08187029461483a1197e011c2cd80d3041e030c0058cda8187018c5b280ef123200d4220835f0a4e00c441186531949030618686d10c4a045417b40bd8892202a05bc659168d02463358d5b09ca0e12037c6710d2201ba007c221001d01be5978eb9110a02dc1fd401b8036332400d8061874e32ca014c3af0ee5006e00d80290a1e006c00b8691005202f433880c300de32bc030803d06d202440608ca0812319840bf809108c61262048ccbb002e37143c781450ac90186048804102fe19845b1806080df006c063806f0051031e00d8029018e331c28780c3003602f433880290a5211941b483eb07b6) (ReplayFast.packedGroup 6 0x10ac460880b0f4600ac36481d703b20c545ff82f5097e2ff2056c017008a02ac48e80470036162c6638ccb17f618f4112815d015a313401d85750ffa1bc437783b50f8a1dbc2a38f57091d02b648e804500b202ac5fd815d002e332c112801b00c6162c18780ad18f5016602c801b00c316ac075804480b301144c5801b00ba005c022858b017601843d280590156247410383a1198232f45fc8c79044a02b623380ac80b302ec48e8cc71996016463d846701562474022801b0b162fec11280ac80c3006c05d858b0156018448e80450036162c5fd8cc71996332402c822508ca02b205dcd81008901861d08cc1021a32fa02cc0ab0d1d00ae02380d3041e029c02c844900c20fa441d85710ade049c65380c9101602ac4c580bb04620d5c214845104de00ac12f834f035e0b7a05dc1270856230409187a30d9206bc0ec81d701ea04ea056c0870dde1dbc37887c508ae035c0f34045814a011203ac3cd1ce5011603a804501562fda03ac3a7008a02ac5fd4045803601742c580ad195e0e8465680450182005c03a8ca3196231240ac80ba818332bc1d08cad00360174042c0430b5501160568caf1842006c02e891d008a005c060865509d21d5c110808518ed03061d08cad00fe162c658813d0177381c61083d3196612fc75685a71d5e39742088c490d7e3e42022c91d195e0e84656801b00ba029c65a80bb008a2d7470380d3196603c407e8c76817724741d08cad1962031c7038cb2815b02b41d3801b00ba162c61280bb002e01d46518ccd198e31341ef81090126396428087930de102ee01e801b0b16332c29382250f1902b61d38c25123a006c2c582211e463a0c66686f1002e1f147098cca810b054478b8d3280eb1954053822b112e3aac4a68e871b3a11bc23689330daa17fc758406180c60fa4150804501c5010e1b1806307d20a8402280a701de0164069883b1c9e11042248df50ade010a02ec5b1002e16ba021c6530056182c2e782c5069e06bc18f81d30641006e00d8da900c1006e021806100ba381c00d404380c203ac030801700ba006c06080ab014a0e846568c2319862fe41e98597007a010c65e88971ec22472021c3a1098a3abc0218915189624740a9811480c302144c5805d015a332c66984c5010a01840528c2b07a602ac600869102623abc03a8c530c7213dc48e406180c202b6055808513160174056859d010a029405d8e070bee01d431a8637184e2ff448e84f7189e00ec0924075808e034c34880c5165a244403a40c58cda2cb205dc3a10b3a2fe465e8c23098a0f4c75783f918961d7427b86eb02561e42056c0ad0b320172056c08500ba331c31a8bfb015a13dc62680f31cb102b602e8635010a1a443368ca1044a057459680870de21bbc3e2876f01ae115a03ac103024e1a4410680751eaa329c22f8461089210a405f86630c3a02ea042c0ab018a02b406580c500ba167434884fb024e2fdc03883d3074232b47038cb3082a0fe43ae875b0dd61bd41be80851c36021c0008c4909d636cc24340cb874e03160558ccb00ba16646658bfb044a332c65780cd019601745fd8c4d0216331c0bf80c482171664209822501ff056431a8d1b005e1bbc1da8f2c81e71c6c37840cd80ba32bc5fd8ccb044a16647998cc71c1e3c3a065c05d1996166402e8ccb194218dc5fd82251a4a32ba062c4d7021d02f6232883280bb02ac02b805d018a14d47b680bd019a032a06ace5919610336023838309b2253c0938ca71b1619e432186d10dae11440db84b6818b017405e80cd01aa017405e83a1018a381c5fc40c58742015c0528071024e381c6258c2300760f4c062898b197a39643748d2b01fe330c2c88889123a01cc1b180f318f103fe703898b197a39643748d2b0076029461187a518f235cc0c582250a4e17c421c40f39c8635cc3f5832b123d035e208848112ce1e8a06acd81019503361d08e071981032e05e805d018b0e84703810a817f0d841ae829080bb02ac05e805d01d6381c0604073833e049c7884003814a30941fb8c7b08ce0f6402d811b02ee07040c581350006377a02ec0bd1c0e01746638cbb131614b202ec05d017a049c052849f00e2090402b8ccb17f63334084807305a60d8c2c680be80e732840ae8072817f2b3c56689bf09920a7c3c2870911ba09ca039cccd199632840398c4d00760472039c2251c0e32ec1b580a5184a0fdc63d84670de604b202ec0bd014a0fb41bb805d00ae010433d8cc71dfe0abc358405d817a0ddc70380a5017e015c33d805d06c6380c3058041018a01cc46481691cb21ba465d8c2507b20732062c3c51bc2232a02ec0bd00ae1e9405f80c508fe06241188ca108fe02f402e8d19182e19b40cb405d814a0fb433d80cb078a1e9c1e4847f036e0172065c6b1003a0d2437340bf989a02f47038d81018102f6055800b01d6015c00580bd026e002c29a80cb017a3db40938ca7017e19541d1838b0eae029426a80cd0822105c2128dd10ab6087c11a8cb3189230843d48c76817f02f400b80bf19460e9c6818cb3196e32c4624859515a502fe05e8017123a0354681813d196632dc6588595097e287c05f80a50e8606bc7c88a6081ab0e9c05e40cd8caa329c24a846107760f1c236860b1076133418940bd802e33346578bfb19920da406683630cae1b5c6ce8ca3017a)))) (q (q (ReplayFast.packedGroup 6 0xb60b380af17ee059c1d581d0803b013c1f2811f02f23dd421380611e1e3bb41368e2f1dae0cf4332802d0b4a007402c81c082cf049c085c00307560322076c0031b31024e1b48d30805f03b402b401f81d206d465a81b51892024c0ed8167036a042c00f8527044a39ac658802f00ad007e00f810f874a32b2085c05500e2075c37486f51a56077c0888159039e111479a80ef0652062c712810f0215077e69586f517823cd44d780ef166a062c19441d7807225c20b3c1b5189206d46598093036a075c0ed83dd02ce01fc1be88630dde32c43b78159112239ac02b416782ce2cd40ef835282cf03dc5ae816683bf023c7c841db83ae06d40ecc0af17ed075e0da81268187030c6b241d3815e30020e7c071178106d61d5809282cf0f9403e87571c6206d418684008127058c5d7816301260e745d8410f8a4e0894017409383a6070c0ea8baf17722e6c08784d7003e024c5da401f8bfa007c79d8ec308d60bea087cb9b176e0da4293822513c62e9c0e784d7176a3cec0b3858b021d075605881c283a7070c0e8c0b1015e2e220e7c4d70125007615d801c827f2524128813e832f13bc0cb41cd8c7a0afc551808b1415072e06b814d01f907261e080d6838f005401082651bc9070e00180c882ef03dc03e8e31036a14c40bb41bf8c6a166429f41bb8c7a030c411402f8b3200ba0dcc36910e906d603e847105ed01861f28060836301f45bc4091861a02420d6c00118a5018e1f18062808700046694005996a00061ef823717c608940028001008506064a48180834b02e403e8bb1168616d448e41a38006044a0cecf7d174d0666302809c801b0f7c006409180a60242007c151001d065e1e281d0820311cc08040e981d2005a0bec5a3002d05de2178ac2827304e409d417598ee385c389416d88f612a20b5c3b11b2905a611b870282c702c40014089844e02220afce010acd00c60848096800f001c018415d800e13c20a2c0070361050e00389768213001c0844141800e0a5a09ec007175504ee0038ca0826f001c5c64135800e1322098c00717a504be0038d06825b001c68a412b800e332a093c007195d04960038ccc8247001c6634121800e2d8a08dc0071a1d045e0038d0c822b001c5e84113800e2f0a088c00719ed04360038cf88217001c67e4107800e3192081c007174103f60038c4c81f7001c67d40f5800e345a079c0071a2103c60038cc881df001c64640e7800e30f2072c0071929038e0038c9081b7001c5d440d7800e31ea069c0071a1103360038cba8197001c5e740c9800e2eca063c00717f503160038c24818314941ef823704460afc10d8096800f001c1fa8002817712e4042c473010902ae2d5800a810b11d404e4073802a3bf2031c47705ed012e2fe806d002a00841f38b33181605ac161876700950186238816d0611014679a8ba6800f0e9c003404d8a5221d2003c3ad175e001c0f78bb4808f14a444640439c6e025a014c04d07d213fc5b98b3300a1006e59a8996800f0eb45d78007005202840218b4300820e8400d8bb080872edc25f83f5002e2ee40318b9507a60fe43ae870d00862e9c0c88d73008b35fc5cd404387ea005c5dc8063172a0f4c5db84bf07f21d743a285d5043e2ee403183b916e500a61d68007175e010c5c48029174e054c1fa8017172a011c5dc8bb700c61fec179404397120fd400b8bb907422ec42cd8043010900a61fa8017171201145dc847f07ee1e945178b9b00ae00ec014404597722edc0318042800f0eb45d7800701420112023c041074200ac5d8404587422ec45dd8061172a0f440234007875a2eec5d78b89052601145dc8073174e119c0a983a1000e2ec425f808480e70a4c1d08bb1010a0a4c1d08bb107d617e40348bbb171211fc25f8465000e01cc5174045875a2ebc14983a117620114042cea5176d01165dd8d7f08fe28bc2ca804480c301845db407582c63762039c257035a07f46e9406387ea162c2ce800a80c301040154059869203ea023c595008d014667384e50491010e756875d0dd60142015c02b0085011e756875b001b1bd411b800d12f501162d384111b45001e2c883d1102e001c48a40438bfa3ad46a8402b87da2ccc0154029898a18d40148354805703241f484451aa21824277811909960cca00dc78b16e601e46a883911f01000e00180451b52006c02e80850055000e02180ab01ca000a021c01b00c2006c02e802b0086029400d804500560174053804700360114015805d00b2000c03a80bb002e162c0318cd318a62b4c66c40638176006c022802b00ba016400183a1022e32fa02cc0a701b639fc4a683c508de029420e832d0139000e00d804500b200ac00d805d0006010c65d400381562fec052836b071200ac00d805d0b16018c0398c25199231ec1ec8541198e119c0018ccd028a04246454003805615046638363002e332c1ec836b0056054c2338003189a00ec056cc390dd22582039c0630036017401580731991018e00d805d00c6262c022409d99ce24ea031ccc70056041c0224047808e049c65383710352068c736860f013900ae022898b008a006c01580599b5216aa015c01b00ba011402c8017015a018c055891d0b16381c0158bfd18022f6c0738bfe8057247418a802a80c7046c7c583e900c60a8448c80c9015624740538e070892) (q (ReplayFast.packedGroup 6 0xee110822519be061448e401d80360074013c00518a9007600e80510036009c01d403f8a0a04ea013c01b007e320c028801b003a010c65b804f02c2141444a802709fa3952013c0b902c2047c6ea8267179614143a0804f00fa1ba437a8301031631040e08ca7077604fc1b383fd1e0e07143678de5004d010e00d8cda807f014400d803700aa098466d401d80a2006c01b8055000a007401f82611afe31ca01fc01b1afe00140f78c6e803b001400e8d7f188500760028f9f18a9004e03e8180800b004c002801b046e0492009c03f0002010c0098005016e0072021c01d007e0f7c45286f70dd6396400980050002046c5c3835b074a0394097856b005604b201fc005006b006c0924013800a007400b8041006a004c37486f51746370406980f5005600ee1d580fa8027001400b8e5901e6004c09d803f1b6203ea01ac005003a0f7c45286f70dd639641d5803501d6044201ac01d07be229437b86eb000a00ec0098e890275004e44b8005003a05cc2df8b351caa03bc2b5810c800b006c021801d006a336c1ee800519aa396437486f5114a1bbc3b786f10dba1f140ac8353031615ac641846516de2dc45b58041011e004c66f808700ae17b4260891d091621040b2816d082213a4343837f074a128c26f84411985004e29382250025021e00d899f0165010e0468005003a010c1d58cb0808700140758042806b007404883df011600d404380eb010e15f4053802d010a021c00d857d0b52029c01683e3097202f633c809c80c715f4053802b005a0f8c03e8e6108ee018c21f84471952189404e408b810e15f405383e302922cd40ab82531cc22474163843f0331021e04880870036023c274808a813b014c27f809c8123006c043801d012202ce1d28cc2812301040158cb6811b05ac00e408b800a00741ef88a50dee1bac06a400583de0014043810f0039001600d8f3b07c22ccc03c8087000a07bc6594079814e26bc6a88ec300f206a43bc8f2480f326bc761844503661c2a002c08700f238c420b842506b603dc00d801d196e2d740028dd10362043a043c3ab003901e659a801d0ad6006c64180791c2e395203cc01b003a15ac6418001190203ac63b401d838602c400e8baf01d6070c00d807901622eea03cc07901622ee203cc0b1010e01e45da4087803a07bc5d74079803a2ebc112858d0a4a05643e984d51275014600d8bba803b058c03c8bb5003a0f7c294836900a22edc4bd843c80a30e747be8051176101e603c848300f200741ef83691caa1ba42948f610e5e2474231818e80f3058c5dc8deb003b07541bc801d177501860ac815301cd016603d820080530f740aa82c08027030c0dd86330c761bd401b805504320984180801306de0db40c985030439006e00e802900a6253c20c893b09ba13941f283fd014e39ac00d802d0b9e0e4423a8681097212cc0db8451067d006e00e80291afe39ac074801b00c2014c4a7841100b2336402b80bd18a50166014801b00b1018600d801d01d207bc669402d994e06cc77a401b80f2089400e80291cd602c41f283fd0b1624ec26a802d014e1394029894f0832018403c8d7f03de006c70f8507044a021c37887c500ae18d42a3401b8036313a03cc02d003a00a41f283fd014e24ec2728053129e1064030841109aa07bc2c580af1cd635fc5fe80570c6a2f6c5f3814f08ce123c3b887c5041100b60168225003a00a46bf8e6b01620f941fe858b005a01e4045893b09aa387a045c22500a6253c2088b9b01fe015a03cc01d005224ec26a81ef005a0f941fe858b0162089470f8bb4805b00740148e6b015e01e4029894f127613542088bfd0a4e015c016808d17fd01e60f7801c8053005c095801d01da383404580ed003a315c091807907220fb40148017079604ec09e809104460b3c0e680d6811700740768e0d003a0cdc0018029002e0f2c09d80b3027a022c348800b0b1618f40a1822305f9022e1e5813b00ba19b40da863d1462088c0458abe8167038c0838117029a032a014c08f005201fc00180b28187149c06140d982b218d42564029803a00a41f68147033e11dc73084b9087e1a040cc402981b2031c00b81830d22002c053801d005203320c1c01d0f16106421480cd07d22ccc020807d11a2252402e819681b3005c095801d002e03640c186910016162c06380f10baa2dcc26a821f07b20dac23285271a95060e06c801d002e031c02e800b036a03c431a85d5043e0f641b584650a4e38ca06cc01d06b6048a030c3ed08ee216c183403583160d4a016c813037d007e37e8092803b007c0c183e9023e0074751844500c2068a00ec0d9196600d401681c7006e0154047801f034603a400e80d91962098463b4035803e00d40c141c7834602c406c8bae83470364016807f011e21b40d140d9803e047c0c183e903ae3a8c22281d100c301845998e5b1aa2117c23a842d09de39ac26885ce8147381c02780a3088a047c72d8d510bfa117c792842d119a071c307823101b1075e1d5801f005a060c0e88035011e03a400e80b103a72edc5d385df176900d608f874107d22ccc020803504fa0c0a0e8c02d00fe000c7bf417d82fa32d20c1c18302c632b41d28bae803b047c04a8a9d0039073e03f8d98836b166400540618bfa0054010811f088a117c3928d77035e1f0202cc0e903a5) (ReplayFast.packedGroup 6 0x1ec23587bd00860634039404387de01ec23584231a921e642f48384807f02a4017403d87aa02b2014c0b1005100ee0508035815e0032000c001185500c60008c26805f00045ca402d80023072014c001172d009e0008bd6804b0004616401f800230d200dc001184100660008c288027000461940118002308a006c0010189002603b8017000f16640954005834e047c73440018012001400080af01e10016008800300020014009805b071211ac00380d702e2219c5e04007800a00040c3813b000e0032009c0050022033473d8166802302bc000c0050012006c00080c716922ffc0088bf900f23cea008c001000a07bc1ce8bf6801b006c0008c03003602bc0924005800a00040068bfc800f0304003400d815e0032004c013001201540088007003600140008bfd180635fc3a6852517ee06e45f34013815e0014091800900aa0044003801b084e04a400c801e8013070c057802f00020022008c011015e00440068013003f0cdc0934013838601540098007003600661b481251f1a035a009c0110026001c1ee8535000a070c091805700aa38c43ab8425003e00643da8de91e250066769801917320c0200fc007003604942c780268027127c3488007003614d4055401181da004401d8001000e00f45fc40118022001c00d853500263cec2d4816300022e2400f8bf708460d6c73f8be7029a247200fc16300020372009c00500022ff2008c00117b602bc07e4007800e04ac0768fa7001b00140914007815e000460080b1005a03ac000800c800b00140578006800b001c058800117120eac002800117ed0016002800100223002002c03b000a00045c48007006a007c232852507be35fc00d800100aa2f6c79d8029004a00c40098b930822114436a81bd06c6247431e815b105e0eda009c441000e3cec02083e1166635fc23f86cd1276014c04e84dd09ca253c323861f0026062402340318b1619bc37d40298a4a004400d800100ae2f9433884c1006200a416c403580022fe41d2802c80631dac3c48f2b08aa2b52014c973110a25b200fc00117fd0046000816301d62e24006c3ab17ed001e0008007018d00260018136800f001c01a808f021200340958005009203c409d801101ae05140aa802900120202008c0350a52023c0848011000d003601a8529011e0424003800d002300d41ef83f703863e7c0788055024e007c04b400d806a0f7c06b80110276070c002805501e207241b483cb024d001e00380310276070c095800501e201d40e54007806204ec01a83df011e149431e80fd000a056c0788007001a03c40ad863d0a6a1e243b58f851e96049c00585d50b16150a006c00d0069001e23280d7000e363463f83690ed6049c30c848e806305ec01a83df011e3764114812b024e149400281c301e2015404986fd006100f611b815f1c09001601e810b000900f60578005075600ba01dc01b0002300a017c0b1005b00045c44005800a00ec01e80af0afa00b41f18043007e06a40d981b7035e011401784b11726011e00d8001011e11441208047046e300a023c0a71afe006c23f80eb013a171c2d486d50ca60c341038800805f117c25986c30e0a00bc0ca4045883210fc22d40438afa029c042403f805a0f8c00d84b901d615f405380bd0b5100f60cf8062807700140e180410056003e1d280cc800b049c0ec8001807e00046bf8163001e001404a8cb0800b058c007800107ee00fc0008d7f007a00dc0ba803a800300fc000800501d6312201fc3ab007b00140b18b9b0002058c007803d0076158401f8445133e17f46a88e5b023e008400a842d08be1f6c45e80e1108606bc25d403f807e0e740b18bb0807f35fc0b18bae807b058c0e74001800200f40b1800f000a0254629403d807e35fc01e8001075632d201fc03b000a06b201ec163000a2e6c6bf8163001e00ec1ef8baf00822ee45da803d0a4a0e7408e8bb1123a012c0ce4001800200ee00d803b02c62eea01dc03b000a32dc6bf8c54807700ec0028c5502c6003c01a85fd002a00846a88445023e396c22f842d007e267c3ed88bd01c21de430b403f82c6003c01a85fd00da3544222811f08be366c1f18b3306f201fc2e2879f088a047c22f8e5b0bfa01ac03680a31d2606a406f8ee90fb500ee1cf8cc2804f3804023401d844a04aa007c04f008635fc01f800f0076007466c8cb519021d340138cd2808700fc002804f18a500fe075803f075600ea01fc00f18ee00ec00e83df02d200140b785051891003e01f800f194a054401d801d07be00146288d7f1966395437486f5116d003e01d803f17e21bdc38e870d0322003c48e403f8076007470b803b006e1c4c002803f189e35fc01f803b006e1c4c02a801d196233441b4804c807f00140bf81ef1c9600fc62986611ee608ac7b48499082e11bc4998b511d6100fe01d8055003a00142928c510372312201dc0050076040c08a801d0086064406d8f9f02263d8401f4043800204c42948237000a040c1ef80990dfa1fd408980931ec2032c099813a80772edc0218bb1009e2ee41f0804507fa0e8c0538045007600f41b48043003a2ed40e98da50349013e000801c808b00145cd4043873a00ee5d780050089009e1ef8529003e365200ec01b003a335400d8cdb00a2006c013874d084e05e433489a3067a00ec02f81911905))) (q (q (ReplayFast.packedGroup 5 0x18f438d400d821600343fa8126801b0014017802900560074016800d025500be02e800a805b00ac091400d80fe000c00780050c6a03c4093846509823e7c263815d001900ae2188166805300ec0634001970a0002013cf7b0001009643280008043027c000401f87e2000200dc239000100660cd8000802b01a4000401381520002006c03707fd000601580011afe006a000c005001a00541f280af0162009c0078019001a00542d28033000200b40ac8e590dde1dbc1d5801302fa224400f401987fa003200ac02f0062058c0104001803200540198029004a00342328e6b015e009c07480370002015c06c802c805300340108071042600a2019c02f0061005600a800c805f07bc00d802b8756009600680b1001d008e11280488043003c0128035004e00841d5801b00461bc43e2893b09aa37ca011cd7f005a089468d40218042003c1d5801a804303ac000401186d600f2007c03f01910016002800f0022006c05883ab005d005605883a5007d004600780b1000a0104015802f074a0042007c00d000b02a4052800f178200cc0108005034e010a007c3ef0042003c312807b08ea371a007c0331d4a008408080050c0201040d38689050e1e6c00a8023008e13e4673800f0709011e0cc87c2808701a43cd868908ea26aa010c1a7096e11146c78101014a010423a81991781003e2698d8a800b02a400280a5088a003c0644005834e3bd401980a507de12d425b847508e619fc00280411522008477e80a9047e080c1cc8bc08043008400a806700ca016408c87ec800b069c7118043015202940648efd0466028420883ef096a118c7308691093e031c09180d7006e054c04186ed0dde1bfc3b78e2b091e04d43bf872702720b4c00280fd016a033c06881051ddd010e02081a7096e19fc03280671dea0a4408c860f08bd00ce0508041034e3bd402580a9008600cc01083ef01761a0434280510246010c026804f0152011c00b8045014a0324004c12b018e015c01b80090091014623b865e809f012c0d383ef0cf63bd402080ba809b012c0ee80a9009a12f408080410a1901361e2804b0066019c034843b10be026c0d0404b81523c5409340498a4e3c22021c0a91e2a010c093404782822cd40308106806702a478a8127034e3bd40ee81010082011c6738032808f01040d38ef503ba04046738046808b00740634033834e028405480171dea01040d58efd047204640ee8053014a01ec01980450462131c02483c508ee0e1407c8d8b096e15ec7294049834e3bd41f784b5042a03e405f816516cd011e0d38ef5008207740e28d8b06fd011624981e8808701040d38ef50202) (ReplayFast.packedGroup 3 0x3f40a58007132e13541c340018026005c095801f000603f40e18039000a03c400080d7029e00ec0638009019a00540038027001a30640c58023004215c40054009802600ec063800301fa000406b814f002e04ac00280f108ca070c01c80108003004c00280f108ca005c095800301fa070c01c803b018e0564000801101990006009800301fa00ec06381590032005c09580050386048402080250002001c00d80450a4e002441181191e2204ea007c013024d001e2c580070015003600b80448007042c093803b018e1fd4095802b0fea000c0078037000a0034348800b0b16131c09d803b1f3e0574044802d0de2)) (q (ReplayFast.packedGroup 1 0x2ac260806e801303ac007400383de003a000c00f0026048400081230012000c06b4009803e05da001c00f0026005c0958001024600ec06380050006) (ReplayFast.packedGroup 0 0x4c08580130002049400280f10006048c00485ab000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25756 : (runProg 6 (evenMask 217) (s25756,get4 s25756 0) p25756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h72 h80 h82 h85 h88 h102 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z5127,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R (R Z6979 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4302,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z5408,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z7340 u24 24) u88 88),Z2341,Z2341⟩,Z3251⟩,⟨⟨Z560,Z4504,Z560,Z560⟩,⟨Z1533,(R Z5691 u112 112),Z1533,Z1533⟩,⟨(R u52 (R u36 Z2650 36) 52),Z7756,(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,Z3432⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨(R (R Z1760 u100 100) u102 102),Z6540,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2854,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),(R Z5175 u112 112),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2152,(R (R Z7108 u24 24) u88 88),Z2152,Z2152⟩,(R u121 Z3137 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4354,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1401 27),Z5450,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R (R Z7635 u24 24) u88 88),Z2388,Z2388⟩,Z3272⟩,⟨⟨Z605,Z4540,Z605,Z605⟩,⟨Z1550,(R Z5799 u112 112),Z1550,Z1550⟩,(R u52 (R u36 Z2666 36) 52),Z3525⟩,⟨⟨(R u80 Z755 80),Z4716,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6756,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2887,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5218,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2198 108),Z7183,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3181⟩,⟨⟨(R u65 Z450 65),Z4410,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5505,Z1470,Z1470⟩,⟨Z2438,(R (R Z7657 u24 24) u88 88),Z2438,Z2438⟩,Z3294⟩,⟨⟨Z666,Z4616,Z666,Z666⟩,⟨(R u91 Z1586 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2776 u38 38),Z3615⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4979,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1898 101),Z6839,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4256,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1331 u18 18),(R Z5294 u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z7251,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,Z3204⟩,⟨⟨Z506,Z4454,Z506,Z506⟩,⟨Z1507,Z5595,Z1507,Z1507⟩,⟨(R u82 Z2585 82),(R (R Z7686 u24 24) u88 88),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3333⟩,⟨⟨(R u80 Z698 80),(R Z4658 u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1644 80),(R (R Z6462 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2806,Z3696⟩,⟨⟨(R u82 Z928 82),Z5082,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u101 Z1985 101),Z6909,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2973 121),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5135,Z989,Z989⟩,⟨(R u121 Z2102 121),Z6993,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4310,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1388 91),Z5414,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z7347,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3259⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4512,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1538,(R Z5734 u112 112),Z1538,Z1538⟩,⟨(R u52 Z2654 52),Z7774,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3439⟩,⟨⟨Z722,Z4692,Z722,Z722⟩,⟨Z1765,(R (R Z6719 u24 24) u88 88),Z1765,Z1765⟩,Z2858,Z3810⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1138 82),Z5179,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z2157 108),(R (R Z7113 u24 24) u88 88),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4362,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1421 91),Z5460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,(R (R Z7641 u24 24) u88 88),Z2401,Z2401⟩,Z3276⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4548,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1558 27),(R Z5843 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3569⟩,⟨⟨(R u80 Z760 80),Z4724,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u36 Z1831 36),Z6771,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2907 u88 88) u116 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4226 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,Z5235,Z1254,Z1254⟩,⟨(R u108 Z2205 108),(R (R Z7228 u24 24) u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3192⟩,⟨⟨Z472,Z4418,Z472,Z472⟩,⟨Z1489,Z5526,Z1489,Z1489⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7662 u24 24) u88 88),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3301⟩,⟨⟨Z671,Z4626,Z671,Z671⟩,⟨(R u91 Z1596 91),(R (R Z6056 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2784,Z3620⟩,⟨⟨(R u82 Z911 82),Z4997,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1903 101),Z6847,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2940 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4270,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1348 82),Z5323,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2291 37),Z7271,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3208⟩,⟨⟨Z510,Z4462,Z510,Z510⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨Z2594,Z7695,Z2594,Z2594⟩,Z3372⟩,⟨⟨Z702,(R Z4664 u112 112),Z702,Z702⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6484 u24 24) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2830,Z3724⟩,⟨⟨(R u82 Z932 82),Z5089,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1996 101),Z6921,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5145,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2117,Z7008,Z2117,Z2117⟩,(R Z3100 u116 116)⟩,⟨⟨Z320,Z4326,Z320,Z320⟩,⟨(R u91 Z1393 91),Z5432,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,Z7371,Z2365,Z2365⟩,Z3264⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4526 u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1542,Z5739,Z1542,Z1542⟩,⟨(R u52 Z2658 52),Z7806,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3447⟩,⟨⟨Z739,Z4700,Z739,Z739⟩,⟨(R Z1812 u100 100),Z6726,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2862,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5188,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2161,Z7118,Z2161,Z2161⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4374,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1425 91),Z5479,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R (R Z7646 u24 24) u88 88),Z2427,Z2427⟩,Z3280⟩,⟨⟨Z634,(R Z4596 u112 112),Z634,Z634⟩,⟨(R u27 Z1565 27),(R Z5850 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2738 101),Z3578⟩,⟨⟨(R u80 Z806 80),Z4732,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1882 37),(R (R Z6820 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2911 u88 88) u116 116),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4238,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5252,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z7233 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3196⟩,⟨⟨Z484,Z4434,Z484,Z484⟩,⟨(R Z1499 u85 85),Z5572,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3311 u112 112)⟩,⟨⟨Z679,Z4640,Z679,Z679⟩,⟨Z1606,(R (R Z6188 u24 24) u88 88),Z1606,Z1606⟩,Z2792,Z3661⟩,⟨⟨(R u82 Z918 82),(R Z5029 u112 112),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u37 Z1961 37),Z6858,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2946,Z4066⟩⟩,⟨⟨⟨Z141,(R Z4286 u112 112),Z141,Z141⟩,⟨(R u27 Z1365 27),Z5368,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),Z7282,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3219⟩,⟨⟨(R u27 Z522 27),Z4470,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1516,Z5643,Z1516,Z1516⟩,⟨Z2639,Z7735,Z2639,Z2639⟩,Z3378⟩,⟨⟨Z706,(R Z4670 u112 112),Z706,Z706⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6488 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2839,Z3747⟩,⟨⟨Z936,Z5100,Z936,Z936⟩,⟨(R u101 Z2000 101),Z6927,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5171,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2145 108),Z7022,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4344 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z5441,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7383,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3268⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4534,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1546,Z5748,Z1546,Z1546⟩,⟨(R u52 Z2662 52),Z7816,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3465⟩,⟨⟨(R u80 Z751 80),Z4708,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1817,Z6748,Z1817,Z1817⟩,(R u52 Z2870 52),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4194,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨(R Z2191 u44 44),Z7177,(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3174⟩,⟨⟨(R u65 Z437 65),(R Z4396 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),(R Z5493 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2432 u112 112),(R (R Z7651 u24 24) u88 88),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3284⟩,⟨⟨(R Z643 u5 5),Z4608,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1572 27),Z5865,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2764,Z3595⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4940,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1894 101),(R (R Z6826 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4248,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,(R Z5261 u112 112),Z1323,Z1323⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z7238,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,Z3200⟩,⟨⟨Z495,Z4446,Z495,Z495⟩,⟨Z1503,(R Z5591 u112 112),Z1503,Z1503⟩,⟨Z2573,(R (R Z7679 u24 24) u88 88),Z2573,Z2573⟩,(R Z3315 u112 112)⟩,⟨⟨Z689,(R Z4650 u112 112),Z689,Z689⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z6452 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R Z2802 u102 102),Z3670⟩,⟨⟨(R u82 Z924 82),Z5061,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1971 37),Z6901,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57),Z4076⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4294,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),Z5392,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R Z7334 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3240⟩,⟨⟨(R u91 Z554 91),(R Z4488 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1520,Z5674,Z1520,Z1520⟩,⟨(R Z2645 u116 116),Z7743,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3386⟩,⟨⟨(R u80 Z710 80),Z4676,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1712,(R (R Z6492 u24 24) u88 88),Z1712,Z1712⟩,Z2849,Z3756⟩,⟨⟨(R u91 Z970 91),(R Z5120 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6973 u24 24) u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4136,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),(R Z5131 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),(R (R Z6980 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4304,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5409,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R (R Z7341 u24 24) u88 88),Z2342,Z2342⟩,Z3252⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨Z1535,Z5699,Z1535,Z1535⟩,⟨(R u52 Z2651 52),Z7761,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3433⟩,⟨⟨Z715,Z4686,Z715,Z715⟩,⟨(R (R Z1761 u100 100) u102 102),Z6564,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2855,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4174,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),(R Z5176 u112 112),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2154 108),(R (R Z7109 u24 24) u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u72 Z383 72),Z4356,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z7637 u24 24) u88 88),Z2389,Z2389⟩,Z3273⟩,⟨⟨(R u108 Z606 108),Z4542,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1551,Z5807,Z1551,Z1551⟩,(R u52 (R u36 Z2667 36) 52),Z3563⟩,⟨⟨(R u80 Z757 80),Z4718,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u36 Z1825 36),Z6758,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2888,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4218,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5220,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2200 108),Z7186,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3186⟩,⟨⟨Z455,Z4412,Z455,Z455⟩,⟨Z1476,Z5506,Z1476,Z1476⟩,⟨Z2443,(R (R Z7658 u24 24) u88 88),Z2443,Z2443⟩,Z3295⟩,⟨⟨Z668,Z4618,Z668,Z668⟩,⟨(R u91 Z1590 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2777 u38 38),Z3616⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4984 u112 112),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1899 101),Z6840,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2937 121),Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1344 82),(R Z5295 u112 112),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2276,Z7264,Z2276,Z2276⟩,Z3205⟩,⟨⟨Z507,Z4456,Z507,Z507⟩,⟨Z1508,Z5596,Z1508,Z1508⟩,⟨(R u82 Z2586 82),(R (R Z7687 u24 24) u88 88),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3337⟩,⟨⟨(R u80 Z699 80),(R Z4659 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u80 Z1648 80),(R (R Z6464 u24 24) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2815,Z3716⟩,⟨⟨(R u82 Z929 82),Z5083,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1986 101),Z6911,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2974 121),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z999 52),Z5136,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2106 121),Z6995,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u72 Z287 72),Z4312,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1389 91),Z5426,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z7348,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3260⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4518,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1539,(R Z5735 u112 112),Z1539,Z1539⟩,⟨(R u52 (R u36 Z2655 36) 52),Z7786,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3441⟩,⟨⟨Z724,Z4694,Z724,Z724⟩,⟨(R u36 Z1773 36),Z6721,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2859,Z3811⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1139 82),Z5180,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u108 Z2158 108),(R (R Z7115 u24 24) u88 88),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4364,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1422 91),Z5461,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,(R (R Z7642 u24 24) u88 88),Z2404,Z2404⟩,Z3277⟩,⟨⟨Z621,Z4550,Z621,Z621⟩,⟨(R u27 Z1559 27),(R Z5847 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2729 101),Z3570⟩,⟨⟨Z770,Z4726,Z770,Z770⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6773,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2908 u88 88) u116 116),Z3873⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4228 u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5240 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,(R (R Z7229 u24 24) u88 88),Z2207,Z2207⟩,Z3193⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨(R Z1494 u85 85),Z5529,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2490 57),(R (R Z7664 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨Z676,Z4630,Z676,Z676⟩,⟨(R u91 Z1597 91),Z6070,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2786,Z3637⟩,⟨⟨(R u82 Z913 82),Z4999,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6848,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u121 Z2941 121),Z4054⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4272,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1350 82),Z5335,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2304 101),Z7278,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3209⟩,⟨⟨Z511,Z4464,Z511,Z511⟩,⟨Z1513,(R Z5634 u112 112),Z1513,Z1513⟩,⟨(R u52 Z2600 52),Z7696,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3373⟩,⟨⟨Z703,(R Z4666 u112 112),Z703,Z703⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6485 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2833,Z3742⟩,⟨⟨(R u82 Z933 82),Z5090,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1997 101),Z6922,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1044 21),Z5146,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2135,Z7010,Z2135,Z2135⟩,Z3105⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4328,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨Z2374,Z7372,Z2374,Z2374⟩,Z3265⟩,⟨⟨(R u80 Z592 80),(R Z4528 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1543,Z5741,Z1543,Z1543⟩,⟨(R u52 (R u36 Z2659 36) 52),Z7807,(R u52 (R u36 Z2659 36) 52),(R u52 (R u36 Z2659 36) 52)⟩,Z3449⟩,⟨⟨Z744,Z4702,Z744,Z744⟩,⟨(R Z1813 u100 100),Z6731,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u52 Z2864 52),Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨Z2163,Z7132,Z2163,Z2163⟩,Z3166⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4378,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1426 91),(R Z5490 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u112 112),(R (R Z7647 u24 24) u88 88),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3281⟩,⟨⟨(R Z639 u5 5),Z4598,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1566 27),(R Z5851 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2740 101),Z3589⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4909,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1883 37),(R (R Z6821 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2915 57),Z3879⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4242,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5253,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),(R (R Z7235 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3197⟩,⟨⟨Z488,Z4436,Z488,Z488⟩,⟨Z1500,Z5574,Z1500,Z1500⟩,⟨Z2537,(R (R Z7675 u24 24) u88 88),Z2537,Z2537⟩,Z3312⟩,⟨⟨Z680,Z4642,Z680,Z680⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6246 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2794,Z3663⟩,⟨⟨(R u82 Z920 82),(R Z5039 u112 112),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1962 37),Z6860,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2947 57),Z4070⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4288 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z1372 27),Z5369,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),Z7285,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3233⟩,⟨⟨(R u27 Z531 27),Z4478,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1517,(R Z5656 u112 112),Z1517,Z1517⟩,⟨(R Z2641 u116 116),Z7736,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3380⟩,⟨⟨Z707,(R Z4671 u112 112),Z707,Z707⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6489 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2840,Z3749⟩,⟨⟨(R u27 Z941 27),(R Z5108 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2009,Z6931,Z2009,Z2009⟩,(R u121 Z2982 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5172 u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z2147 108),Z7026,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u72 Z332 72),Z4346,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1398 27),Z5442,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z7387,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3269⟩,⟨⟨(R u80 Z602 80),Z4536,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1547,Z5749,Z1547,Z1547⟩,(R u52 (R u36 Z2663 36) 52),Z3517⟩,⟨⟨(R u80 Z752 80),Z4710,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u36 Z1819 36),(R (R Z6752 u24 24) u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 Z2871 52),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4198,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,(R Z5201 u112 112),Z1194,Z1194⟩,⟨(R Z2193 u44 44),Z7178,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3175⟩,⟨⟨(R u65 Z441 65),Z4398,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1430 91),Z5499,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2433 u112 112),(R (R Z7652 u24 24) u88 88),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3288⟩,⟨⟨Z650,Z4610,Z650,Z650⟩,⟨(R u91 Z1580 91),Z5869,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2768,Z3596⟩,⟨⟨(R u80 Z815 80),Z4948,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1895 101),(R (R Z6827 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4250,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1328 u18 18),(R Z5278 u112 112),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7242,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3201⟩,⟨⟨Z497,Z4448,Z497,Z497⟩,⟨Z1504,Z5592,Z1504,Z1504⟩,⟨(R u82 Z2574 82),(R (R Z7680 u24 24) u88 88),(R u82 Z2574 82),(R u82 Z2574 82)⟩,(R Z3316 u112 112)⟩,⟨⟨Z690,(R Z4652 u112 112),Z690,Z690⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6454 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R Z2803 u102 102),Z3689⟩,⟨⟨(R u82 Z925 82),Z5065,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 Z1972 37),(R (R Z6905 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57),Z4078⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4296,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),Z5393,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R Z7335 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3245⟩,⟨⟨(R u91 Z555 91),Z4490,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,Z5675,Z1527,Z1527⟩,⟨Z2646,Z7746,Z2646,Z2646⟩,Z3388⟩,⟨⟨(R u80 Z711 80),Z4678,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u36 Z1726 36),Z6516,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2850,Z3758⟩,⟨⟨(R u91 Z971 91),Z5123,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u72 Z2047 72),(R (R Z6974 u24 24) u88 88),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u57 (R u27 Z3014 27) 57),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),Z5133,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2096 121),(R (R Z6981 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4306,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),Z5411,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,(R (R Z7342 u24 24) u88 88),Z2345,Z2345⟩,Z3257⟩,⟨⟨Z579,Z4508,Z579,Z579⟩,⟨Z1536,Z5705,Z1536,Z1536⟩,⟨(R u52 Z2652 52),Z7770,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3434⟩,⟨⟨Z716,Z4688,Z716,Z716⟩,⟨(R Z1762 u100 100),Z6572,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2856,Z3764⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4175,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),(R Z5177 u112 112),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2155 108),(R (R Z7110 u24 24) u88 88),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4358,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1403 27),Z5455,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z7638 u24 24) u88 88),Z2392,Z2392⟩,Z3274⟩,⟨⟨(R u80 Z608 80),Z4544,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1552,Z5814,Z1552,Z1552⟩,(R u37 Z2703 37),Z3564⟩,⟨⟨(R u80 Z758 80),Z4720,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6759,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2893,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4220,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1199 u88 88),Z5223,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2201 108),Z7187,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3187⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨Z1477,Z5507,Z1477,Z1477⟩,⟨Z2449,(R (R Z7659 u24 24) u88 88),Z2449,Z2449⟩,Z3297⟩,⟨⟨Z669,Z4620,Z669,Z669⟩,⟨(R u91 Z1591 91),Z5998,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2778 u38 38),Z3618⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4993,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1901 101),Z6842,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2938 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4262,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,(R Z5296 u112 112),Z1345,Z1345⟩,⟨(R u37 Z2278 37),Z7266,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3206⟩,⟨⟨Z508,Z4458,Z508,Z508⟩,⟨Z1509,(R Z5601 u112 112),Z1509,Z1509⟩,⟨(R u82 Z2587 82),Z7688,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3339⟩,⟨⟨(R u80 Z700 80),(R Z4660 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u80 Z1651 80),(R (R Z6476 u24 24) u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2827,Z3718⟩,⟨⟨(R u82 Z930 82),Z5084,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1987 101),Z6916,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2975 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1018 82),(R Z5141 u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2109 121),Z7001,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z298 u102 102),Z4318,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1390 91),Z5428,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z7354,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3262⟩,⟨⟨(R Z589 u44 44),Z4520,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1540,(R Z5736 u112 112),Z1540,Z1540⟩,⟨(R u52 Z2656 52),Z7803,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3443⟩,⟨⟨Z735,Z4696,Z735,Z735⟩,⟨Z1791,Z6723,Z1791,Z1791⟩,(R u52 Z2860 52),Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1140 82),Z5184,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u108 Z2159 108),(R (R Z7116 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u72 Z392 72),Z4366,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1423 91),Z5462,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R (R Z7643 u24 24) u88 88),Z2420,Z2420⟩,Z3278⟩,⟨⟨Z622,Z4552,Z622,Z622⟩,⟨(R u27 Z1560 27),(R Z5848 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2732 101),Z3572⟩,⟨⟨Z776,Z4728,Z776,Z776⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z6818 u24 24) u88 88),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R Z2909 u88 88),Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5249,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,(R (R Z7230 u24 24) u88 88),Z2211,Z2211⟩,Z3194⟩,⟨⟨Z478,Z4426,Z478,Z478⟩,⟨(R Z1495 u85 85),Z5538,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7665 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨Z677,Z4634,Z677,Z677⟩,⟨(R u91 Z1598 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2788,Z3641⟩,⟨⟨(R u82 Z914 82),Z5000,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u37 Z1959 37),Z6850,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2943 121),Z4056⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4278,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1353 82),Z5347,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2307 101),Z7280,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3210⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1514,(R Z5636 u112 112),Z1514,Z1514⟩,⟨Z2620,Z7703,Z2620,Z2620⟩,Z3375⟩,⟨⟨Z704,(R Z4667 u112 112),Z704,Z704⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6486 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2834,Z3743⟩,⟨⟨(R u82 Z934 82),Z5091,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1998 101),Z6924,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1057 21),Z5147,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2136,Z7011,Z2136,Z2136⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4334,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),(R Z5436 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2376 u102 102) u112 112),Z7374,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3266⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨Z1544,Z5743,Z1544,Z1544⟩,⟨(R u52 Z2660 52),Z7809,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3454⟩,⟨⟨(R Z745 u16 16),Z4704,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1814 u100 100),(R (R Z6736 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u52 Z2865 52),Z3835⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨(R u21 Z1160 21),Z5190,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2168,Z7136,Z2168,Z2168⟩,Z3172⟩,⟨⟨(R u1 Z411 1),Z4390,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R Z5491 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u112 112),(R (R Z7649 u24 24) u88 88),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3282⟩,⟨⟨(R Z640 u5 5),Z4602,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1570 27),(R Z5852 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2753,Z3591⟩,⟨⟨(R u80 Z809 80),(R Z4914 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1885 37),(R (R Z6823 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2918 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4244,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5255,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z7236 u24 24) u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3198⟩,⟨⟨Z491,(R Z4442 u112 112),Z491,Z491⟩,⟨Z1501,Z5578,Z1501,Z1501⟩,⟨Z2541,(R (R Z7676 u24 24) u88 88),Z2541,Z2541⟩,(R Z3313 u112 112)⟩,⟨⟨Z681,Z4646,Z681,Z681⟩,⟨(R Z1628 u24 24),Z6276,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2797,Z3666⟩,⟨⟨(R u82 Z921 82),(R Z5040 u112 112),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1969 37),Z6862,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57),Z4072⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4290,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1377 27),Z5385,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R Z7332 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3234⟩,⟨⟨(R u91 Z544 91),Z4482,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,Z5659,Z1518,Z1518⟩,⟨(R Z2642 u116 116),Z7740,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3382⟩,⟨⟨(R u80 Z708 80),(R Z4672 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6490 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2841,Z3750⟩,⟨⟨(R u27 Z954 27),Z5115,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2011,(R (R Z6971 u24 24) u88 88),Z2011,Z2011⟩,Z2998,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4168,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5173 u112 112),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2148,(R (R Z7041 u24 24) u88 88),Z2148,Z2148⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z334 72),Z4350,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7633 u24 24) u88 88),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3270⟩,⟨⟨(R u80 Z603 80),Z4538,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1548,Z5750,Z1548,Z1548⟩,(R u52 (R u36 Z2664 36) 52),Z3519⟩,⟨⟨(R u80 Z753 80),Z4712,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6754,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2873,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4202,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5209,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2195 u44 44),Z7180,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3178⟩,⟨⟨(R u65 Z443 65),Z4402,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,Z5503,Z1446,Z1446⟩,⟨Z2434,(R (R Z7654 u24 24) u88 88),Z2434,Z2434⟩,Z3291⟩,⟨⟨Z663,Z4612,Z663,Z663⟩,⟨(R u91 Z1584 91),Z5870,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2771,Z3613⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4964,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1896 101),(R (R Z6828 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),Z3891⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1329 u18 18),(R Z5285 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7248,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3202⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1505,Z5593,Z1505,Z1505⟩,⟨(R u82 Z2577 82),(R (R Z7681 u24 24) u88 88),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3326⟩,⟨⟨Z691,(R Z4654 u112 112),Z691,Z691⟩,⟨(R u80 Z1635 80),(R (R Z6456 u24 24) u88 88),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2804 u102 102),Z3690⟩,⟨⟨(R u82 Z926 82),(R Z5066 u112 112),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u37 Z1973 37),Z6906,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2955 57),Z4086⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4298,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),(R Z5398 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R (R Z7337 u24 24) u88 88),Z2325,Z2325⟩,Z3246⟩,⟨⟨(R u91 Z557 91),Z4494,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1528,(R Z5689 u112 112),Z1528,Z1528⟩,⟨(R u52 Z2648 52),Z7747,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3390⟩,⟨⟨(R u80 Z712 80),Z4680,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1737 u38 38),Z6536,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2852,Z3759⟩,⟨⟨(R u91 Z973 91),Z5124,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u112 112),(R (R Z6976 u24 24) u88 88),(R (R (R Z2058 u100 100) u102 102) u112 112),(R (R (R Z2058 u100 100) u102 102) u112 112)⟩,(R u57 (R u27 Z3015 27) 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4140,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z5134,Z985,Z985⟩,⟨(R u121 Z2100 121),Z6986,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4308,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z5412,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z7343,Z2348,Z2348⟩,Z3258⟩,⟨⟨(R Z586 u16 16),Z4510,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1537,(R Z5718 u112 112),Z1537,Z1537⟩,⟨(R u52 (R u36 Z2653 36) 52),Z7773,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,Z3437⟩,⟨⟨Z717,Z4690,Z717,Z717⟩,⟨(R Z1763 u102 102),Z6618,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2857,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4176,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z5178,Z1115,Z1115⟩,⟨(R u108 Z2156 108),(R (R Z7112 u24 24) u88 88),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u72 Z386 72),Z4360,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1404 27),(R Z5457 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2395,(R (R Z7640 u24 24) u88 88),Z2395,Z2395⟩,Z3275⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4546,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1554 27),Z5828,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3566⟩,⟨⟨(R u80 Z759 80),Z4722,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z6767 u24 24) u88 88),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2899,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4222,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1200 u85 85),(R Z5228 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2203 108),(R (R Z7227 u24 24) u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3188⟩,⟨⟨Z471,Z4416,Z471,Z471⟩,⟨Z1483,Z5508,Z1483,Z1483⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7661 u24 24) u88 88),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3299⟩,⟨⟨Z670,(R Z4622 u112 112),Z670,Z670⟩,⟨(R u91 Z1592 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2779 u38 38),Z3619⟩,⟨⟨(R u82 Z910 82),(R Z4995 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 Z1902 101),Z6843,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2939 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4266,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1347 82),Z5322,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2285 37),Z7267,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3207⟩,⟨⟨Z509,Z4460,Z509,Z509⟩,⟨Z1511,Z5604,Z1511,Z1511⟩,⟨(R Z2588 u116 116),Z7691,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3341⟩,⟨⟨(R u80 Z701 80),(R Z4662 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1654 u88 88),(R (R Z6482 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2829,Z3722⟩,⟨⟨(R u82 Z931 82),Z5085,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1995 101),(R (R Z6920 u24 24) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1029 82),Z5144,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2112,Z7004,Z2112,Z2112⟩,(R u108 Z3097 108)⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨(R u91 Z1391 91),Z5431,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),Z7356,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3263⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4522,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1541,(R Z5737 u112 112),Z1541,Z1541⟩,⟨(R u52 (R u36 Z2657 36) 52),Z7805,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3446⟩,⟨⟨Z738,Z4698,Z738,Z738⟩,⟨Z1811,Z6725,Z1811,Z1811⟩,Z2861,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4183,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z5187,Z1141,Z1141⟩,⟨Z2160,(R (R Z7117 u24 24) u88 88),Z2160,Z2160⟩,Z3155⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4370,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2425,(R (R Z7644 u24 24) u88 88),Z2425,Z2425⟩,Z3279⟩,⟨⟨Z628,(R Z4594 u112 112),Z628,Z628⟩,⟨(R u27 Z1564 27),(R Z5849 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2734 101),Z3575⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4730,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1879 37),(R (R Z6819 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2910 u88 88) u116 116),Z3875⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4234,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5251 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,(R (R Z7232 u24 24) u88 88),Z2222,Z2222⟩,Z3195⟩,⟨⟨Z481,Z4428,Z481,Z481⟩,⟨(R Z1498 u85 85),(R Z5568 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),(R (R Z7666 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3308⟩,⟨⟨Z678,Z4638,Z678,Z678⟩,⟨Z1603,(R (R Z6187 u24 24) u88 88),Z1603,Z1603⟩,Z2790,Z3642⟩,⟨⟨(R u82 Z916 82),(R Z5005 u112 112),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u37 Z1960 37),Z6857,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2945 121),Z4058⟩⟩,⟨⟨⟨Z139,Z4282,Z139,Z139⟩,⟨Z1356,Z5348,Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z7281,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩,⟨⟨(R u27 Z518 27),Z4468,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1515,(R Z5637 u112 112),Z1515,Z1515⟩,⟨Z2632,Z7733,Z2632,Z2632⟩,Z3376⟩,⟨⟨Z705,(R Z4668 u112 112),Z705,Z705⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6487 u24 24) u88 88),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2837,Z3746⟩,⟨⟨(R u82 Z935 82),Z5098,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1999 101),Z6926,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4163 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5165 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z2144 108),Z7015,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4342 u112 112),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),Z5439,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7376,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3267⟩,⟨⟨(R u80 Z596 80),Z4532,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1545,Z5747,Z1545,Z1545⟩,⟨(R u52 (R u36 Z2661 36) 52),Z7810,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3463⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1815 u100 100),Z6739,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2867,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4190,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1164 21),Z5191,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2170,(R (R Z7176 u24 24) u88 88),Z2170,Z2170⟩,Z3173⟩,⟨⟨(R u65 Z434 65),(R Z4394 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),(R Z5492 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2431 u112 112),(R (R Z7650 u24 24) u88 88),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3283⟩,⟨⟨(R Z642 u5 5),Z4604,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1571 27),Z5863,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2755,Z3593⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4930 u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6824 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4246,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R (R Z7237 u24 24) u88 88),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3199⟩,⟨⟨Z492,(R Z4444 u112 112),Z492,Z492⟩,⟨Z1502,Z5587,Z1502,Z1502⟩,⟨(R u52 Z2553 52),(R (R Z7677 u24 24) u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3314 u112 112)⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨(R Z1629 u16 16),(R (R Z6450 u24 24) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2800 u102 102),Z3668⟩,⟨⟨(R u82 Z922 82),Z5047,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1970 37),(R (R Z6889 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57),Z4074⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4292,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1378 91),Z5386,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z7333 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3239⟩,⟨⟨(R u91 Z550 91),(R Z4486 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1519,Z5661,Z1519,Z1519⟩,⟨(R Z2644 u116 116),Z7742,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3384⟩,⟨⟨(R u80 Z709 80),Z4674,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6491 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2847,Z3752⟩,⟨⟨(R u91 Z967 91),Z5116,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z2028 36),(R (R Z6972 u24 24) u88 88),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u57 (R u27 Z3003 27) 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z5174 u112 112),Z1095,Z1095⟩,⟨Z2150,(R (R Z7107 u24 24) u88 88),Z2150,Z2150⟩,(R u121 Z3136 121)⟩,⟨⟨Z352,Z4352,Z352,Z352⟩,⟨(R u27 Z1400 27),(R Z5447 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R (R Z7634 u24 24) u88 88),Z2382,Z2382⟩,Z3271⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4539,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1549,Z5751,Z1549,Z1549⟩,(R u52 Z2665 52),Z3524⟩,⟨⟨(R u80 Z754 80),Z4714,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u36 Z1822 36),Z6755,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 Z2876 52),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5211,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2197 108),Z7182,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3180⟩,⟨⟨(R u65 Z447 65),Z4408,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1455 21),Z5504,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2437,(R (R Z7655 u24 24) u88 88),Z2437,Z2437⟩,Z3292⟩,⟨⟨Z665,Z4614,Z665,Z665⟩,⟨(R u91 Z1585 91),Z5871,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2774 u38 38),Z3614⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4975,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1897 101),Z6833,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2934 121),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,(R Z5292 u112 112),Z1330,Z1330⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z7249,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,Z3203⟩,⟨⟨Z504,Z4452,Z504,Z504⟩,⟨Z1506,Z5594,Z1506,Z1506⟩,⟨Z2584,(R (R Z7685 u24 24) u88 88),Z2584,Z2584⟩,Z3331⟩,⟨⟨(R Z694 u16 16),(R Z4656 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z6458 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R Z2805 u102 102),Z3694⟩,⟨⟨(R u82 Z927 82),Z5072,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1974 37),Z6907,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2956 57),Z4090⟩⟩,⟨⟨⟨Z247,Z4300,Z247,Z247⟩,⟨(R u91 Z1382 91),(R Z5399 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R (R Z7338 u24 24) u88 88),Z2329,Z2329⟩,Z3247⟩,⟨⟨(R u91 Z558 91),Z4502,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1530,(R Z5690 u112 112),Z1530,Z1530⟩,⟨(R u52 Z2649 52),Z7754,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3415⟩,⟨⟨(R u80 Z713 80),Z4682,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6538,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2853,Z3760⟩,⟨⟨(R u91 Z977 91),Z5125,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2064,(R (R Z6977 u24 24) u88 88),Z2064,Z2064⟩,(R u121 (R u91 Z3029 91) 121),Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25756 ok25756)
