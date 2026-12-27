import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s9969 : Store4 := (node (node (node (node (node (lf 57349) (lf 8389501021) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 3211631) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362559541) (lf 9529720846) (lf 4362559541) (lf 4362559541)) (node (lf 59930162274341) (lf 1048668) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 7315267629) (lf 1135032463510175844) (lf 7315267629) (lf 7315267629)) (node (lf 106115624272048) (lf 9932881940) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925227) (lf 81370840547348) (lf 1925227) (lf 1925227))) (node (node (lf 2214715405) (lf 3391797) (lf 2214715405) (lf 2214715405)) (node (lf 7449485359) (lf 15436021862) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 11006410788) (lf 1925315) (lf 1925315)) (lf 130307833233580)) (node (node (lf 1286173) (lf 3260747) (lf 1286173) (lf 1286173)) (node (lf 1466531) (lf 16577822828) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 573508) (lf 64327672045637) (lf 64327672045637)) (lf 1859763))) (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 3309935) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 9530212366) (lf 12953575599) (lf 12953575599)) (node (lf 134155788370084) (lf 1048670) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 4764917767) (lf 3211535) (lf 4764917767) (lf 4764917767)) (node (lf 892973) (lf 15435874328) (lf 892973) (lf 892973)) (node (lf 565315) (lf 9933160468) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 90166262267940) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 12013649934) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315497029) (lf 11006705700) (lf 7315497029) (lf 7315497029)) (lf 13503584176538450182222)) (node (node (lf 51129505521677) (lf 3195229) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515699) (lf 9395503116) (lf 1515699) (lf 1515699)) (node (lf 2056411) (lf 15838576708) (lf 2056411) (lf 2056411)) (lf 2023655))) (node (node (node (lf 873787397950718084) (lf 140204243271870) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 3219847) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325179) (lf 130851414065166) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 130857722298476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887797121271134789636) (lf 3178789) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3020201997) (lf 11275272232) (lf 3020201997) (lf 3020201997)) (node (lf 11953868503918561476612) (lf 573472) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13429788191944845590604) (lf 129750962896988) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 98966516703378) (lf 3342661) (lf 98966516703378) (lf 98966516703378)) (node (lf 3288719405) (lf 12013928496) (lf 3288719405) (lf 3288719405)) (node (lf 7315496973) (lf 11811717168) (lf 7315496973) (lf 7315496973)) (lf 139654017663206)) (node (node (lf 6241361933) (lf 3211615) (lf 6241361933) (lf 6241361933)) (node (lf 1466535) (lf 9395814412) (lf 1466535) (lf 1466535)) (node (lf 12839492372788570325020) (lf 770118) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 16980598971))) (node (node (node (lf 2483200005) (lf 1729453183866994752) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966160048162) (lf 13087506460) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1581121) (lf 96766955749396) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 738668412804562958) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961593105864873598982) (lf 3162411) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 876621) (lf 15838576672) (lf 876621) (lf 876621)) (lf 110016824868412175078228012)) (node (node (lf 10671595667) (lf 3293511) (lf 10671595667) (lf 10671595667)) (node (lf 105564995944616) (lf 2023518) (lf 105564995944616) (lf 105564995944616)) (node (lf 7449862223) (lf 11812012080) (lf 7449862223) (lf 7449862223)) (lf 2056437)) (node (node (lf 4362346521) (lf 3178861) (lf 4362346521) (lf 4362346521)) (node (lf 3825639449) (lf 129751768203276) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 770140) (lf 1876069) (lf 1876069)) (lf 2072701)))) (node (node (node (node (lf 286727) (lf 16980590836) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 3244399) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389091381) (lf 90169483231246) (lf 8389091381) (lf 8389091381)) (node (lf 130307497681061) (lf 852062) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11074183301) (lf 3260685) (lf 11074183301) (lf 11074183301)) (node (lf 368677) (lf 1597560) (lf 368677) (lf 368677)) (node (lf 12953567416) (lf 9932963860) (lf 12953567416) (lf 12953567416)) (node (lf 7449976939) (lf 81372451160084) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288457229) (lf 3326269) (lf 3288457229) (lf 3288457229)) (node (lf 7449468943) (lf 139653412798566) (lf 7449468943) (lf 7449468943)) (node (lf 1925339) (lf 11006427172) (lf 1925339) (lf 1925339)) (lf 138554371817644)) (node (node (lf 2214830101) (lf 3293515) (lf 2214830101) (lf 2214830101)) (node (lf 3557072917) (lf 15973376110) (lf 3557072917) (lf 3557072917)) (node (lf 51132995510293) (lf 753732) (lf 51132995510293) (lf 51132995510293)) (lf 9224480056518695862450))) (node (node (node (lf 1204359) (lf 70927023726687) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 3342703) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 9530228750) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 15838576744) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 98967321215016) (lf 7315234829) (lf 7315234829)) (node (lf 581699) (lf 11006148640) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 90168544165924) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220755) (lf 3227973) (lf 1220755) (lf 1220755)) (node (lf 131403384938639) (lf 12013699092) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 129753378816036) (lf 5167947789) (lf 5167947789)) (lf 13503516619794991923246)) (node (node (lf 6241394717) (lf 3244381) (lf 6241394717) (lf 6241394717)) (node (lf 1564857) (lf 90169349013516) (lf 1564857) (lf 1564857)) (node (lf 12839352759550854397980) (lf 15972810820) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 17114833147))) (node (node (node (lf 1409392645) (lf 70927023841401) (lf 1409392645) (lf 1409392645)) (node (lf 96768366002340) (lf 3277185) (lf 96768366002340) (lf 96768366002340)) (node (lf 12819226783) (lf 9530507278) (lf 12819226783) (lf 12819226783)) (node (lf 135255434215590) (lf 15838740588) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10470137988) (lf 3195173) (lf 10470137988) (lf 10470137988)) (node (lf 7315234853) (lf 126455917625396) (lf 7315234853) (lf 7315234853)) (node (lf 11953940561512599404548) (lf 753696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788191944845590572) (lf 8590786654) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 98966046916740) (lf 3162439) (lf 98966046916740) (lf 98966046916740)) (node (lf 106114751783085) (lf 1466436) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 11811733552) (lf 6375989319) (lf 6375989319)) (lf 131407344877742)) (node (node (lf 10537312397) (lf 3318163) (lf 10537312397) (lf 10537312397)) (node (lf 1466519) (lf 9395994636) (lf 1466519) (lf 1466519)) (node (lf 69825364451359) (lf 15838576710) (lf 69825364451359) (lf 69825364451359)) (lf 17114816747))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965354530) (lf 13087703092) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 4362477601) (lf 9932668948) (lf 4362477601) (lf 4362477601)) (node (lf 66527500754985) (lf 738671707312914452) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10604372102) (lf 3195179) (lf 10604372102) (lf 10604372102)) (node (lf 130304007577741) (lf 15435874388) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 15972810784) (lf 876635) (lf 876635)) (lf 13429788191944442740780)) (node (node (lf 119857371906194) (lf 3162443) (lf 119857371906194) (lf 119857371906194)) (node (lf 434227) (lf 1466472) (lf 434227) (lf 434227)) (node (lf 6375989263) (lf 129754184122416) (lf 6375989263) (lf 6375989263)) (lf 2007267)) (node (node (lf 1335331) (lf 3244397) (lf 1335331) (lf 1335331)) (node (lf 12953526453) (lf 130851279847436) (lf 12953526453) (lf 12953526453)) (node (lf 59930430971973) (lf 852060) (lf 59930430971973) (lf 59930430971973)) (lf 70926889492573)))) (node (node (node (node (lf 1106053) (lf 16980590828) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 3260783) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11658900736126092673052) (lf 96766553096206) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 134706081079461) (lf 15838576734) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 16913031292) (lf 7315234853) (lf 7315234853)) (node (lf 12953567408) (lf 129752305074196) (lf 12953567408) (lf 12953567408)) (node (lf 893035) (lf 90168543707168) (lf 893035) (lf 893035))) (node (node (lf 3288604687) (lf 3350935) (lf 3288604687) (lf 3288604687)) (node (lf 97318524477583) (lf 12013633548) (lf 97318524477583) (lf 97318524477583)) (node (lf 15705260226) (lf 11006607396) (lf 15705260226) (lf 15705260226)) (lf 138554371768492)) (node (node (lf 51129505521685) (lf 3342667) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568007182266614972436) (lf 78074720927756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376104027) (lf 770116) (lf 6376104027) (lf 6376104027)) (lf 16980549813))) (node (node (node (lf 1597575) (lf 140204511772910) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 3252619) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114341567) (lf 9530310670) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156708) (lf 15972810856) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 11208351879) (lf 3326223) (lf 11208351879) (lf 11208351879)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (node (lf 1728707) (lf 11811553312) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 6980091972) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161191059) (lf 3260741) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664227982) (lf 1466400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315628109) (lf 130852890460196) (lf 7315628109) (lf 7315628109)) (lf 13503584176538449985582)) (node (node (lf 51129237020685) (lf 3277149) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515687) (lf 96766418878476) (lf 1515687) (lf 1515687)) (node (lf 12839492372788972978204) (lf 1048644) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 16980599019))) (node (node (node (lf 2483134469) (lf 70927023808577) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513444) (lf 125357412614168) (lf 101166412513444) (lf 101166412513444)) (node (lf 17114325167) (lf 9932374036) (lf 17114325167) (lf 17114325167)) (node (lf 135255904018598) (lf 15972958318) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 11543879812) (lf 3309861) (lf 11543879812) (lf 11543879812)) (node (lf 7315234829) (lf 9298185939426093072448) (lf 7315234829) (lf 7315234829)) (node (lf 97926681115943859833552900) (lf 770080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13429720636300764741676)) (node (node (lf 98966516703364) (lf 3211591) (lf 98966516703364) (lf 98966516703364)) (node (lf 97318457409704) (lf 1466460) (lf 97318457409704) (lf 97318457409704)) (node (lf 7449731143) (lf 11811913776) (lf 7449731143) (lf 7449731143)) (lf 139654017663150)) (node (node (lf 10537304204) (lf 3178857) (lf 10537304204) (lf 10537304204)) (node (lf 1564839) (lf 9396011020) (lf 1564839) (lf 1564839)) (node (lf 12913288357382577569822) (lf 15972810822) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 17114816731))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 13087752250) (lf 1417261) (lf 1417261)) (node (lf 8657575969) (lf 9932685332) (lf 8657575969) (lf 8657575969)) (node (lf 66527500738601) (lf 738671709057744916) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11678113926) (lf 3309867) (lf 11678113926) (lf 11678113926)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328519692063703106) (lf 1048608) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 139104127639781)) (node (node (lf 119859250954386) (lf 3195211) (lf 119859250954386) (lf 119859250954386)) (node (lf 1482931) (lf 2023528) (lf 1482931) (lf 1482931)) (node (lf 7449731087) (lf 130853695766576) (lf 7449731087) (lf 7449731087)) (lf 2007219)) (node (node (lf 303139) (lf 3309933) (lf 303139) (lf 303139)) (node (lf 12953526441) (lf 9396289548) (lf 12953526441) (lf 12953526441)) (node (lf 59930430971941) (lf 15838576732) (lf 59930430971941) (lf 59930430971941)) (lf 8658067565)))) (node (node (node (node (lf 1204357) (lf 16980541676) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 3285391) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 9530015758) (lf 12953575611) (lf 12953575611)) (node (lf 129757741858980) (lf 15972810846) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 4764852231) (lf 3326221) (lf 4764852231) (lf 4764852231)) (node (lf 368653) (lf 17047249022) (lf 368653) (lf 368653)) (node (lf 12953518256) (lf 130851816718356) (lf 12953518256) (lf 12953518256)) (node (lf 909419) (lf 129750962896928) (lf 909419) (lf 909419))) (node (node (lf 3288604685) (lf 3178821) (lf 3288604685) (lf 3288604685)) (node (lf 105015240155279) (lf 16577036300) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241755205) (lf 11006623780) (lf 6241755205) (lf 6241755205)) (lf 1957999)) (node (node (lf 2214830093) (lf 3178845) (lf 2214830093) (lf 2214830093)) (node (lf 101716973625493) (lf 81373255860236) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 852036) (lf 1794259) (lf 1794259)) (lf 2089207))) (node (node (node (lf 1597587) (lf 140204511772862) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 3187075) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325087) (lf 129751902421006) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1048680) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3408153) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 126455112319016) (lf 7315267629) (lf 7315267629)) (node (lf 1859779) (lf 557088) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 8590704708) (lf 1941613) (lf 1941613))) (node (node (lf 85771907383428) (lf 3293509) (lf 85771907383428) (lf 85771907383428)) (node (lf 1450033) (lf 2023456) (lf 1450033) (lf 1450033)) (node (lf 6241755149) (lf 11006902308) (lf 6241755149) (lf 6241755149)) (lf 110621361574202983892762670)) (node (node (lf 6241361941) (lf 3293533) (lf 6241361941) (lf 6241361941)) (node (lf 1564851) (lf 9395798028) (lf 1564851) (lf 1564851)) (node (lf 105181121517887267174711324) (lf 753734) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16980599003))) (node (node (node (lf 4630618117) (lf 70926889590849) (lf 4630618117) (lf 4630618117)) (node (lf 101166882300068) (lf 1597464) (lf 101166882300068) (lf 101166882300068)) (node (lf 17114325151) (lf 90169885884436) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 76974404141068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3326245) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736546106338197510) (lf 852000) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13429788191944845393964)) (node (node (lf 1261038683667218452) (lf 3227975) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105564995961004) (lf 1466462) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302181903) (lf 11811930160) (lf 5302181903) (lf 5302181903)) (lf 139654017630382)) (node (node (lf 52229017165839) (lf 3211625) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 9396092940) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 1048646) (lf 15504023779) (lf 15504023779)) (lf 17114816699))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 13087801408) (lf 3288703013) (lf 3288703013)) (node (lf 70922862469153) (lf 9932865556) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621353597059760168) (lf 81370169245716) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11678236815) (lf 3326251) (lf 11678236815) (lf 11678236815)) (node (lf 1433647) (lf 15301804132) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 96768029491236) (lf 1794243) (lf 1794243)) (lf 138554371817700)) (node (node (lf 119859250970770) (lf 3244363) (lf 119859250970770) (lf 119859250970770)) (node (lf 1532083) (lf 15839158380) (lf 1532083) (lf 1532083)) (node (lf 119860928987282) (lf 11812208688) (lf 119860928987282) (lf 119860928987282)) (lf 2056419)) (node (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (node (lf 137451705688242) (lf 81373390077966) (lf 137451705688242) (lf 137451705688242)) (node (lf 57731139018789) (lf 15972810844) (lf 57731139018789) (lf 57731139018789)) (lf 8658067549)))))
set_option maxRecDepth 524288 in
private def p9969 : Prog := (q (q (ReplayFast.packedGroup 6 0x840194283829a0f5213fc14b01fd09460d480cb0192036c0bb803f03aa0edc0df41f383e6083204dc1a50135090e0948147051107a600b81e88453069c114423787b6091a0cec01d07e9065e0ce82ad032e0aba0cec19d03360af2040c081046e09fa111c1d503a2022c0c94055825601520f8c147050d06ee0f98144822b06ec08a803e82db03fc136816c83a707441038238839706440d18155039505c60a3828e820b02341f0410182020a7206dc0c90352074a041c0a701b501ae035817080030fdc1e28001077209e200cc01900fa020a04cc21b0131018e03180e3016607f408241b7829a06da09cc0a500c6038c0fe817d020b0414121813882e308040b841e38512099c087418d834e078c1224003800606b2041c0e3010502060528080823b0a04141821d04ae03fc00081ac81db07c4149409181560474187408f8122023c07b40cd81da033208ec041067103ae0208336819b03ac06640b58296005c038c071078607fc08740ab8296005c055811d0156052c00b80b500ce00c411183c106f60f2c1c140ab802e052c19b817b01fe093c0c680ab07a1089e19b8041061904760bd80ff04a2089c05a8067006104160fe811d02090fde0d181b481b70a2403880da83e307c412243f5830206e216ec15b04b506de0fd81b6840b0b7410243f3830205ec1a443f183fa06e20f4c0ff00e207a21f7c1fb02d90f160d183c487db052c00b817b01fd05be0b1816502dd0b6e01182da84bf022c0ca405f82fe017a073c16504be04c2003c0e7000d0f860bf809f07c1092e12e82808373052407f824b03710176098816300ca01741264265834a099210cc11f041608621f5c01b036906de0d181b68543080415043b984a606b213fc0a10771073606081cc8487090c13f43e987b60f9e13383ca87cb06340dc424987960804124428f80ca058c14740c7818e00fc08580d687870f0c01843e38286070a1f0c07d00bd091603e8244851305940d38288805b00b401e41d983b2077c0c443cf81aa035c07e8094858705641e740f98322082c161405f803a017a042c0190109015e07c805684fb052413e41c982b20722028c01d00a10f5e07d812285270074149428780360a1a06fc15701bd04ce0a48132840f081c0e8412f80ca0f5a096c12d025d0f6e095816502a6096a02fc3db01fd012e02f804b00e908460b28288822b045410843df8172070a13ec0a5034e030c13e428b81560544018425f816e097a11fc0270359078e0e5823f0515026e10d809a8393069c0e44183830a060c0f143cb80d605940a683ca841f093c0c681b08393082c0e441bb822e08420d9c0b907bd04e60d981390375021604680e3010907a610780308073009c0ab8038809f07a40f381d08093008c003804f01ba012206fc02701c901761e0817080b7017406f805a82eb082c0ba416f840205ba0f7c26d02dd036e10f803080af015c06d41ed83da07bc0a243df8352070a087c16502d9025e010809681bf043c06f43dd8286070211bc23704fd020603e8080836b04a40da4049809203da1edc23501010f6605083d080ab055402a4263831a098a099c01d030204ca039c1a504b5007e00f8073006502660d2809887af051c0b1813104da0a3a1eac1fb02e106d60bd81b48263006c09843d3817600d2114c0c3045104f61e0813c87a306941e2428982b2096a0d5c1ab006109160d38098835b055412241ab841e03fa0afc1ad0356078a02ac1a704b901460aa8288809b01340af400780aa001c02841bd837a0512160c1a9058104c60a38130852705fc07f413182c604c2148c17903810a3e0b2816a851305fc144428d84a6091a144c0ff0322091c12980e484fb060403e81b904fa0262114c03904520262143c163026509160c880e4826f03940e5827304b104d6064803c826304a40984133825204d207fc12902650396095813681b7036c07240df81be03fa121c245048508fe122823e846f091411b422d848a08b212ec29104b908ce148823284c30a1c1494257851a095a12dc28f04b504f6130813c84bf097c09e425d84ba04f2131c2630279096e12d813c836b05240da417783d205da106c1e70419057e096815e8423079c108419383d2064a0cac1e90329031601680c5007909ce1398288879f082c0e643cd817e072a0dac133049606d21e5c20102d9032e01680cb007909b61368287049908e60fa82b083e307c411c43c9808e0bd21e3c04705f507c6147824681ff07c407f412f825e078a16dc0e700a509f61e38278844f09141134269852209a2132c0af036d09260db824184de0636139827c8223079c088818c845f099409e421d85220922107c227048a0942044c0890199081e08a81d2840b0b6c07b405784820874117805683ef0794101417782ee064a0c6c1f7041d061e10381d90409049e0c381db0319049609380eb024909ee07580f5012902f605e80210069092e13d80b7851a092a04bc0b70069024e04980ed012d0f1e1478238878b05240bd81b48787088c1e0c28704d908f6094814903020074099421b843608f21dfc1a902890ef600e81290266020c11ac24f04e608d211dc1a9038108a6114823a87770074046817f0101094e1478252877306940da43b7822e0ed60f582b0858302e40e04229852208a2158c1e7041d066616081990561) (q (ReplayFast.packedGroup 6 0x5dc01c8041066900e60a5805f0086009c0ae8041065a0cdc0c88051035a0cac12a82590172087413980d302f207040d0803880bf0034020833a8093065407c400d80920034052804101a1012600680df02ed00c603a82ec801b00c4006801f05dd00c6018801f001900c601882e9014a028a018c00d003e04a417c82f505d20bcc0a4816507ce056c0394013835202ec04b80f10475003600981a90062017c08881bf021a088c0c980f50019004e048836501220d8418d836900260d441b18165029a055c095809b06d9004e0ab812b06d20d8c0a6816500920bbc009806c80930da40a6809706ce0694039836d009209e40b9409181b60e14048835b008a0ce2048c0db006e039c04882f881cf0c9404b834b071605fc1be81010131036e06d80df806e0242036c06d0281036e06d80df06a6011419840df81b6037c0b7831481bf036c0ab80df0036052409481a501d20e0c073837a81bf0d5c1aa812f0659036e06d809701be0c741b78371025e026206fc09701be0c5c079832281bf025c06f809981320cca06fc01b02ae052409483f3031203fc123824d04a60f0406f818f022200c40d0825b031a058c0b2806505060e220c6c0f306f5036e17382f505e6069406d4143834a050a0c4c32b068a0d3c032816303e209b4141417780820cba06dc1470252036c133817105d105ae1bf832702660d32052c1a902d6043411181890769026619c831506560cf40d2801b030202940fd81b880130264004417383f606c20b7c0450631022e04581be82d706a41ef80f1037d022e04582b1022203d40bb4145808a0d52070c3f301c1050e05483f0823b0904141409982ce05a40c183dc80d701ac054809904dd04460a181d281b305341f440d7818203e2068c043065902560aa809481470114176407d814601f4088408981b2022406b4001823a000406881ca8073030c02a81cf02e600e208ec17b02920472080c165020104ce059816300de04ca09fc165027d01c60b28070813707ec04d400f8302003a09dc24304ce05c2076c0a301d9022613d8088826708040a3818102660514127813b07c905160a381ef02650506039821f051504fe100809a81030234040412d8292083c0f8411982620a3411f4117845a00e2089c065020503861d6817d075100560a78014818307cc10681f50061027e05d80e080e305640d380c104960b0a00ac015016201c204ac09f012903860a380e082230574114410d83b6077c101405f80be0034045410b822e0032083c1170226075203cc17f00f1040e0bf800e82030194007407980f207c2007c14703e209b4007407580ea0bda078c1d900be0ac404540dd82fe052c0784079846a01e203ac08d05d5017e07a8177040d016e0d381cc803305f400c4049868205f41b44007800e0122004c0090379014e00483be809700240f6403180120512008c0090021003e0b1816a801b002411c81bb05610026004829f001a0a8c10a82a7001e0a6c0888100801f0034004805b01ba079402f829f054e08541514009801200c402d400980b60024007818700ea063402583d700a5012e09f81070216012a03ac05b030e063403a40f1802e06aa02dc05b054902de03780b6810f04ac04340d3802e09fa02dc1f900b5020e0a78082816f05340b740a7829a0922035c14d00d502160a683ee80f302b4042405b80f20a9c02d810d024601e4153805b01f60a6c0818111053901e6006820900f1016e14f800d0232016a04dc1a504c6099203cc2a3054e084c152405f83ce07ac096403180620a6202dc2a50546085c14f4031827e003c030805a801b0db404d82fd014e052c018800d02820e4c0e0817903d20e02018c0f101560db2006c031001a0db2018c35f032e0cf2006c09b001a017c01e80bf01a60a7c018839700f20a5a018c00d026a02740a5801701560cf40338031072a0e4c11280b9043609141a7405f86ee0274078814b044e024405c80b706020e9403e829300be091c12980df03360a8a05bc0170296019c02080310732088405b829281e30bf404dc09b01e20a7c0c6c00907a60492078c09b01e202ec0d7409b81360634092829e831b0e4c1b68009012e00d409383f3013a061c150818c8137026c04b81af86be046c19e409b86da002401a809d071e049c1a7817f01360e9c03c8294832f033c092811b053d06361d8809b0755062e1bf8309026a0d5202ec14700b9022e045817703a1062607a8193040d04de0aa813682db042c084803e8117074404581d481e700740d280a5036903c6004803481df051c0e181c103f205e40b640e9834a02840da40e182c604a40b5826704d6096c05b81a1052207c206dc16505b902560c880c1031901460a58050811f00f401580d5018e023a011c02305a5021e0d38155045d008e0c582d103c207740118189012e0b140a5801702f203c416f8129032603fc123828f05ae0b5406d828905c5008e07480f103160b7c16880e101ba03bc04a80970172021c16281c50046052c0fc82cb059a017416a40ef81d203c407980ef040a07840cb418b85a207840ee80f101de03a407981af050e025c0c58095040a065e0c98196833b02a404dc07d030206940a4823d033a0ef4127810301350a3e164804105990a1e05582c4810305f4040419986aa0ccc02382f2832f065c0cc82be8067) (ReplayFast.packedGroup 6 0x3c03680150032001416382f502be04ec02682e6802b070c0d081c502f2033c0048023001e01b4069824f048e09cc121804305b20dc4044808f02aa0f32004c1a90072013c16081b3004e0022001c003006e006c03180150085006e00280510007003c03f800500360bdc00e800d002600c405682fb05e205fc0c8819f04ee09d4119825300060eea00ec01b000a0bd417b8251018a0bec178819501ae0bf200dc01b003202c403380dd0705006e00c806701620104006825100da037405a838e802700e4006804100590046023800d80ca00e41aa800505da00341ae83570106005c1a8400d82520d42002c02f000a021c017800506aa003c00c812f06ad00160068013000a09440364005801a00141be400d801a051c007400d812e007c002800f001a006c1a58325071600440bf81f08037004c00681c7001e031404b801f017600641e7811504be01d405f834701da0e0a008c005048e090c1c2400d801e025c00f8013000a0034128834b064a0e2c04c8085070900361938073003100160178005010e00bc0028355001e04c412683c1016e0d5a002c097003e0014036800f02d600340d18201003a060405981b8801b0c5c1a780a902c601bc03e40058026071c007802f000a04d401e803b017e021c017800d0266058c19f80330042016400c801100f601aa002c02f001e001401a809d034a01141ac817b003e0c6400d81b904020d52022c01f012e067418b801b07e606740a1834e802700bc0098077012a0674007402f805e011405e834f008a02f40178345001e00640ff801f00ba0c5a022c019019e01141be811b030e0e040fe809a808b014c1b48053072607fc00c801f00ba0112029c0cf0032061c08d820101350116192831f063a069406c8320805f0114017837d001e0dec00e8149010101160178045001e051c082838a808b003c067807f005e006408d82010302061c0928127056900be017802d001e00e4036801f0032027c1c6838302760c8a007c00f06d601141b1805b06d200e602980cb02d206a401c808a80b70d840d2836501b20062007c00f00b60d441b2808d06d2068c05780a70031023602280a305de02f41a0801f0636038c02d835106ce0284049808d02da048407d82aa8147016c020835081430db41b2820b00b60d440e38045022a0ae408f801880b701140628365038e04541b68361038e01241b34041808e0062016c01300a1006619a80190676016c198833d01820cdc07c819504be00b2000c33900320cec1978331066e000419680f301560cac04b82e880330cdc051801f062a010419c8019065a02840d283eb065d028e174833300320cb4020833902a20cc4095833502a604fa00cc041067206941988335066605341ed8247066e006417483ed065d006619b833500820ce40d28333029a0cc41ed8231012e007c054832b00320c52020c05b00a606a40518041037d028e02d833300a6059c0b48251065a0b3c1668183065e0cac19b809f828e041204dc125056d02460a7810e80f30b6c07b407580ea04bc048406d801e0dfa020c0cb007304340c98110802701b400980bd00ca018c02f8045008201e401c406d80da0104022806300b604ec0214041803e010204ac065012e017a038c147025201c2042c165022501f608e81b6801b00340c54077801a0c3a036c00d06210196006830480c70034184405f801a0c0a02dc00d0601014600682e4808b00341834043801a0c2a020c00d05fd00e6006830c806f00341894027801a0b22007c00d001e0d54184836f018a071c1bc8381018201241bd400f804e0e041bc8333001e0df4142826103fa0862013c38106f2082c0ac805a801f0dbc0678199017a0d1404a837a801b00e400f80270072010404b8037001a003c1c0834502720dea020c00f028900de007831e801b0034013c00f06650036007836f004e0de403b800d06fe01f401b8039017a003c1be4039801e00e41794037868a003e0218045003e025c0078317006e003c021804500da057402f80970682019404b83470696059404f403780da068c0a6800f0086011404b801f00be00dc1ce839b025208441f34037806e003c0218045012e01b40ae8051068100de0078043008a025c1a3400f8082003c01b83848083003c021801f00da017c020817d00c604cc1d181fb04f9018e00f83af00c60e7a020c00f0086011404b801f00da068c07083a107660eb40fd812c801f00dc021801f00da05740078165064a0c6c0a681a3030204a400e825b048e03fa007c04100be01940b280370726003c1b6404180be019403b8165006e01b40ae804104e209a40b8808506d102461b0836701f20db203ac31d064603e4194403780860114006803700e902261c1819106e101d605d8097011201d406a80fd04f6048a03ac0cd0212048a022c05f008a0d5c02f804506a2010c03a8087803e0c6203ac06d0276017a036c06d001a0d74006836b0086007c006832700be01940218097001a0e1c1a6816502060e32039c12f070d01b6022805f80be010c19b801f062a0cbc08c833080bf003419d4043808600e400682fa808700e417a804300ee00e4174404382ca00e41788043028e0bba028c165028e04a40d1813d016d010e0618117010d01060b2817480730104198817701be00e4115825700be009c0d680ea8073))) (q (ReplayFast.packedGroup 4 0x600180010716000c000837d000600041c28003000201dc0038391019204d401f8373004a054c004825501ca063c08581d68013000c000800505f201dc003839106e6003c0a9812b026a00ac00580c9007e05940a780c505c20b7c10e825d052604c40d0834b064a041c03c400782ca0014001800105f2053c1b9819100aa0a040e4839280030014000800705e5000600380090006001417881a501b20002004c00505ea001e055800e8007001c00180b9002601b40068005001e002417d82f500e20bf2004c019000e000c05c801080070064001800505d60044001805f018a00e400a834c800f000c003805f00720d3400480c5002b0d1c08a8349069e01241a14009800e000c00c800500220baa003c019000e004c0068005078e003c003800d0032004c0368005001201c402382fc8013006400680050791001e004806d001e051c09480cf00460064002801503f2005c0d3801b0276078c030806900a20b1c17380c5018e001a00dc1f900320024036800300860b641b88089018a012c047819500ba02fc15d8137055207dc0b0802900ae0aca00bc1470032001417d838706ea01a400b8165012203bc13381a107b50056004806d001e051c00281c5038605e40d0801505f60e1c1ba823701a500560e2818503860f8c06780090046) (q (ReplayFast.packedGroup 1 0x6402380010032001c001835706b6069406c8352800b0014179800500060be40078149034a000417682f505ee0f6413c83db05e1001e00080050331) (ReplayFast.packedGroup 0 0xa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9969 : (runProg 5 (evenMask 217) (s9969,get4 s9969 0) p9969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h77 h85 h94 h102 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2267 100) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have good : Claims4 f s9969 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u30 Z3178 30),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z3820,Z906,Z906⟩,⟨(R u30 Z1501 30),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2560,(R (R (R (R Z6873 u4 4) u68 68) u110 110) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1099 21),Z4688,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z6759 u4 4) u68 68) u111 111),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2700,(R (R Z7283 u111 111) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z355 8),Z3564,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1152 21),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),(R (R (R Z6796 u4 4) u68 68) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨Z671,Z3666,Z671,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6020 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,(R (R (R (R Z6839 u4 4) u68 68) u98 98) u99 99),Z2134,Z2134⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z3824,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),(R (R (R Z6742 u4 4) u68 68) u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R (R (R Z6877 u4 4) u68 68) u111 111) u128 128),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z103 1),Z3384,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6763 u4 4) u68 68) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z7526 u98 98) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,(R (R Z5958 u4 4) u68 68),Z1184,Z1184⟩,⟨(R u37 Z1911 37),(R (R (R Z6802 u4 4) u68 68) u116 116),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R Z2827 u56 56)⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,⟨(R u91 Z1378 91),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R (R Z6845 u4 4) u68 68) u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3262 u111 111) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,Z3868,Z1026,Z1026⟩,⟨(R u91 Z1592 91),(R (R Z6746 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,(R (R Z6881 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨(R Z272 u5 5),Z3488,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u30 Z1112 30),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1734 u36 36),(R (R (R (R Z6784 u4 4) u68 68) u80 80) u99 99),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2774 u56 56),(R (R Z7841 u110 110) u128 128),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3641,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u8 Z1204 8),(R (R Z5982 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1915 37),(R (R (R Z6819 u4 4) u68 68) u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u30 Z691 30),Z3752,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1384 91),(R (R (R Z6722 u4 4) u68 68) u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u48 48),(R (R (R (R Z6851 u4 4) u68 68) u99 99) u111 111),(R Z2355 u48 48),(R Z2355 u48 48)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3288 u48 48) u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4176 u56 56) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1606,(R (R Z6752 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2651,(R Z7094 u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z326 u5 5),Z3517,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1134,(R (R Z5749 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u37 Z1876 37),(R (R (R Z6790 u4 4) u68 68) u80 80),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2778⟩,⟨⟨(R u77 Z645 77),Z3649,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z6012 u4 4) u68 68) u111 111),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1972 37),(R (R (R Z6825 u4 4) u68 68) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u8 Z794 8),Z3810,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1397 27),(R (R Z6728 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2541,(R (R (R (R Z6869 u4 4) u68 68) u110 110) u111 111),Z2541,Z2541⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3207 u94 94) u110 110) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z3821,Z908,Z908⟩,⟨(R u30 Z1507 30),(R (R Z6734 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2574,(R (R (R (R Z6874 u4 4) u68 68) u111 111) u116 116),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z69 65),Z3376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z6760 u4 4) u68 68) u116 116),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u37 Z2703 37),(R (R Z7286 u111 111) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z356 8),Z3604,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1164 21),(R (R Z5865 u56 56) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1901 101),(R (R (R Z6797 u4 4) u68 68) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R u30 Z683 30),Z3668,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1324 30),(R (R Z6022 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2135,(R (R (R (R Z6842 u4 4) u68 68) u98 98) u110 110),Z2135,Z2135⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3219,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z3825,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),(R (R (R Z6743 u4 4) u68 68) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),(R (R (R Z6878 u4 4) u68 68) u116 116),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1105 21),(R (R Z5348 u56 56) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z7556 u110 110) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3635,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1193,(R (R Z5962 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u37 Z1912 37),(R (R Z6803 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u30 Z687 30),Z3745,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1379 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u48 48),(R (R (R Z6846 u4 4) u68 68) u98 98),(R Z2351 u48 48),(R Z2351 u48 48)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3265,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z3890,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u91 Z1596 91),(R (R (R Z6747 u4 4) u68 68) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R Z6882 u4 4) u68 68) u128 128),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3489,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1113 30),(R (R Z5643 u56 56) u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1735 u36 36),(R (R (R (R Z6787 u4 4) u68 68) u80 80) u110 110),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2775 u56 56),(R (R (R Z7845 u111 111) u116 116) u128 128),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3642,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1229,(R (R (R Z5990 u4 4) u68 68) u98 98),Z1229,Z1229⟩,⟨(R u37 Z1969 37),(R (R (R Z6820 u4 4) u68 68) u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u77 Z702 77),Z3756,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1385 91),(R (R (R Z6725 u4 4) u68 68) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2398,(R (R (R Z6853 u4 4) u68 68) u99 99),Z2398,Z2398⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4456 u56 56) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u30 Z1620 30),(R (R (R Z6754 u4 4) u68 68) u98 98),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2656,(R Z7205 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3519,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1137,(R (R (R Z5807 u56 56) u106 106) u120 120),Z1137,Z1137⟩,⟨(R u37 Z1885 37),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2779 u56 56)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3661,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6014 u4 4) u68 68) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1973 37),(R (R Z6826 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z830,Z3813,Z830,Z830⟩,⟨(R u91 Z1421 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2553,(R (R (R (R Z6870 u4 4) u68 68) u110 110) u116 116),Z2553,Z2553⟩,Z3172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3208 u94 94) u110 110) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z3822,Z909,Z909⟩,⟨(R u30 Z1526 30),(R (R Z6736 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2585,(R (R (R Z6875 u4 4) u68 68) u111 111),Z2585,Z2585⟩⟩,⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R u21 Z1102 21),(R (R Z4716 u56 56) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6761 u4 4) u68 68),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7410 u80 80) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u8 Z361 8),Z3613,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1180,(R (R Z5954 u4 4) u68 68),Z1180,Z1180⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R Z6800 u4 4) u68 68) u110 110),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨Z684,Z3670,Z684,Z684⟩,⟨Z1331,(R (R Z6713 u4 4) u68 68),Z1331,Z1331⟩,⟨(R u37 Z2278 37),(R (R (R (R Z6843 u4 4) u68 68) u98 98) u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u111 111) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z3854,Z1002,Z1002⟩,⟨(R u91 Z1586 91),(R (R (R Z6744 u4 4) u68 68) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z6879 u4 4) u68 68) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z126 65),Z3390,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1106 30),(R (R Z5404 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6781 u4 4) u68 68) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z7759 u98 98) u111 111) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3637,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1200 u85 85),(R (R (R Z5970 u4 4) u68 68) u80 80),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1913 37),(R (R Z6804 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R Z2830 u56 56)⟩,⟨⟨Z689,Z3746,Z689,Z689⟩,⟨(R u91 Z1380 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u48 48),(R (R (R (R Z6847 u4 4) u68 68) u98 98) u128 128),(R Z2353 u48 48),(R Z2353 u48 48)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3271,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z4100 u76 76),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u91 Z1597 91),(R (R (R Z6749 u4 4) u68 68) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z6883 u4 4) u68 68) u128 128),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3495,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u30 Z1115 30),Z5741,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1737,(R (R (R (R Z6788 u4 4) u68 68) u80 80) u111 111),Z1737,Z1737⟩,(R Z2776 u56 56)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3644,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z6006 u4 4) u68 68) u110 110),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1970 37),(R (R (R Z6823 u4 4) u68 68) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z3793,(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R u91 Z1387 91),(R (R (R Z6726 u4 4) u68 68) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2406 u48 48),(R (R (R Z6854 u4 4) u68 68) u99 99),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4500 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u30 Z1622 30),(R (R (R Z6755 u4 4) u68 68) u99 99),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2662,(R Z7210 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3524,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1140,(R (R Z5853 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z6792 u4 4) u68 68) u80 80) u128 128),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2784⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3663,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6016 u4 4) u68 68) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1974 37),(R (R Z6827 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3816,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1425 91),(R (R (R Z6730 u4 4) u68 68) u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2554,(R (R (R Z6871 u4 4) u68 68) u110 110),Z2554,Z2554⟩,(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3210 u94 94) u110 110) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z3823,Z934,Z934⟩,⟨(R u91 Z1580 91),(R (R (R Z6738 u4 4) u68 68) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R (R Z6876 u4 4) u68 68) u111 111),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z101 1),Z3380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R (R Z4720 u56 56) u120 120),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z6762 u4 4) u68 68),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7487 u80 80) u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u8 Z367 8),Z3632,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1182,(R (R Z5956 u4 4) u68 68),Z1182,Z1182⟩,⟨(R u37 Z1910 37),(R (R (R Z6801 u4 4) u68 68) u111 111),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2806⟩,⟨⟨(R u30 Z685 30),Z3742,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1347,(R (R Z6714 u4 4) u68 68),Z1347,Z1347⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R (R (R Z6844 u4 4) u68 68) u98 98) u116 116),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u111 111) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,Z3866,Z1016,Z1016⟩,⟨(R u91 Z1591 91),(R (R Z6745 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R (R (R (R Z6880 u4 4) u68 68) u116 116) u128 128),Z2594,Z2594⟩⟩,⟨⟨Z247,Z3433,Z247,Z247⟩,⟨(R u30 Z1110 30),(R (R Z5408 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z6783 u4 4) u68 68) u80 80) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R (R (R Z7762 u98 98) u111 111) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3639,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1201,(R (R (R Z5972 u4 4) u68 68) u80 80),Z1201,Z1201⟩,⟨(R u37 Z1914 37),(R (R (R Z6805 u4 4) u68 68) u128 128),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2832⟩,⟨⟨(R u30 Z690 30),Z3747,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1383 91),(R (R (R Z6721 u4 4) u68 68) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2354,(R (R (R (R Z6850 u4 4) u68 68) u99 99) u110 110),Z2354,Z2354⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3277,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1041 u68 68) u116 116),(R (R (R Z4108 u56 56) u76 76) u120 120),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u91 Z1598 91),(R (R Z6750 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R (R Z6945 u80 80) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3496,Z300,Z300⟩,⟨Z1133,(R (R Z5748 u56 56) u120 120),Z1133,Z1133⟩,⟨(R Z1788 u36 36),(R (R (R (R Z6789 u4 4) u68 68) u80 80) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2777 u56 56)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3645,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z6010 u4 4) u68 68) u111 111),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1971 37),(R (R (R Z6824 u4 4) u68 68) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z733,Z3794,Z733,Z733⟩,⟨(R u91 Z1393 91),(R (R (R Z6727 u4 4) u68 68) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),(R (R (R (R Z6855 u4 4) u68 68) u99 99) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1096 21),(R (R Z4540 u56 56) u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1626,(R (R (R Z6758 u4 4) u68 68) u110 110),Z1626,Z1626⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7252 u98 98) u111 111),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3525,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1148,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1148,Z1148⟩,⟨(R u101 Z1898 101),(R (R Z6794 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3665,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6018 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2112 u106 106) u107 107),(R (R (R Z6828 u4 4) u68 68) u128 128),(R (R Z2112 u106 106) u107 107),(R (R Z2112 u106 106) u107 107)⟩,(R u121 Z2939 121)⟩,⟨⟨Z883,Z3817,Z883,Z883⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6731 u4 4) u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2557,(R (R (R Z6872 u4 4) u68 68) u110 110),Z2557,Z2557⟩,(R u30 Z3174 30)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9969 ok9969)
