import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s37581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 990873288056635412) (lf 57349)) (node (lf 122606218076311) (lf 1117018065000661092) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 135798813253640) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118569510) (lf 76974940848136) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1188972293469052934) (lf 3260747) (lf 8117360113933724549152) (lf 1188972293469052934)) (node (lf 1026919682631024772) (lf 16912842876) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1679555) (lf 806229005224329230) (lf 1679555) (lf 1679555)) (node (lf 132507192074417) (lf 999873890375827464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516071190661) (lf 3473785) (lf 13153910852) (lf 99516071190661)) (node (lf 91277957943850287122137102) (lf 8412471988117571960860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135254830145686) (lf 1112511164086730778) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153058410315284712) (lf 8560172032700990390284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8781650099156684619868) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 954868685662224448) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 122057803939910) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808609) (lf 78070694854670) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1138823) (lf 3408169) (lf 6493974574551758274586) (lf 1138823)) (node (lf 53330676293661) (lf 105563317338136) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 882803942382665736) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659657) (lf 8781289765007005958152) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 147336437276676) (lf 3490135) (lf 1044923081460072480) (lf 147336437276676)) (node (lf 15503515783) (lf 139650460008506) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 990869989521514510) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 5682236762817187397644) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 10470121500) (lf 8560280149878373056580) (lf 84023517438318590189256710)) (node (lf 167129056133160) (lf 9298023790048298139676) (lf 167129056133160) (lf 167129056133160)) (node (lf 14832853147) (lf 135800424103968) (lf 14832853147) (lf 14832853147)) (node (lf 17114816747) (lf 122055186694156) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521685) (lf 1116999921246863400) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526441) (lf 1135033561478299750) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 122052099571763) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 130851414065166) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 107762474844186) (lf 4630618117)) (node (lf 123708011454621) (lf 16107405340) (lf 123708011454621) (lf 123708011454621)) (node (lf 1728707) (lf 806225706555179020) (lf 1728707) (lf 1728707)) (node (lf 9150634525732254580904) (lf 8191047997842755108872) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783713206178758790) (lf 3457381) (lf 8781641058972081029152) (lf 783713206178758790)) (node (lf 128104447402121) (lf 123159664394326) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 135799618715668) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8559955859918876213260) (lf 8121131061) (lf 8121131061))) (node (node (lf 31338296188949) (lf 1638467) (lf 1044956066809086022) (lf 31338296188949)) (node (lf 1466419) (lf 9150620974244193681436) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 135801497845808) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768221) (lf 81373390077966) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451504287898) (lf 1035937878343729216) (lf 137451504287898) (lf 137451504287898)) (node (lf 6913040483) (lf 14898937907) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 8559982885914686996500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1071941381092147226) (lf 4764803079)) (node (lf 12148121763) (lf 98967321215016) (lf 12148121763) (lf 12148121763)) (node (lf 12027736550504854511682) (lf 12013633548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507192090855) (lf 8560081958509419560968) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220629) (lf 3211631) (lf 1071953475719970864) (lf 1220629)) (node (lf 11879686285) (lf 774704908015468568) (lf 11879686285) (lf 11879686285)) (node (lf 121510330671253) (lf 882803943590625306) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 87970325725196) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 16912572540) (lf 1071977664975962192) (lf 1269787)) (node (lf 417831) (lf 1026930677478359080) (lf 417831) (lf 417831)) (node (lf 9298167940976811344028) (lf 990899676335603763) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358985967) (lf 8191075022739054264334) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165839) (lf 138551888470140) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 136355549610104) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 1044956071842349148) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293453) (lf 8191147083631627206676) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3195163) (lf 1153002877057892372) (lf 155655)) (node (lf 122606218043535) (lf 136355549110392) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371810785588751483038) (lf 806221308240166920) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 8781280757807751200776) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 110511187370117) (lf 3211601) (lf 882793492593016864) (lf 110511187370117)) (node (lf 6912548903) (lf 105565196386356) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 792711607729127438) (lf 1794243) (lf 1794243)) (node (lf 132507124957360) (lf 120955406614536) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 1071964470836248644) (lf 7822122132367603810436)) (node (lf 131404458762415) (lf 810742501396086812) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 1112519960179884058) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315186360) (lf 990868890010042380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236565) (lf 1035935127148740636) (lf 9445777922907221852254) (lf 18143888236565)) (node (lf 3825639449) (lf 1144019870012129344) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 130853897093190) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889590849) (lf 1044913185855422478) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1204363) (lf 3522857) (lf 87971265249306) (lf 1204363)) (node (lf 87046201075363972919820312) (lf 16107372568) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197695649) (lf 12013600776) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915977) (lf 7231790284410349322248) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552966797) (lf 3178845) (lf 990879885126402080) (lf 112711552966797)) (node (lf 31339370061833) (lf 16107700288) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181903) (lf 999897533097164814) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 639588118269378572) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 11275427880) (lf 9445732872617296904260) (lf 14429659287)) (node (lf 132503030849709) (lf 131954818383900) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569883) (lf 990879885126164512) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 8191345237617185357836) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946329101) (lf 1135014320159031342) (lf 1946329101) (lf 1946329101)) (node (lf 16711622825) (lf 8265006135112823734324) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695248) (lf 127555362160720) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141303956250817) (lf 8781641049076476379150) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1122437) (lf 3359031) (lf 8781532969282489057306) (lf 1122437)) (node (lf 8265006124671624773784) (lf 11544018974) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459221260487139394) (lf 1112477078286237708) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846282987) (lf 720650711867850760) (lf 16846282987) (lf 16846282987))) (node (node (lf 783713206178758790) (lf 3457383) (lf 9445732852826087604256) (lf 783713206178758790)) (node (lf 12416524425) (lf 138553498501216) (lf 12416524425) (lf 12416524425)) (node (lf 1744981) (lf 12013699092) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 6493947545257412608012) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 14362435670) (lf 1071978764487606342) (lf 84122774184073)) (node (lf 417811) (lf 9298275991627431346204) (lf 417811) (lf 417811)) (node (lf 123709890978005) (lf 990890336124108848) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975708) (lf 8781316789903305113614) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 1008913531800387648) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3959857181) (lf 9298167925027583557696) (lf 3959857181) (lf 3959857181)) (node (lf 15369789603) (lf 16577790056) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 720657308937617428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 127553684439066) (lf 4764917767)) (node (lf 11611218053) (lf 16107503656) (lf 11611218053) (lf 11611218053)) (node (lf 98531217821735768159698950) (lf 1112510063635562508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 107761266884616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 3482023) (lf 1071953475720052784) (lf 46732801187861)) (node (lf 4228259887) (lf 900818891721572376) (lf 4228259887) (lf 4228259887)) (node (lf 990909030104334484) (lf 98416626106394) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2040055) (lf 8781370831999322030092) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 711652313336627224) (lf 1153043558988234832) (lf 50031738740763)) (node (lf 1515687) (lf 9298167911833444024360) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 999906881429028932) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 792711604440793102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 86441664369572614550765582) (lf 1135023663659057236) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 1135039062526099552) (lf 4228341807) (lf 4228341807)) (node (lf 16443580645) (lf 1044957171353976926) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 882786896194338836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 140747421515796) (lf 548883)) (node (lf 8191210140627843104918) (lf 139654084452478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543153) (lf 806225706286743560) (lf 4362543153) (lf 4362543153)) (node (lf 1908841) (lf 5903597689503081414664) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3342673) (lf 8191237162221244547104) (lf 900812293645844612)) (node (lf 11342766243) (lf 13423296570) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 78073312100366) (lf 1925259) (lf 1925259)) (node (lf 974965) (lf 8191345235418162102280) (lf 974965) (lf 974965))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 999906875724660804) (lf 7822230220957885309060)) (node (lf 855780697969049742) (lf 131952939335708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8255168603) (lf 882803943993278496) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 1152998479011299340) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705081) (lf 1135023665873649748) (lf 8120705081) (lf 8120705081)) (node (lf 1144036915530088606) (lf 140746079264838) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14167680482238421270592) (lf 990869989521752078) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1597587) (lf 3260715) (lf 9445453626350655242266) (lf 1597587)) (node (lf 88521357631641) (lf 95667980976156) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231119008) (lf 1112510063367127048) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899593) (lf 8117233999950018412552) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707914) (lf 3342685) (lf 1153009474127659040) (lf 918828892453707914)) (node (lf 10920940892388331929608) (lf 15034024032) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 184724396580942) (lf 693635709898276884) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 8559928838321111941132) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1597612) (lf 127550328799302) (lf 14429708439)) (node (lf 132503030833321) (lf 8265105201110486532124) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057755) (lf 1044933530578911264) (lf 68725987057755) (lf 68725987057755)) (node (lf 1024123) (lf 8560289126291302236172) (lf 1024123) (lf 1024123))) (node (node (lf 88521223397525) (lf 131954483036212) (lf 88521223397525) (lf 88521223397525)) (node (lf 516155) (lf 9298167918430513791028) (lf 516155) (lf 516155)) (node (lf 123710025212065) (lf 130849870561360) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506747171700928) (lf 9445777878926756741134) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 999883785980395546) (lf 13221601413)) (node (lf 1335331) (lf 116558836432926) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1112496869495832588) (lf 125907840344261) (lf 125907840344261)) (node (lf 2982012) (lf 8191075019440519381000) (lf 2982012) (lf 2982012))) (node (node (lf 82814444134824463330082835) (lf 3228009) (lf 107763951239216) (lf 82814444134824463330082835)) (node (lf 128105521225897) (lf 16108011622) (lf 128105521225897) (lf 128105521225897)) (node (lf 51132995510293) (lf 990873289868673044) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114357) (lf 84671790792716) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715094446217) (lf 15301959780) (lf 1153052355081388102) (lf 101715094446217)) (node (lf 1466515) (lf 864785697058848798) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 1112511165563125808) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1135012668542779456) (lf 1302559) (lf 1302559)) (node (lf 8389140533) (lf 1135039060378615872) (lf 8389140533) (lf 8389140533)) (node (lf 8634112179769926238370) (lf 17180917811) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227913) (lf 8191075026037589147668) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 8560280126788628873242) (lf 10134610055)) (node (lf 15369314437) (lf 12886310976) (lf 15369314437) (lf 15369314437)) (node (lf 127556839309448) (lf 1044933529236733964) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773485231) (lf 74772159971336) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 3473779) (lf 130853695766576) (lf 86321931657363)) (node (lf 34637904994319) (lf 131954818351128) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269653250196) (lf 12013748250) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 8117360102938608271372) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930962) (lf 1135014318682636312) (lf 122060555403356) (lf 10404369013426366930962)) (node (lf 1466535) (lf 9298275998224501112872) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 7986610246) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 8560081961807954444302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014166282395) (lf 1026943873429831776) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 9372081019704308629600) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1153057309863182440) (lf 1892455) (lf 1892455)) (node (lf 3522835) (lf 81369229738004) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 9445723839029763080212) (lf 1138821)) (node (lf 1318945) (lf 86871619387416) (lf 1318945) (lf 1318945)) (node (lf 8657575969) (lf 720650715156185096) (lf 8657575969) (lf 8657575969)) (node (lf 66527500738601) (lf 78074452492296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 3359063) (lf 87966299504672) (lf 1155211)) (node (lf 11745419427) (lf 126456320278586) (lf 11745419427) (lf 11745419427)) (node (lf 14832738445) (lf 9529876494) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 8781650052977196253192) (lf 2023669) (lf 2023669))) (node (node (lf 2080563219) (lf 3277185) (lf 120959433146436) (lf 2080563219)) (node (lf 1450033) (lf 9297996768450533867548) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 135800424022048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114833147) (lf 1044912086343876620) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069837) (lf 1135014319085289502) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 1144037462198173792) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 974928) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002305) (lf 1152999578523009038) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3178801) (lf 8117360110635189665818) (lf 872488965)) (node (lf 123705863954585) (lf 116558702215196) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 1071955126732570632) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 693629114103578632) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014782356905990) (lf 3490145) (lf 130852622024736) (lf 1216014782356905990)) (node (lf 11342766217) (lf 17047289982) (lf 11342766217) (lf 11342766217)) (node (lf 22549364817) (lf 806241100255068180) (lf 22549364817) (lf 22549364817)) (node (lf 2007157) (lf 666609715362562060) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768341) (lf 12483387450) (lf 14898937926) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 9371954881531346681884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057749) (lf 882803945067020336) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067549) (lf 6493920524759159963662) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506572230805) (lf 878307492936286266) (lf 121506572230805) (lf 121506572230805)) (node (lf 8254873627) (lf 1035937877941076026) (lf 8254873627) (lf 8254873627)) (node (lf 123709958095008) (lf 140746079264848) (lf 123709958095008) (lf 123709958095008)) (node (lf 9482761497348356702400) (lf 693635711173345300) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3326269) (lf 10335420442) (lf 1105927)) (node (lf 1859747) (lf 136350046027806) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 135799081844748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438291503) (lf 7231916385199915925512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3260781) (lf 96762392526896) (lf 10403111059)) (node (lf 163831125229602) (lf 17047617662) (lf 163831125229602) (lf 163831125229602)) (node (lf 121510330785989) (lf 1044933529773604884) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 8781343810401557757964) (lf 16443547861) (lf 16443547861))) (node (node (lf 828750302635278484) (lf 1966147) (lf 15972810832) (lf 828750302635278484)) (node (lf 12416622741) (lf 131954818400286) (lf 12416622741) (lf 12416622741)) (node (lf 121510330736797) (lf 107764152664132) (lf 121510330736797) (lf 121510330736797)) (node (lf 115457138711704186634747966) (lf 6493974567954688507918) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165851) (lf 125357748936804) (lf 52229017165851) (lf 52229017165851)) (node (lf 1423205656265441332) (lf 131956697792612) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 6778806341) (lf 999920075568562268) (lf 6778806341) (lf 6778806341)) (node (lf 3178765) (lf 7231916391796985692180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666164741) (lf 3342663) (lf 8781650062872800903194) (lf 22541666164741)) (node (lf 810742502202294404) (lf 15302230116) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 647235) (lf 666610813599121422) (lf 647235) (lf 647235)) (node (lf 1144046262788374702) (lf 1071931485487415304) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283283) (lf 3375481) (lf 8781641067768174051376) (lf 117110136283283)) (node (lf 4228243471) (lf 7895918118056491204636) (lf 4228243471) (lf 4228243471)) (node (lf 122609976631447) (lf 990890334647713818) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164280) (lf 882782498147827724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120407194837147) (lf 878297595318222876) (lf 130856782774366) (lf 120407194837147)) (node (lf 2023615) (lf 864790096044884020) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 120952453644339) (lf 52232909938719) (lf 52232909938719)) (node (lf 2105473) (lf 107761669537806) (lf 2105473) (lf 2105473))) (node (node (lf 105014166282383) (lf 1117015865977405536) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 1144046262183510118) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 6493884492663606050824) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277077) (lf 1044916484390305812) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 999880487445594132) (lf 155653)) (node (lf 105014032031887) (lf 1135032463510175844) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 98415821119502) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 8117197971152999383048) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1188972293469052932) (lf 3293515) (lf 8191147090228696973344) (lf 1188972293469052932)) (node (lf 1026919682631073924) (lf 13423198254) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1794253) (lf 806232303759261710) (lf 1794253) (lf 1794253)) (node (lf 141303419363505) (lf 1044909887320621064) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117110136316053) (lf 3506553) (lf 990899676335620164) (lf 117110136316053)) (node (lf 97318524477583) (lf 8486258964412544385052) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951382) (lf 1044933530176258074) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 9445615748240659480588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 954870333855924252) (lf 9445732885811436437596) (lf 8043618171440365453450)) (node (lf 1515577) (lf 963875884916981824) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 135804584968262) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808577) (lf 9530032142) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204359) (lf 3424553) (lf 7231844337501482516506) (lf 1204359)) (node (lf 53330676293657) (lf 13423018008) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 98415418064904) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659625) (lf 9445372551661757775880) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 17985282052) (lf 3539287) (lf 1071944679626948640) (lf 17985282052)) (node (lf 8486285992611741450374) (lf 13423345728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 990890333842407438) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 6493893502061884063756) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 13087506460) (lf 8781641078763290329156) (lf 10268893331)) (node (lf 167130062790702) (lf 954873082634993692) (lf 167130062790702) (lf 167130062790702)) (node (lf 14967070931) (lf 10737836064) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 127552744914956) (lf 17114816731) (lf 17114816731))) (node (node (lf 2214830093) (lf 1135014319756378152) (lf 2214830093) (lf 2214830093)) (node (lf 12953526425) (lf 7084387489496965791790) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 122057803939920) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224686305) (lf 140747018862606) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 8117450182627737239578) (lf 4630683653)) (node (lf 123708011454617) (lf 136349911810076) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 693631311851765772) (lf 1859779) (lf 1859779)) (node (lf 9150666052579047833768) (lf 8559982879317617229832) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 86871016292486) (lf 3359079) (lf 9445723845626832846880) (lf 86871016292486)) (node (lf 12416589993) (lf 16107880534) (lf 12416589993) (lf 12416589993)) (node (lf 14698586323) (lf 98416223453204) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 8781316788803793485836) (lf 8389566565) (lf 8389566565))) (node (node (lf 31338296188937) (lf 1638595) (lf 1071977664975962182) (lf 31338296188937)) (node (lf 434227) (lf 1117024659453181980) (lf 434227) (lf 434227)) (node (lf 12839492374438441861148) (lf 12013928496) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 8117234003248553295886) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 1144021520219095098) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362559541) (lf 9298122889031309770816) (lf 4362559541) (lf 4362559541)) (node (lf 6778806307) (lf 14899634270) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 8781343814799604269076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1153006175592775706) (lf 1543626759)) (node (lf 15369347235) (lf 102265856147496) (lf 15369347235) (lf 15369347235)) (node (lf 12027664488512300269574) (lf 9396215820) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203907735787) (lf 8781442887394336833544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 3244399) (lf 11811815472) (lf 46730922074131)) (node (lf 11812577420) (lf 7084252369413516525592) (lf 11812577420) (lf 11812577420)) (node (lf 134705007206549) (lf 1112496870435356698) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 8117288045344570212364) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 16913031292) (lf 1153042459476590672) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1035937876733116456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 990899682174271556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358985951) (lf 8560009904213916385294) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 52228882915343) (lf 1008922874092453972) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 1080989269927690336) (lf 4362592303) (lf 4362592303)) (node (lf 15638241507) (lf 1044956067815817308) (lf 15638241507) (lf 15638241507)) (node (lf 3326221) (lf 8560081965106489327636) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 120956211920916) (lf 286727)) (node (lf 122608365592719) (lf 136355549569144) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 630578722608611336) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963174) (lf 9445363544462503018504) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 110512261243017) (lf 3244369) (lf 882793493264105504) (lf 110512261243017)) (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (node (lf 1925315) (lf 882803942785318926) (lf 1925315) (lf 1925315)) (node (lf 140753663541424) (lf 122054918258696) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 1153029265336877124) (lf 7822230220957885309074)) (node (lf 131403519221903) (lf 837764099160358940) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255152219) (lf 1153019921233346586) (lf 8255152219) (lf 8255152219)) (node (lf 2056315) (lf 999876089399001100) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236557) (lf 1116978478823964700) (lf 9445804950002544263272) (lf 18143888236557)) (node (lf 8120639541) (lf 126457260376166) (lf 8120639541) (lf 8120639541)) (node (lf 1008928926708973726) (lf 130849870561350) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889394241) (lf 1071934784022298638) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8117288053041151606810) (lf 1335435)) (node (lf 10625756967207516225564) (lf 86871887822876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 990866690986631176) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803301) (lf 666607516339306504) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774704907278172292) (lf 3195229) (lf 999887084515360800) (lf 774704907278172292)) (node (lf 57728186064937) (lf 138551351017536) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449862223) (lf 1044933529370951694) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 78074720927756) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 13087604776) (lf 655430) (lf 10671546515)) (node (lf 106114751783081) (lf 1117002669220626460) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846119067) (lf 990879886938439712) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 8560280119092047478796) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129237020685) (lf 878304193998700596) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622809) (lf 1080969475765305396) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 135805256138832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141303956119745) (lf 9445723835731228196878) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 84667764621338) (lf 13221568645)) (node (lf 1008911880453079196) (lf 102265185058846) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1459212463387459588) (lf 806241099718197260) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 137454927306978) (lf 720650712538939400) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 1204243) (lf 3506535) (lf 8781695102167609573408) (lf 1204243)) (node (lf 15637881001) (lf 139653010145376) (lf 15637881001) (lf 15637881001)) (node (lf 51132995625029) (lf 9933086740) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 7231817308207136849932) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929289) (lf 14362894422) (lf 1153043558988234822) (lf 88520954929289)) (node (lf 1482931) (lf 9372062967922403770396) (lf 1482931) (lf 1482931)) (node (lf 139103053766869) (lf 990888683031461936) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754468946140) (lf 7231817309306648477710) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084556) (lf 1035935129564659776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389091381) (lf 9371954901322555981888) (lf 8389091381) (lf 8389091381)) (node (lf 15772475619) (lf 15972810803) (lf 15772475619) (lf 15772475619)) (node (lf 3383707) (lf 720657309608706068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 130852219371546) (lf 9597689991)) (node (lf 15369347241) (lf 138549740404776) (lf 15369347241) (lf 15369347241)) (node (lf 128106595131529) (lf 999897532962947084) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 8117450172732132589576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 120958090969136) (lf 83417800140907063963435012)) (node (lf 3288719375) (lf 900822190256504856) (lf 3288719375) (lf 3288719375)) (node (lf 1098999269653364884) (lf 84670381948954) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089207) (lf 7231916387398939181068) (lf 2089207) (lf 2089207))) (node (node (lf 10404224882845128286226) (lf 864774700667502616) (lf 1071984262045827152) (lf 10404224882845128286226)) (node (lf 1515671) (lf 1080989266169593896) (lf 1515671) (lf 1515671)) (node (lf 53332690034775) (lf 1071964475467087940) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204578824415) (lf 96766553096206) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228341791) (lf 1144046261780856928) (lf 4228341791) (lf 4228341791)) (node (lf 15638241477) (lf 1071978769118249054) (lf 15638241477) (lf 15638241477)) (node (lf 3260687) (lf 107762072190996) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 8191345242015231868948) (lf 548899)) (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543137) (lf 666607519627640840) (lf 4362543137) (lf 4362543137)) (node (lf 66527500755045) (lf 6493893499862860808200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 8560172043696106668064) (lf 7379454317793297612932)) (node (lf 11745435815) (lf 116560715481146) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173263921290) (lf 135799216062478) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 958547) (lf 8560280116893024223240) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 3473791) (lf 1044942872669454404) (lf 1237015)) (node (lf 1071961176731410598) (lf 1116987276057837596) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376087579) (lf 882793495881351200) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 9395896332) (lf 8523833435) (lf 8523833435))) (node (node (lf 1946378261) (lf 1144021518205829148) (lf 1946378261) (lf 1946378261)) (node (lf 3825541145) (lf 1008923975818674262) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 140754065293382) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 999877188910710798) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597603) (lf 3309867) (lf 7231916395095520575514) (lf 1597603)) (node (lf 106113677910173) (lf 102265050841116) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231053472) (lf 999897532694511624) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835899561) (lf 8191020976244990836744) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 120957017227296) (lf 7527046286980775231620)) (node (lf 10920940896786378440712) (lf 15436677222) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 184724396580942) (lf 806229005626982420) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 11678081070) (lf 130849266335814) (lf 14429642887)) (node (lf 132504104607917) (lf 1080981568782778396) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718605909) (lf 1071944679626792992) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067573) (lf 9445732841830971326476) (lf 8658067573) (lf 8658067573))) (node (node (lf 88521223397517) (lf 1116999922052169780) (lf 88521223397517) (lf 88521223397517)) (node (lf 483355) (lf 1135039059573309492) (lf 483355) (lf 483355)) (node (lf 141302345490593) (lf 135805658841168) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171569856) (lf 5903651739295679725588) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1220741) (lf 3195197) (lf 1044919782925189146) (lf 1220741)) (node (lf 319523) (lf 117658348077086) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 76970511982604) (lf 125908377215173) (lf 125908377215173)) (node (lf 24428642404) (lf 8560009900915381501960) (lf 24428642404) (lf 24428642404))) (node (node (lf 10134659219) (lf 3178861) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 128104984289417) (lf 138553901154406) (lf 128104984289417) (lf 128104984289417)) (node (lf 64327135043605) (lf 1112510064172433428) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 8117261023746805940236) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349897) (lf 15302418532) (lf 14764703824) (lf 101715631349897)) (node (lf 1482805) (lf 963864888861179934) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 1044933531652653104) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 8117261024846317568014) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18144022454295) (lf 1135014321366990912) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389140509) (lf 1144046259633373248) (lf 8389140509) (lf 8389140509)) (node (lf 1876069) (lf 17181335680) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 8560009907512451268628) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 8781641055673546145818) (lf 11208351879)) (node (lf 12148121733) (lf 1638572) (lf 12148121733) (lf 12148121733)) (node (lf 127556839309448) (lf 1112516660705427468) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773452463) (lf 9127378952) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 3506547) (lf 140749300564016) (lf 99516071190675)) (node (lf 61026184060943) (lf 1135017067461705752) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 10335739930) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 8191147079233580695564) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10404369013426501148690) (lf 878288799225069596) (lf 127558113624156) (lf 10404369013426501148690)) (node (lf 1466519) (lf 9372080988917983051816) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 16576544838) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099733975230) (lf 8781442890692871716878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606352326811) (lf 1035951072684589152) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 1080990369707769956) (lf 8523341855) (lf 8523341855)) (node (lf 57731273482311) (lf 5239505895649074839560) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178773) (lf 9932685332) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3293473) (lf 8781650059574266019860) (lf 1204357)) (node (lf 35736342749209) (lf 92369177608216) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 1112477078017802248) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621353597059760168) (lf 8117206978352254140424) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1171595) (lf 3408215) (lf 10737991712) (lf 1171595)) (node (lf 15503515811) (lf 16107651130) (lf 15503515811) (lf 15503515811)) (node (lf 120960037978252) (lf 12013649934) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056437) (lf 8781695088973470040072) (lf 2056437) (lf 2056437))) (node (node (lf 5838659603) (lf 3309953) (lf 130855037943876) (lf 5838659603)) (node (lf 35737416622121) (lf 7896071240443822080028) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 87966299349024) (lf 14967087323) (lf 14967087323)) (node (lf 16980599019) (lf 1071933684510752780) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361947) (lf 878307491728326696) (lf 6241361947) (lf 6241361947)) (node (lf 12416622761) (lf 1035953270164340836) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 2023504) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969585) (lf 120955809267726) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 8191147086930162090010) (lf 1409359877)) (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 806222408020246540) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 693629114774667272) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430647814) (lf 3514795) (lf 140748226822176) (lf 1216014783430647814)) (node (lf 15637749927) (lf 123159530176596) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 1112485874916261908) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 666609716033650700) (lf 8389599349) (lf 8389599349))) (node (node (lf 13745439023113) (lf 13087752250) (lf 15972810822) (lf 13745439023113)) (node (lf 1080969475564880044) (lf 8486529180390187106332) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332555767837) (lf 98418102419504) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566557) (lf 7231790287708884205582) (lf 8389566557) (lf 8389566557))) (node (node (lf 121506572230797) (lf 954865384912748602) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466155454618) (lf 131954818629690) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564941984) (lf 140754065293392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 693635711844433940) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 990876586591518746) (lf 1006706695)) (node (lf 11611218083) (lf 138549069316126) (lf 11611218083) (lf 11611218083)) (node (lf 8412670170696942895236) (lf 98415686582284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1648386740300070990) (lf 96766150443016) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 14161207443) (lf 3309933) (lf 11811733552) (lf 14161207443)) (node (lf 19998818338) (lf 138555109113976) (lf 19998818338) (lf 19998818338)) (node (lf 121510330785941) (lf 1071955127537877012) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547829) (lf 6493974566855176880140) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 1966275) (lf 17180917840) (lf 828746454143238280)) (node (lf 16443187381) (lf 1080990365010149406) (lf 16443187381) (lf 16443187381)) (node (lf 139103053717661) (lf 135802840023108) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138711704186634616894) (lf 720654010402734094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022421519) (lf 126457260564582) (lf 18144022421519) (lf 18144022421519)) (node (lf 1423205656265441308) (lf 1117018065336205412) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 7047258181) (lf 999920071542030428) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 792714902975676436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 7231916398394055458848) (lf 9740061028098481635332)) (node (lf 1026919682631073954) (lf 15436447846) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 745551) (lf 806225706689396750) (lf 745551) (lf 745551)) (node (lf 1144046262788341934) (lf 1152996279988043784) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 86321931657349) (lf 3408249) (lf 8560289146082511536176) (lf 86321931657349)) (node (lf 7449600047) (lf 8264852999531353325596) (lf 7449600047) (lf 7449600047)) (node (lf 135254830145746) (lf 990876588403556378) (lf 135254830145746) (lf 135254830145746)) (node (lf 141303956283625) (lf 107761535320076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120409073901723) (lf 878304192388087836) (lf 140752387571806) (lf 120409073901723)) (node (lf 1368215) (lf 1135006073687605300) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 120958292295750) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841401) (lf 8117450176030667472910) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606352326799) (lf 1135030260728823904) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114341567) (lf 1135043461646352504) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 7231754255613330292744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326229) (lf 1071938082557181972) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 1044916484390387732) (lf 286725)) (node (lf 122606218076303) (lf 1117019164512288870) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 98416626425882) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 8190984947447971807240) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 110511187370119) (lf 3342667) (lf 8560081971703559094304) (lf 110511187370119)) (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 792711603165724686) (lf 1925325) (lf 1925325)) (node (lf 141303419314353) (lf 1071931485487497224) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117110136348821) (lf 3539321) (lf 999906875724578884) (lf 117110136348821)) (node (lf 131403519221927) (lf 1080956280014962716) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794139) (lf 1112516661644951578) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 76971183226892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 9445777921807710224476) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 131954281644096) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 127555362160710) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 990869989521670158) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335431) (lf 3457321) (lf 720660607472500762) (lf 1335431)) (node (lf 10625612834976808796184) (lf 116558433779736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288670369) (lf 135798813409288) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404873) (lf 5682263782215928414216) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 17985404941) (lf 3391835) (lf 1153009474127577120) (lf 17985404941)) (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 990869991333789710) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7231763265011608305676) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 10604339230) (lf 9445723865418042146884) (lf 10671562903)) (node (lf 167130062790696) (lf 1008916278163537948) (lf 167130062790696) (lf 167130062790696)) (node (lf 16846151899) (lf 12013797408) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 130851279847436) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129505521677) (lf 107215270019136) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 8264979113515059462196) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 122053777408080) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224686273) (lf 8191345238716696985614) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 8191237158922709663770) (lf 9463472261)) (node (lf 864779649745649816) (lf 138548935098396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1613893) (lf 806229005090111500) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 9445426594857286320136) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95667109314694) (lf 3408231) (lf 8560289137286418513952) (lf 95667109314694)) (node (lf 11879653513) (lf 139652339056726) (lf 11879653513) (lf 11879653513)) (node (lf 14430134419) (lf 135799618797588) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 9445399575458545303564) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428900450345598996) (lf 14228217940) (lf 1153042459476590662) (lf 10330428900450345598996)) (node (lf 483379) (lf 1135039057962696732) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 16577331248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975708) (lf 8191020979543525720078) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720662262378037388) (lf 109964250579008) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362559517) (lf 1080987068756918336) (lf 4362559517) (lf 4362559517)) (node (lf 15504023779) (lf 16577708126) (lf 15504023779) (lf 15504023779)) (node (lf 3326211) (lf 6493974571253223391252) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 120956614574106) (lf 2617368583)) (node (lf 15369412771) (lf 105564391079976) (lf 15369412771) (lf 15369412771)) (node (lf 12027736546106338197510) (lf 16577036300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192090799) (lf 882780298453483528) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 3285391) (lf 990888681219424304) (lf 46731190542357)) (node (lf 1433647) (lf 1080949682676662296) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 98416626024474) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 8191075021639542636556) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 17046790270) (lf 1044957166320730192) (lf 50031738724379)) (node (lf 1515699) (lf 131954818482216) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 990899678147739716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358887647) (lf 8781370833098833657870) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52228882882575) (lf 1008922877850550356) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 1080990369439334496) (lf 4362592287) (lf 4362592287)) (node (lf 15369789637) (lf 1112516666074136668) (lf 15369789637) (lf 15369789637)) (node (lf 3162383) (lf 8781442893991406600212) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3293467) (lf 127553281785876) (lf 548871)) (node (lf 7010483411371519295630) (lf 138554572824700) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592305) (lf 806222407751811080) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365787996326) (lf 5460875831733246869512) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 756688309476966532) (lf 3260753) (lf 107762877497376) (lf 756688309476966532)) (node (lf 3154436103) (lf 16107601972) (lf 3154436103) (lf 3154436103)) (node (lf 1925339) (lf 78070023610382) (lf 1925339) (lf 1925339)) (node (lf 1153054011731804336) (lf 127552476479496) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 13153992772) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 864785696924631068) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1112485875721568288) (lf 6241869851) (lf 6241869851)) (node (lf 8523849851) (lf 1044912086343794700) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214830107) (lf 1116999920441557020) (lf 2214830107) (lf 2214830107)) (node (lf 4362543145) (lf 16107765932) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479582) (lf 135805658841158) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926620958785) (lf 1152999578522927118) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597579) (lf 3195179) (lf 8560009910810986151962) (lf 1597579)) (node (lf 10625756967207516225560) (lf 92369446043676) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 869299194036617376) (lf 990890333439754248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789388489) (lf 666607517010395144) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095354028164) (lf 3277149) (lf 1044923081460154400) (lf 918820095354028164)) (node (lf 57727649128457) (lf 139650862661696) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989263) (lf 1071955127135223822) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 8117206980551277395980) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1409163) (lf 120952453726278) (lf 14429642899)) (node (lf 132504104607919) (lf 1135017067730141212) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 1112510064977739808) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8781641047976964751372) (lf 2072701) (lf 2072701))) (node (node (lf 6241361941) (lf 864790093830291508) (lf 6241361941) (lf 6241361941)) (node (lf 9150449853405299277976) (lf 1035937877538422836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12987084341976450596896) (lf 130849266335795) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303419248833) (lf 8560289127390813863950) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10335338522) (lf 10000375941)) (node (lf 1008911880453079192) (lf 105563719991326) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459221259480481796) (lf 1112485874379390988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 24428642404) (lf 87970057289736) (lf 24428642404) (lf 24428642404))) (node (node (lf 1543675923) (lf 3539303) (lf 9445777888822361391136) (lf 1543675923)) (node (lf 15637749897) (lf 16107995236) (lf 15637749897) (lf 15637749897)) (node (lf 46734814781461) (lf 990873288056397844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 693631313126834188) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954912905) (lf 15033524320) (lf 1071984262045827142) (lf 88520954912905)) (node (lf 1532083) (lf 9372080982320913285148) (lf 1532083) (lf 1532083)) (node (lf 121510733455517) (lf 1112510066051481648) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105000128732) (lf 693632412638461966) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990878240020267148) (lf 131954483134528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091357) (lf 9298194946625347829824) (lf 8389091357) (lf 8389091357)) (node (lf 15504007331) (lf 15973376110) (lf 15504007331) (lf 15504007331)) (node (lf 3178761) (lf 87970862596116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 140747824168986) (lf 10134560903)) (node (lf 12148088965) (lf 11678351406) (lf 12148088965) (lf 12148088965)) (node (lf 15570903236) (lf 1112511163147206668) (lf 15570903236) (lf 15570903236)) (node (lf 140203773485287) (lf 8191237149027105013768) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 122057602613296) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 9371810764144247308312) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 135800021450778) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 792710504929165324) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033204142098) (lf 1008889888743620632) (lf 1153049056546455632) (lf 10404368998033204142098)) (node (lf 2023609) (lf 1080990365681238056) (lf 2023609) (lf 2023609)) (node (lf 69825498701915) (lf 5369282611) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 8117360104038119899150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357615255) (lf 1144030866671910996) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 9298276029010826690656) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 1153043562411065438) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 8117450179329202356244) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 8560280123490093989908) (lf 9518817198302440767492)) (node (lf 8191210140627843072142) (lf 1144050657881211000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362477601) (lf 806229004821676040) (lf 4362477601) (lf 4362477601)) (node (lf 57731273498665) (lf 7231763262812585050120) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812294652502150) (lf 3391829) (lf 8781532972581023940640) (lf 900812294652502150)) (node (lf 11342766215) (lf 123157785346106) (lf 11342766215) (lf 11342766215)) (node (lf 14832738501) (lf 98415820800014) (lf 14832738501) (lf 14832738501)) (node (lf 811091) (lf 8781641045777941495816) (lf 811091) (lf 811091))) (node (node (lf 2080579607) (lf 3506559) (lf 1071964470836330564) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 1135001674567352348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586587) (lf 1112496870838009888) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 990868890010124300) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069845) (lf 864777999202385950) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639529) (lf 1144031964640034902) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 655411) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002353) (lf 1044913185855504398) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 792718201510559770) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 105563585773596) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 1044933528968298504) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803273) (lf 5903651732698609958920) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3375457) (lf 122056528871456) (lf 1171471)) (node (lf 89464347826477860678582280) (lf 1966280) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 22549241934) (lf 693635714461679636) (lf 22549241934) (lf 22549241934)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 13087653934) (lf 140746078945350) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 9371909845535072895004) (lf 132504104607913) (lf 132504104607913)) (node (lf 51133398294557) (lf 1071944680231256096) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067549) (lf 5682263785514463297550) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506840682651) (lf 1135014320561684532) (lf 121506840682651) (lf 121506840682651)) (node (lf 1007675) (lf 8265006138411358617658) (lf 1007675) (lf 1007675)) (node (lf 141302345474209) (lf 140746078945331) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770506746634698944) (lf 6493947549655459119124) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 1071941381092065306) (lf 13221666949)) (node (lf 811043) (lf 123155906297886) (lf 811043) (lf 811043)) (node (lf 125908377247941) (lf 98415686500364) (lf 125908377247941) (lf 125908377247941)) (node (lf 24428642404) (lf 8781370829800298774536) (lf 24428642404) (lf 24428642404))) (node (node (lf 10403094675) (lf 3195245) (lf 8191237171017337569328) (lf 10403094675)) (node (lf 128105521160329) (lf 16644964472) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262509879364) (lf 999897533499818004) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 8191048000041778364428) (lf 16980549845) (lf 16980549845))) (node (node (lf 6789122479188201341064) (lf 15436636262) (lf 14898937936) (lf 6789122479188201341064)) (node (lf 3825639445) (lf 1008900885134966814) (lf 3825639445) (lf 3825639445)) (node (lf 123709890863261) (lf 107764152582212) (lf 123709890863261) (lf 123709890863261)) (node (lf 69826438225983) (lf 8191048001141289992206) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18144022454287) (lf 1144019867797536832) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389042205) (lf 1026937276695609428) (lf 8389042205) (lf 8389042205)) (node (lf 7047258211) (lf 17181892736) (lf 7047258211) (lf 7047258211)) (node (lf 3293449) (lf 8781370836397368541204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 747680011046158471) (lf 3227975) (lf 9445723842328297963546) (lf 747680011046158471)) (node (lf 15369412781) (lf 14228488276) (lf 15369412781) (lf 15369412781)) (node (lf 15570903176) (lf 1071955127001006092) (lf 15570903176) (lf 15570903176)) (node (lf 1144046262788374758) (lf 990866690986786824) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 3539315) (lf 8191345257408394657840) (lf 99516339626131)) (node (lf 3154436111) (lf 774706007795548188) (lf 3154436111) (lf 3154436111)) (node (lf 52232641372183) (lf 16577151002) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445950943288) (lf 8560081960708442816524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87421711769747) (lf 756690508633669660) (lf 130856648556636) (lf 87421711769747)) (node (lf 1564839) (lf 131953073684526) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 1466438) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881518900173848766) (lf 882783596988366862) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357582479) (lf 131956428857440) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575611) (lf 1117024664285020260) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195157) (lf 990873288056553492) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 9445732846229017837588) (lf 1335429)) (node (lf 53328528793625) (lf 11543969816) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268019740704) (lf 806241099449761800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598295080) (lf 8190993954647226564616) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1269899) (lf 3424599) (lf 990879885126320160) (lf 1269899)) (node (lf 11745419399) (lf 136351925076026) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 9530433550) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 9445804897225986129928) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 10201686040) (lf 140750642741316) (lf 5838725143)) (node (lf 1369129474381430824) (lf 8486367050803601473564) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832853203) (lf 98417028759584) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 1152998479011381260) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 954870334661230632) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 1117018063457157220) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 120958292295760) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358904001) (lf 122055320911886) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 882790194058133530) (lf 4630585349)) (node (lf 106113677893785) (lf 125354795368476) (lf 106113677893785) (lf 106113677893785)) (node (lf 581699) (lf 1112467182681440268) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 84671522357256) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1216014783430770703) (lf 3375461) (lf 8191345248612301635616) (lf 1216014783430770703)) (node (lf 97318121824393) (lf 16107864148) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 882803943187972116) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 81373255860236) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143619768329) (lf 12886040640) (lf 17180917830) (lf 18143619768329)) (node (lf 1080969475564880040) (lf 9150611967044938924060) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057693) (lf 135801497763888) (lf 68725987057693) (lf 68725987057693)) (node (lf 1024117) (lf 666610814874189838) (lf 1024117) (lf 1024117))) (node (node (lf 88521223348365) (lf 954870335869190202) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451705688242) (lf 9298167921729048674362) (lf 137451705688242) (lf 137451705688242)) (node (lf 140752589668512) (lf 14765416540) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195139) (lf 84672327663636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 999883785980477466) (lf 1543577607)) (node (lf 12148088995) (lf 139648580960286) (lf 12148088995) (lf 12148088995)) (node (lf 8412670172895966150788) (lf 135799081926668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648378493358686254) (lf 8117360100739585015816) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161240211) (lf 3342701) (lf 990888681219342384) (lf 14161240211)) (node (lf 19998916654) (lf 139654620758136) (lf 19998916654) (lf 19998916654)) (node (lf 117112149942421) (lf 806241100657721370) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 720652910891106316) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278472) (lf 16644137080) (lf 999920069864292432) (lf 828750302635278472)) (node (lf 16443154581) (lf 109962706878504) (lf 16443154581) (lf 16443154581)) (node (lf 9298167940976811344076) (lf 13154803780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711704186097745982) (lf 720654011073822734) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52229017165847) (lf 16107765955) (lf 52229017165847) (lf 52229017165847)) (node (lf 1423205655862738972) (lf 131956832010342) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 7852564549) (lf 1112511168515915868) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496369373188) (lf 3195211) (lf 792721500716531744) (lf 1188963496369373188)) (node (lf 1026915284316078212) (lf 1966252) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 745539) (lf 666610818162524174) (lf 745539) (lf 745539)) (node (lf 1144045712696983726) (lf 9127460872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339658901) (lf 3424633) (lf 8781650074967428808752) (lf 99516339658901)) (node (lf 7449468943) (lf 9371657643955939688476) (lf 7449468943) (lf 7449468943)) (node (lf 1108007568553951382) (lf 1112510064575086618) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 8117450174931155845132) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6862900449933387776138) (lf 878307490923020316) (lf 130857453863016) (lf 6862900449933387776138)) (node (lf 2023591) (lf 864793394579767354) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 120954265763910) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 8191237152325639897102) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122608365609119) (lf 1135030264486920288) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 1144050660901109880) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 630578719320277000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 1153002877057810452) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 1071938082557263892) (lf 548869)) (node (lf 122608365592731) (lf 1135033563021803622) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 630578718045208584) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996386) (lf 8559919828922833928200) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 110512261111943) (lf 3178833) (lf 8781442900588476366880) (lf 110512261111943)) (node (lf 3154452519) (lf 102266661453876) (lf 3154452519) (lf 3154452519)) (node (lf 1679499) (lf 806241099852414990) (lf 1679499) (lf 1679499)) (node (lf 140753663541480) (lf 1152996279988125704) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 1044942872669372484) (lf 6641530511650192507012)) (node (lf 105015240155279) (lf 9150341751067296202780) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376104027) (lf 1071955127940530202) (lf 6376104027) (lf 6376104027)) (node (lf 1121531563521933496) (lf 9395814412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 8781695136252470034526) (lf 1286173)) (node (lf 3825639465) (lf 1135012670757371968) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612319) (lf 130849266253875) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590881) (lf 999877188910628878) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597575) (lf 3506473) (lf 720660608143589402) (lf 1597575)) (node (lf 10625756950164884652056) (lf 123155503644696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695665) (lf 98415418146824) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404841) (lf 5903624711100845686792) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 147336437276676) (lf 3440987) (lf 10738073632) (lf 147336437276676)) (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1112510063769780238) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 639588117598289932) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 13087522846) (lf 8781650085962545086532) (lf 10268893319)) (node (lf 106114751783085) (lf 1035937875927810076) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070875) (lf 16577200160) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 140746884644876) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241394717) (lf 878300895061114926) (lf 6241394717) (lf 6241394717)) (node (lf 12416524441) (lf 1080966177230372916) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 135804584968272) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224555201) (lf 8560280120191559106574) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 8560172040397571784730) (lf 10000343173)) (node (lf 1008894837821505688) (lf 139648446742556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 55531042021381) (lf 1112473779751305228) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040943843) (lf 7231844327605877866504) (lf 16040943843) (lf 16040943843))) (node (node (lf 95668115988618) (lf 3424615) (lf 8781650066171335786528) (lf 95668115988618)) (node (lf 15637815465) (lf 16107962464) (lf 15637815465) (lf 15637815465)) (node (lf 8043744303020015894674) (lf 9932529684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564565) (lf 5903651734897633214476) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929301) (lf 14228676692) (lf 1044957166320730182) (lf 88520954929301)) (node (lf 417827) (lf 1144046257217454108) (lf 417827) (lf 417827)) (node (lf 12839492374438441811996) (lf 990888681219186736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140754468946164) (lf 8559955861018387841038) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 8117288054694580748428) (lf 1008911878976176192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389140539) (lf 9150593972437638709312) (lf 8389140539) (lf 8389140539)) (node (lf 15772459235) (lf 15570722920) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 122056126218266) (lf 4764852231)) (node (lf 12148121769) (lf 13423149096) (lf 12148121769) (lf 12148121769)) (node (lf 12027736550504384708614) (lf 990890333708189708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735783) (lf 882780299124572168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 3309935) (lf 999895880608383024) (lf 46732801155093)) (node (lf 3288719399) (lf 1080956279746527256) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653364932) (lf 135800021368858) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974935) (lf 8560009903114404757516) (lf 974935) (lf 974935))) (node (node (lf 32437673615379) (lf 17047249022) (lf 1071978764487606352) (lf 32437673615379)) (node (lf 1564857) (lf 1117002670025932840) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 1112510067393658948) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887615) (lf 7231916388498450808846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86441664369572614550798358) (lf 1026937276360065108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 1117024664016584800) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644037) (lf 1071977669606621276) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211535) (lf 882786895523250196) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 130851816718356) (lf 286739)) (node (lf 8191075032088930599054) (lf 139654083993726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592289) (lf 666607515064238088) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365720846502) (lf 5682236760618164142088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900803497552822404) (lf 3293521) (lf 8117450185926272122912) (lf 900803497552822404)) (node (lf 6912598055) (lf 105565599039546) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 98415820718094) (lf 1794187) (lf 1794187)) (node (lf 140753663492272) (lf 130851011411976) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 990899676335702084) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 1008900885000749084) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087635) (lf 882793492458659872) (lf 6376087635) (lf 6376087635)) (node (lf 8389615707) (lf 1071933684510670860) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521691) (lf 1134992877333479452) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 138551888281724) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 140749501890630) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14167680482238421467200) (lf 9530114062) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 1335443) (lf 3244331) (lf 8781370839695903424538) (lf 1335443)) (node (lf 10625756967207516209176) (lf 11544002588) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1153027620231119024) (lf 990866692798906376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789388457) (lf 81372987424776) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918828891447050372) (lf 3293533) (lf 1071944679627030560) (lf 918828891447050372)) (node (lf 10920940896786848227366) (lf 14228717652) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449731087) (lf 1153019920428040206) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 8190993956846249820172) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 1409091) (lf 122052099571782) (lf 10671546503)) (node (lf 106114751766697) (lf 9298113862040845713436) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332555817045) (lf 1112511164489383968) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067579) (lf 9445723834631716569100) (lf 8658067579) (lf 8658067579))) (node (node (lf 6241361933) (lf 878307492533633076) (lf 6241361933) (lf 6241361933)) (node (lf 1531963) (lf 1144024268595511348) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 130853897093200) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770506747171700960) (lf 8781650056275731136526) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1155205) (lf 3473719) (lf 990876586591436826) (lf 1155205)) (node (lf 1008911880453062808) (lf 13423067166) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910645915652) (lf 882803942651101196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2981988) (lf 8117288043145546956808) (lf 2981988) (lf 2981988))) (node (node (lf 1812111379) (lf 3211625) (lf 882802288686039088) (lf 1812111379)) (node (lf 101716705222793) (lf 138553766936676) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327672045637) (lf 990890334245060628) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114389) (lf 693631313797922828) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349909) (lf 15033983072) (lf 1153049056546455622) (lf 101715631349909)) (node (lf 1466531) (lf 1080956280149180446) (lf 1466531) (lf 1466531)) (node (lf 123709890928845) (lf 999897535378866224) (lf 123709890928845) (lf 123709890928845)) (node (lf 140754468896988) (lf 693632413309550606) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 990879889489035404) (lf 1116999922857476160) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362510365) (lf 1117024661869101120) (lf 4362510365) (lf 4362510365)) (node (lf 15772442787) (lf 16577839214) (lf 15772442787) (lf 15772442787)) (node (lf 3211529) (lf 8117288049742616723476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8191345245313766752282) (lf 11208302727)) (node (lf 15369412777) (lf 12483657786) (lf 15369412777) (lf 15369412777)) (node (lf 13490487432) (lf 1044912086343639052) (lf 13490487432) (lf 13490487432)) (node (lf 131407411994799) (lf 8560172030501967134728) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 127555160834096) (lf 83418980840616371454885892)) (node (lf 26941189316623) (lf 1008916277895102488) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002017000365523092) (lf 10335182874) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023639) (lf 96766418878476) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426501156891) (lf 1134990677303123992) (lf 1153052355081388112) (lf 10404369013426501156891)) (node (lf 1564851) (lf 1117024660258488360) (lf 1564851) (lf 1564851)) (node (lf 53332690034719) (lf 12013142086) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881521099734106334) (lf 8191147080333092323342) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357615247) (lf 1135024766928781398) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 9372063005305799114848) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004484) (lf 1112519965414375528) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3326223) (lf 8191237155624174780436) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 8781641052375011262484) (lf 1106053)) (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575985) (lf 720650710592782344) (lf 8657575985) (lf 8657575985)) (node (lf 66527500754985) (lf 639585919246123016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812294652502148) (lf 3490133) (lf 9445615759235775758368) (lf 900812294652502148)) (node (lf 15503532199) (lf 125356808634426) (lf 15503532199) (lf 15503532199)) (node (lf 13758931085) (lf 135799216144398) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 9445723832432693313544) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 3211649) (lf 1153029265336959044) (lf 5838675991)) (node (lf 1071961176664227982) (lf 1080966175619760156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255135771) (lf 98417028677664) (lf 8255135771) (lf 8255135771)) (node (lf 8255135803) (lf 999876089399083020) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378253) (lf 1008893187278503966) (lf 1946378253) (lf 1946378253)) (node (lf 8120639513) (lf 1135030262943416416) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 1466448) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002337) (lf 1071934784022380558) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1089541) (lf 3457327) (lf 96767358402586) (lf 1089541)) (node (lf 106113677910169) (lf 13423050780) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027619828400288) (lf 1112516660436992008) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136905372803241) (lf 7231817306008113594376) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1215997190170861574) (lf 3440993) (lf 127554087092256) (lf 1215997190170861574)) (node (lf 11879653543) (lf 16644636792) (lf 11879653543) (lf 11879653543)) (node (lf 184724396580942) (lf 1112477078823108628) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 13087703092) (lf 14764703814) (lf 1253401)) (node (lf 864788446912544936) (lf 1080987066340999196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718605853) (lf 1112519960582537248) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 5903624714399380570126) (lf 1056893) (lf 1056893))) (node (node (lf 86322065875085) (lf 1144021519816441908) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341787) (lf 1080969476167958586) (lf 4228341787) (lf 4228341787)) (node (lf 140752589668572) (lf 140749501890640) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482770504547611443392) (lf 7231817312605183361044) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1613957) (lf 3309885) (lf 1153006175592693786) (lf 1613957)) (node (lf 1368227) (lf 16107421726) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 76973800472588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 9445453616455050592264) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3244397) (lf 8560172052492199690288) (lf 14161191059)) (node (lf 8560118009301034123400) (lf 16913399932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12544308438262509879316) (lf 1112511163684077588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549813) (lf 8559982881516640485388) (lf 16980549813) (lf 16980549813))) (node (node (lf 720660063086346376) (lf 1966219) (lf 15570108496) (lf 720660063086346376)) (node (lf 11363716797751741530132) (lf 1144008873956327454) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218653) (lf 135802839941188) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747998) (lf 9445426598155821203470) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 34636831121435) (lf 1144021520621748288) (lf 34636831121435) (lf 34636831121435)) (node (lf 1423172670513905692) (lf 1035953272043389028) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 57731139264581) (lf 999920069864292403) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326217) (lf 9445453623052120358932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3293511) (lf 8560289133987883630618) (lf 1122313)) (node (lf 15369412741) (lf 15033794656) (lf 15369412741) (lf 15369412741)) (node (lf 127556839309448) (lf 1153019920293822476) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080995317913796782) (lf 999873890375745544) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 3252619) (lf 8560280138883256778800) (lf 117108525670547)) (node (lf 7449468967) (lf 900806797361922076) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 990876586591281178) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 882782497476739084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102815008792731) (lf 878294296783290396) (lf 140752253354076) (lf 102815008792731)) (node (lf 1564823) (lf 837768498280611892) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 2023494) (lf 69825364451415) (lf 69825364451415)) (node (lf 9408965512754617893054) (lf 882783597659455502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606352326807) (lf 131956429316192) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575599) (lf 1117024664419237990) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 5682227753418909384712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 999880487445512212) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 9445777882225291624468) (lf 1597573)) (node (lf 53330676293663) (lf 102264782405656) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 1112485874110955528) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404901) (lf 8559928836122088685576) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3473751) (lf 999887084515278880) (lf 1155085)) (node (lf 15503581351) (lf 138550948364346) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 16577052686) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 5460875833932270125068) (lf 2007251) (lf 2007251))) (node (node (lf 5838659591) (lf 13087473688) (lf 8191345268403510935620) (lf 5838659591)) (node (lf 1369129474381430824) (lf 1080969474154692636) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846135515) (lf 87968916832288) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 120955675049996) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830101) (lf 131954482937896) (lf 2214830101) (lf 2214830101)) (node (lf 16711622837) (lf 1135032461966671972) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 135804450734160) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224751857) (lf 127552879132686) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1409392645) (lf 3260721) (lf 882790194729222170) (lf 1409392645)) (node (lf 123705863938201) (lf 126454307012636) (lf 123705863938201) (lf 123705863938201)) (node (lf 1614019) (lf 666609714087493644) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 8117261021547782684680) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593105864873598982) (lf 3391845) (lf 8560280130087163756576) (lf 9961593105864873598982)) (node (lf 128104984289447) (lf 138552693194836) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107619411) (lf 98416223371284) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 8117234002149041668108) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143619751945) (lf 13087801408) (lf 999920069864292422) (lf 18143619751945)) (node (lf 1080969475564863656) (lf 1080990364875931676) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725718556701) (lf 98418102501424) (lf 68725718556701) (lf 68725718556701)) (node (lf 1024093) (lf 666610815545278478) (lf 1024093) (lf 1024093))) (node (node (lf 121506840682645) (lf 1116999922454822970) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004372998078618) (lf 1135039059975962682) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652128) (lf 16577691740) (lf 140752589652128) (lf 140752589652128)) (node (lf 3227907) (lf 8117261028144852451348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 1044919782925271066) (lf 2617319431)) (node (lf 15369314467) (lf 11544100904) (lf 15369314467) (lf 15369314467)) (node (lf 56630687948871) (lf 9395658764) (lf 56630687948871) (lf 56630687948871)) (node (lf 1648386740299874350) (lf 8191147077034557440008) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 999895880608301104) (lf 7748434236364146507923)) (node (lf 19998916642) (lf 139654889193596) (lf 19998916642) (lf 19998916642)) (node (lf 134705007206597) (lf 1112485875318915098) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 720652911562194956) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635262088) (lf 16644595832) (lf 1044956066809086032) (lf 828750302635262088)) (node (lf 1098979476296319124) (lf 1026915284315570216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265136760400524181660) (lf 16577495108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711701987074490430) (lf 87970459942926) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636831121423) (lf 136352865214584) (lf 34636831121423) (lf 34636831121423)) (node (lf 1423205656265392156) (lf 1117019164847833190) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 13134604255219359170628) (lf 1044956066809086003) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260685) (lf 8117360107336654782484) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188972292462395396) (lf 3244363) (lf 96767761055776) (lf 1188972292462395396)) (node (lf 1026919682362589316) (lf 16644407416) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 181425459019842) (lf 693632411363393550) (lf 181425459019842) (lf 181425459019842)) (node (lf 141303419363561) (lf 990866690986868744) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525703317) (lf 3449251) (lf 107757508804676) (lf 117108525703317)) (node (lf 61026049777679) (lf 900812294920142876) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254360342678) (lf 999897533902471194) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956185273) (lf 8191237151226128269324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043492070650799079562) (lf 109964250284060) (lf 8560289170271767347292) (lf 8043492070650799079562)) (node (lf 2023575) (lf 1135009372222488634) (lf 2023575) (lf 2023575)) (node (lf 69825364353055) (lf 135804450734150) (lf 69825364353055) (lf 69825364353055)) (node (lf 70927023841345) (lf 8560172033800502018062) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 87421577519247) (lf 1144037463741677664) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 1144052859924365436) (lf 12819325087) (lf 12819325087)) (node (lf 108203214755541699262988326) (lf 630578719991365640) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375385) (lf 9932767252) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p37581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4660b78171023247ec0f452bfa57e4b2c23d81d103f60814979902325eb065c97852f3a57e11ec820818b25e30294977c7d925db241c40392e9876605ba95fd2bf092a126477d52bfa596128c2c9848325d2125c95f8f790eca16340fd911925d7168c84652e98942128c7558f1f0b26120c2d18ee11e4a07ec973c7650b194b960258092a5c70c4433e528391a6236c48388b3100e1f8494152e1a5a2028a96fc73f035e4b76328919f01494b6e32892d9a55222ba96bc42308520e0296ac481090e4b4e1a8834f00694b468cf8650a59f4acc06452cda2e2168c85a52cb893a4b2624f9138a58f00e415691e8a58b1cb432852c38f7219ac3d952c19166210295fc4a122354af60fd858aa577224445884b308f6150293bc04124ed4ae602a849509c2115a95bc03f033a028295ac091011e0e9c0ac52b383ea07e41c052b18512463a957c5a309714ab601f80a72557467c32752a99166236a953c05708b54a96246858a8cc7198c249485f8dd6100442f47738dd61dca951c71f0e8d0eee1a6835f0776014c13080d500694a861a580fd073a0d7a949c09d069a4a4a94fc2f507c51f963f289070f994a7604e809b042f0dac1b38216a49f493c4ae529b8b62158a442c88508fd4a664338888a52f12cc94ac7e310b62242949c3ff07751c163748704a523028c3ee807f24a323dc3e847098dd20e9431a8708a38f1ba4384496b891e16344b58588938f494448649978ca21f9c4cac90911a925b637491c692d7027404d83f90262083210fc21f138e265c4b6421f932a087c4b5499584462652947c3fb0f3a10d2946c3f90859283e3bd8a0ea517243c48652898a26078c0b65287848210ca942c0cf02d94a0e050800302d9219e4848866a503480c226527f82da49f68d287d8a4ef49dc050527b826249e626084fea4ef112c93ac7e310b621ba3f4c87511ee1fa24b4c9250436247210fc21f12d1265e10d8223132d189e313926ea4e7027490e5271927a25743c18964a4df0a5c305526b87ee49aa936c5910b7549ae149832b062149a637483a90d9618dc3815267880a19da932c6d30e8d498e1d083fb066a10ba4fac9f50f02283a930c1030abd497e37086bf233a1be444cd251113146e615783632372207a8fdc36323f6204292ec1ad1da509c62008270a4b71bac38c876ea4b3242c44a5257813a026412081c4a4ab0d2c1cc86d706bd494e376861f2479494648788f8856b0e5437082b4a49f25843c4893c904b23a4412524d86d20c42138c09d069a09c2925c39904fd492647f88fc932b08744ca523f813a0d3491f42b5856a1be4923c82511d224024eac34b07320d7a109c2130f021e344ea923b8e321d1a4e8d23b11f5084e3c3878d13a1083e1078377042549160ca8ec6a487089c920c7db10c3242440b47498dae1d223e4c7c910c148fe1fa83ba913f227c464c8e9119123ae48588008f971f2c4758696a47b1714305523b9216211242fc7250ee521263e5884906c5208e42f88ff1045230e48788c2a47305141b191b90ffd46fe8df919c9f6706947d952378d5e0e02401c19903163f3a3e3c7c7100546661a69198a46b0d3437587250d6d48ce461890f0ffd48c6461890f103d48be4878898a45b1c643b8522b837e093a914c44b244603b2913c12302b5489612b82a2a44721ac910c8e50ff1487e290817e8e9f0d341de86a307011d2e3a7869b0e9548761a6871f0781486e37486cd23e548661a683baa42f1ba490b485d8daa1d321f1c3e3083a0d8c8dc885ca3df1ba48f744378dda0a6c2e6860882bf1a6c35684ea82af057c1b58156886710dc1b38432a42f0ea43678706a42b2f3c5fd877f17f9484e0df84e10abd484606a817ea41f070402880aca41b1b642f7520b837a482604c804d0159481e0ae81fd070148161d1823702b9109e21384210701480e46b920191ee21a28ffc499009a070c05651fd874a1c228cbc051232d47ee47f884ca3ef1ba48fb51f98132014424b80aea3ef0ea438444f187420e9c12644e989d21a7c27849138d361ab4273483785c202ba180c6e307e21d7c180891311d220da8fac2970c1947ce1d48706a3e30eac38451ef87561c1a8f6c09b018947ae3668700a3d3028c19087db121220ea8f3c9071055479621d85db007a11328f1c5db0c9d47860d7873f014a477e2a191dd8fbe476e47288aca3b307548ebc067095202e23e1c7c3106547560a68106a3a711343e0c7c110d1474629186b6905b242441651cf85e602ea8d0d1a1105947362938492a397018403f51c985da0b6a8e3c6cb0e0947161698090a3870e8c21a51c189ee46fe34b889b237b242c47647c18f821f740514871920e21c28ddc025003a02428dcc90f109146de1628090a36b20ac48387d8a367019c05d51b1859a02428d7c041014546b62fa8b8a81f7101c38c80faa3571f648d4c9070fc9469e0a58380a34b241c40351a39012468648487e6a33f236c45987e0917322ec45c519d897613da07dc6eb0b0a1e5c3b940f181e203ec01a519b8dda0a5c1c05199880209c639283be84bf097c1388034a32f125c22c5195874608f40ac519387ca087c20e51918dd619cc5fbc29f0c1d2dbe5fb861516dd2f965f1861317c913f609484fc857f0b4415f8380a31f17042fe518d8922122c134c25b04d200d2379c6e10de5) (ReplayFast.packedGroup 6 0x4b7c8a253979bfa4e5696f8e74a7271d9433c5213892a484a9c8c71f07794e3e22186b6a71b0114056538b826e01ea9c4c1b701aa041a9c3c80726f14dee0d9937b01594e1699e937f0ca1214e4848852a7070e8c216538188f64a0a9bfd1e711a54df60a88380a6f7120c0bf537988f64a129bbc14d011d4dd6172840b06454dce46d8e2b11663b343f080a4a6e30b8c53e536f9e1e4b7c8a1536d829e0e0435a84fea6d7013c05646018c0244aa9b4c06b23d94d9e8258ff1264e44b29b2c4c90a894d8e1d983daa5db08149934eb981363ae410292ed204a065c76e4eb9830e4d8c76e92ed033e149c9088eb8a6c7061c0d181af032e06a484e9025264e3f229b0c8e510a94d7e42d87e28c0318049974ff7807a112a3aec13700f91a460cb80a48c0318040e8849f08f61a440fd81ef0ca241444698907100e3fdc3ae8f0a9fef026c23d83b302de066c0c9913f23fe3fda9aec47b03164a0a9a8c5a709714d2e3b2851b0932070c2d7855f26621622348c6912591211e33f87610cf11a4630081d1040a211c348909b26a2063482b86510b4e4d2a9a8c41526a2415c32885a711b208ac40cc8e510312b4e5698650908f18040e88205108e10549ae818d26a14d7604d8e390ca201ac46a80c512120b949adc83b06454d467158650a68b0b9499f832310564c364838838a5db068c0c68ecc9c5711ec569d2ed11a5211e30086511c924bec469806b120e20ac99f91ec8ebb065c94146918c020814348875d108e06340d3904e908f211c328484d921222aa423c41511b2239442a88ad07b62b4c1d9904e8ebb18040e8847b0ca24bec84e88d303364bb2348c601040a4c342508e2b093e194424c87650a3616bc2c486ef041208140e888d311aa2364483890911ca205c41d8855268210541918325050e0aa41568691030e06340cf855f26623ee2348c779044a0f6c1ef813f027a0d141f4869111fe24441d983b520a63ee43ae867f03862d1a348c84d108e0d8c3488356a683201c377851b0412074423d92fb076605cc0b780cf030e3f242af933189b613fa986d30d121220ec04d83190ca24c8446988d91dba3b3448388e5082a06344158855064a4cfc15280c5263f005c012931e9c57128489d4601894618047c14d918ba61172569c47b26a1180604d84a11c56127c99893250c0239dc73c8c251cf616cc3b2858d0b1e148c061807109fd1806998809b0942127c30093412292194499088d311aa3c2c4838909105620ec06382e506460c8415682dd228e0f141d9867f20a206cc52046018942127c715934501360c648a88d910e96194446a80c715ae2424172868f0cd219ac41d861115a62b7c1918321051218041f3875f268f231c47f8910a683128424f8e2b26624d1404d85b32682030c063807300e20b949a3876526b316349abc58f26ab148c9a9c6ef09fd4d3e1d98a9ea68f11ec6c68d8925ae1944126824b11a6235446b8137030e06f40d98907121223dc7fd9055100e20ec3fb80cf007603ac19183c302e14d0625093410eca16342c784890906123429386ef013611ec328932111a6235c46c8f091d9a241c47b88e5033620ac43488ad0a8a132499f80c90cf219f400b80730cfe3c3491e91e508ba3bda9a2d33926824d1499993211e154d169908f10a6834c84787533981364c4c00b80c2a663128c2508e2b093e11ec99c809f263a4d0499893370ca24d1473a5341a592426c715847b2682194446c88e5115a4d1c9a89144a68f19449a3934f0eca1634246841508f6235446c890911ca20ec4568323064a0b9415686790cfe45049a8c5a326554d3e2c9934d8ca24d2e46a89092693222425c5347894211ec8a18651268b168c0d3934391b2476c2a15341a13612847159339227a146c9848499082a026c99a87630eca1da46c4865111aa236448488e510762154191832505ca0a9415680c9229a005c012802700e601c4249838126820d4c1ac83df033e3fea9a0c27f0bc6192a99fc2e5267b0ecc16e533b8a36163299cc09b213e1054986890910764c5a99bce771cf239ec999c51b0eca4cca84fc49f0942429484f90a325fa1d9484e93358a364cce2d7858ca6633d6c76e931d1c9138ae2518e2b1f054cbe2518f82a65b1b543a3531d81324c72995c1a70a8538ae71580990ca22354484883b018e0b9420b8322a65310fc24b80510bd61162715c65111b622cc3f084a31c563a9c97080a525be065c01f81871f0a3d3479e9323813a4c9a715c65111b622cc3f0809b26464c946fe92e1014a4b7c0cb803f030e39d471c8e2b264f035490f532581364c72991cf07264300e4970531f87be0d4c1718278a63b01ac061531b8346029298cc0d50a4e05fa98bc32305ca031a98ac55715554c4e24c809b26230704056530f8cc61a2a986c8d50ca14c2e01c80a2a6131bbc3758590a60f11e42c985630ac207a42649276a60b120c981c6ef0dd61622980c3710d66182297fc6810ced4bde164809283d307a424e92f70b4244f297cc35304fd4bde24e92f722014b2e01c807e83d34b2c97c81e8a5fb4b7c76e52f9893a128425192f70b464be297dc1fb040a409297cd13b0906164c3b2858d1f0607ec84d52f7892a127489b52f383164adc067927ea57f239440551fb8d0619e20f4c4a31ef24b2c250859309064afc2c687652235)) (q (ReplayFast.packedGroup 6 0x429420a87f9030e06340cf905724223ff23fcc49901321fe40dd817f12fa2c7c01184930cca03223fcc09920ae4d14063475d8942127c98e93370a36126404c9151214616bc20a85630aba061c0e181bb09923fec82a813f019e00ec07687f70ff223dc472883d0fa60c8c17280c900b201f20f4c60103d23c2484f84a30942127c3ae8f1126de1cdc8a2939903f61d948979325091a149c9cb803901461f843ed88b3121220cc3e792df0136413c99f80c90cf2016433f93a3228144be0fd939ea13f1cfc896475d8c0207a4784847b09461d7420a81a326361f843ec87db1166241c4848841100e205c19182e51e224b2484e81d1040a111c2d192e9209d427604d80c69e231cfc7c24f098e7e3c223aed2fd2139111e20a822a83d318040f484471e224eac9648f05225e12b43ae8f809e9b4cf41d98831257e05ba3aec09b0e6e44d42da872d1e9a123429092cf209643fc0cb86910fc21f643ed88b3120e242446d88411066201c3e7864f213e174c3ae81d126f23fc40df84e10acd1d76244809b0b6a35bc6b99325019239c400b805900e601c401c845d25ae15343ae82489e9b1cb423d85630aba061c0df81b509923d32788c72d08f6146c2d885630aba061c0df81b509923c447828f4d9fe24bcc8254f118a36128c2508f111d4e3e2c7a68f3d0e6e02947c687d9273e241c0e893869e23128439b8f10a5e7029401f80cf0fb21f7448388f7100e1fdc9794f1183f64c9428d856908f63c4499b80a500721f643ee890711ee201c3fb930726663ff497d9056a60f11ec7fd905525f7033c979c171079603ba223c1e90c02121c2428495088e4eac9648f05225e43fc39b84ad226a3e042da92cf8e6e44d40208d6f1ae61cb405187e11166236c420883323c644c433f909f0cf219dc3b3860524960dac03892cea4974b5c1c086ff0f71427e1728323078e0b72223c495090607a430084471e0a43fc39b8041226a492c7c084af014644cc3f087d9273e22cc48381d103e6236c403904b23c6065c9bc91311fe219fc84f524b892a43fc0208d6f0b624c142b48487016a07ec99280c3018e39c4039807105ca028c96b87e10fb21f7412588b3120e23dc0c38841100e1fdc6b88d6d0906121c10c852d0e5a11ec191832108220f1c20683d1054e046482581b50ac24d9c0bf84c9019603ba223c4a109461254241860108f61cdc2238ea71f163e347ba939f008207440f980a31e9a1f640cb9283120e478c4038f8926f219fc79e909f837e2902223c6010e6e12842d893050906121c0fd93250186031c2c6858b1e22008c0398071080a111c0c381970352091c0bf936d1f713c46788939f1e1d111e25085690c021cdc0fd9337090e0c6405287e11166236c420864f0ba6111c786c323064a3b7617282a501923ae600b8d8b804a38aa223c0a50fc222cc46d864f0ba61f6c48487cf0fb2241c40387e310b622442d8848303f6180439b93050ad21254243872d063210441e3840d1b16032400b802500b201cc038844726664e746c7910b0702478c8a782cb1c570b8c13e44478072111c153807e9b1702943f088b31066361e17282dc888f12842518483043211ec6c38d8b0232415425c81b5260d07a69d6912b0946128428d81e90c021cb439b844719263e2c40dcf8d0b5e156699987650aba49ec2c444478946206c250851b0c021cb423c809b088e38ac20a931b0fc21f6c45989091082205c19182e5018e0744102822b0b264c1c2ae81c5099213842ac4e2b8a3631647888f0f0b5e4ccc3b285630aba08141048589266207122acd2772201111e250851b213e3b7485290a325f61a442d787650fb21624483934083d31804242849503d2128c25784ad1e0a426487f9133225e1cdc98d8415226a1f843b288b311b621048f183230ab244c20f4c495090a121c300831903d24eac9648f05213243fc7c087372636105489a87e11166236c420864f23c60c8c19285d322620b94152867f0cf22aa40628767085a005c012924a83d3121c23d881b03d235cc78290991f02029420a87e11166236c420864f06460c942e982e5054a031c06281d1041608141048017004a01cc825827f25e6111c7f841e983d2206e75c8f5b03463a9a0f4c6010e6e125424284830e5a07a4520881b1c563d6a40dc319082a28d421987ad14764c1c78341e98c021cdc2508495090a07a47ad8ea71eea3e2c7c68415014a1d943f088b311b621048f183231f12156617293a883d3155498285590c021cdc2508495090a121c18c8e2b082a4ec49da81d10416081410481c526e6193c2e981e9018a008c00b802500e6111c0868137044a206c4598841064a29c6152827e888f0d2c85041e98c9e0c64172832305c620ec5388a7714fa29d4484843303d219fc22387db23c6029c78653b5a66610cc9d9c2e314e14ec67878d89014a1f8445988db1082193c19183250ba60b9415280c7018a082c1028209002e009403981c5275f09fc850c359070138ae250909f1dba428c97d81d1014a38ac3f090a1116620cc99f53ada59244aa9d5c8eb226612ac89748eb8942127c8a4489591d62252850d089214a478c3b290a1275319fc33c53a78cd60b8c5c253a58a364ccc91d858ca7470ab403f53a1826e04229cfc5b325cd4e763b6858ca7371a74355874ca7334b7c89f51459e22) (q (ReplayFast.packedGroup 6 0x105c32888d311aa2364483890911ca201c41d8855267e07445908187031a067c82a905d2006148406a855f03061b549514b21894a129c24e916708f60f6c1ef83531fee148482e937902da400c065804d0386043c2a58b209fef0ebc6d38da3093202641d9905d10f306ec590897d0306157c24980dd0daa3c42405c51b26ba026418c8433093a3fdc20a880b0ca2235446c890911ca205c41d8855262e0744102887923fe4d1243cc49d10f14846253849d20c24de48034879882a126404c831915521a2c9a081c3164225f42af84930daa19243a3480b89320264253849d0e5a1cdc2b1855d1b7645bc6db8187038606ec26492112012418c88b80cf10f23a1c98e936903a20b949bc880b267a23944184ff78a364d7418c8433094e127485890af0e6e105c32888d511ae236448488f711ca20ec48b886910aa4d9c1029027093a126423c832305ca4d8c9b481870326392c2af8fcb099213847fb908aa6cf146c24c8099263a163472587510f1e1bc428d858d064a0c8c15282ad05ca42b406480270926198c3368bd10c7a1b4c9d2535d895212749b3935d1d523d747cc873725a24c6a9b3c4a5093a45a439b92d10ab14d7624e851b24924bb620a849d25da074410292ef0e6e194446c88db11ca22cc42a87e126363b3c986c18d26c54bbe78e846720c54bb620a8319094e127484e858d05ca4bb439b865111aa24249ad52ed88664e9c8b75249813642c476f87370ca2236c45987e1014a061c0cb81a9204e4bb47e54467831a11ec977931a843f07a425384a9094a127410f865111a6236448388e5100e215423380990932492464b8c951f263e5c7ae851b0eca4ccc20a858903a204c49a58f3f033e4de41ed8f4f075e06ec0c18563006203743a18e7aa4934c34924533f882a4c5e04c9316a61b194446c88e510aa2354484883b102e234c4838807094e127428d930d267e1d94999858903a2081410486ef26964d069a2841506460b949b49340a68b06340cf8fbaa6830f6c11283b31f7604fc71d533f882a11ec19182e526d23a14027933f03a20814830818d0eba05b41ef8225200e032c1a981370386041a99fc099018d4c36253849d1a4242bc99981d1040a0824813934b1f96064c9bc4467843e194446d88b30fc207a4254849d0ab2119c754931b1eb91566252849d1e2e4c6c855446783d2087c32888db11661f8423388d3120e201c24e847b26660744102855926363b3c0c692e8a5e711ec98d8ecf031a4de40b683df044a3aec0658353026e042a2accedf204e065c9c04467894e1274857931b1e35087e0f484a70952129424e872d08ce12642ac84670e5a07a410f9248a453174c3275055830e06342b1852120b9087e24c84a7093a146c82a85630aba42bc0c381c3037610548039061019e132428d8499094e127418c92291d0a1d7443c81d1222a014426f84d9043d48a698e936903a20b949bc8323261a201a43cc04308f204fc91444678e5a07a425384a9094a127423388790ab3325c7c98f970a36156243cc1e908ce1cb4253849d10f24926252849d22a921e682a915888cf1cb425384a9094a1274242849508ce3e4c7548f971eba3ddc3b281a3014a49243f08f95116619fc42092f288cf1cb4252849d22aa1254253849d063211ec23c84671dbe3c6c77c933325f60744102867f1d9e3c640c685db23c6234c46b890711ee201c434816d00061132233c4950906129c24e8319267e1d9499992fb0b120744102867f09e6127423d84792682422c81f9113082a068c98d935d0fc21f8c3ec864f1166216c483884110f2201c192816d0c2a0024233534188f6010405187e10fb222cc48388db100e478c856905f03464ba297dc76525f54cfe23d90af082a068c98d87e10fb222cc4838841100e0c8c172909d03a208149749060a66f01042ed91d2a56b049495a5307909a222297ec8d51212222297dc7b50f5e0e94216820b061e16342468678a5e71ed49ba8678a0ab4ccc1049054a59f125490847f581da1f3c041c9090fe90206041800101014a6e09b824ca5030ddc21647d1864a1f4447b883ca4f7478c2ed9280a42310fc908855ca4f3137c26c8f10a40b049490252498082478c8cf80a6a423137c26c8e7a8ec74ccc3b285890dde49ea10fd3090b1613fc094812d04324c242c5858d09fe1d8c3b4836b06e604cc35b842d0886087c24985cf0069451647b87f6a14b033c0b8509fa49222da82bc807120e219244ec8ff11393ff614983129dbb174c76e4f09869a0ef20f4c1e922551d7609f93790c0308944038907102907a630081e90e7e44da0f4c49f094607a4300872d09321d740e08d8f1f0e364e02793129b1f146c94d475d8eba4b2240ec06b008a024240dc8910ff3216c40e475d83d2126425084a30c021cb428d875d19263e2c39b881a8ebb12840f486010e5a1d740e8820504121cdc28d849901320c647849055086642946c78d9320ae10540c687f91ffa070c2b2897d09c6136c73dcf1109251fe69bc8807120e20e440a8325044a0a9409b813f0ff239ea82ac51b0b5e1d942ae85891ff71bbc93c4f118c92191c35b4f098a3612648a890a320aa16bc20a818d0ac6070c7fd9379100e241c41c8815064a08941528137027e39e43fcc06b008a02323aec6010e5a07a439b851b01320c643ae93330866) (ReplayFast.packedGroup 6 0x7ec96f91610aaa061c0cb81a90cc1155624e84a71e3612948b381fb264a3a1401c80a30fc222cc46d864f0ba61f7447b87f70fb624243e787d9120e201c420932125be458404d83190aaa3c322d6c4c10d6d155625284a7093a459c2d880611b5a36c410c84a908f6102c20883c7081a0f442aa811902e20a9c067807b200e156609b81bf0491155683081b5243e092433080cb026e03aa204c2c902a202321f4c6050dfe0e021ecd3430ca10ef615691ca843f23b434b411383d212a4252849d08f6087c08983bd22ba3e4c855873f034e105432888d511b2242447288171076215445683df07b615141a984c907b207441f485590b5a400a1f4c4a5093a12a41f48f9287b3132420a8099263a3a041d98323064a417417282a5055a156406491652006005c012827f09a217ac88843bd8226087c0f484a9093a11ec1de841507b207442aa8f910e7e069c32888d511b22424472881710aa22b41ef83db0a8a0d4c26484090ab23cfc2d6c0e70449156602681b701aa043a204c4a9093a10222aac3d9093a08142aa818d034e416a2aac3d9040a074420a849d08f615542ac865111aa236448488e5102e20ec42a88ad07b6119c2a283e9882a0f7c36483db093a0c8c192822505ca039c9b483e926c638ea1f4c38707d20a1c1a1813d06ae2114485884b06c60ecc6754559882a0c6423d872d0e6e1cfc8b1905b08ce05bc4038907107220542ac915f0cfe4bec2c9822a8ab30c8c19282e5055a4da473f4555882a129c24e847b22c2418439f865111a6235446c890712122394403881710aa22b4908816d07be151402680cb06a61324086813704490f6620a8099094e12a424e847b0aaa0f647c88f970e7e194446c88e510aa22b41ed85430b2616947cc87650b1a149c2044555830e06340cf81a709ff416c98c900087b3105404c84ff0a4e0f6432888d511b22424472883b10aa0c8c1ed82e5075e0324011818489ff4c7420a84a7093a11ec27f841522c2418439f865111b2239442a936289ff0f6432888d511b22424472883b10aa22b41ed84670a8616942aa859309fd15561d9906289ff10543b2858d091a0ecc71d8323064a0b9415686790cfe417a233c3b320b50f6639f83d888bf009413e43d9893a454a1dec21f03d212a424e847b21523d7439f865111a6235446c89071212239440387cf10aa22b41de81d1040a409c0cd92e8877b07a424e84a91eba087c854811301320f641de83db075e0ecc8138527030a008c06143d9830e066c0d6902726323f2a1dec1e9093a129c857841721621d9420684111a3e087c8548113094a11ec2a285430992164c2c685270a4a0ef42d688b7116a23fc48788fd121a1d7c5a68b470f3e1d345a586b90ded0ef624e9027081a10442548f5d263a392c0308d1b1a3e129423d81c9009a0ecc1ee811902e20d4c15380cb00064e2c0864113843e07a4252849d022607ae8ae92df1e2d044e10f81e9095212740898ea925be3e42089c1e9093a087c1ec8559082a11ec08981d1040a072c0f5873f0ca2234c46a88d911b6241c48488e51166201c40b8855115a1f849b292f283d73c54233905a822707a424e84a7043e12a41ec845f0136156420a84a50632427418782e30aaa044c219874b170e1cdc39f916282271de43b28113161a1eb458841138396073c0b0852701aa4c242c88185069a0ef4356870b09fe044c1b5842d16a22e241f986e30eae07ac48a88bb1025155618c849d094e0f6422f909d05c60c3c2ac84150aaa072c29392e725d915660d181a71e2915565868af5161e10b410e83a315c1117e8b092df1e350f6685492df1dbd087e10f85590b7a07a4254849d07b23e3a204c3b31e9d0f660f4821f0aaa156418c84331fee164c24e845f031a0f64102905887b3067c0c68187082a146c04c81e9093a4c2443c87370ca2235446c890911ca20ec48b88550f221d442c883d9268a487c06e80d909fd0f6604c8c9706960d4c19183d905ca0ebc064840900e601c48504879a0124c9c8314661a0c24c9c803445f83d2087c2aa8559063210cc7fb84150a36126404c84a7093a21e45908583178625f458f8b1b0926117c3308b1c9787126404c849d0aae456c39b8bd113a62f0c249845f0cc22f32590c4150a360c64219849901324c24590897d163e124c98786650c921644064807109fe1a7c26087470ac92c8620a8b2122b53fde24e90a6992f0264026832305ca032401180712662043a2acc1e9043e129424e85af22a915562c984a9093a0c642ac85af086615547548f5d1f32068c20a8a3516431cdc98a4555893a129c2c985590b5e492420a851b063215540e8820525de1cdc32888d511b6242445988170fc24c6c22389a5831a3b3a2aac09b086642742aa8187034606340cf8ecf264e3aea2aac09b10f20b8c5c289a5161a19942aa849290f345bc3458737163e155c5e845598952129424e8f171f2642ac0d184150ab21f843ed88b31212210440b832304560b94405c1d12139087e0f484a9094a127418c821f08664d7404c849910163e4c7ae8f990a36105439b865111b2239442a8879030e06340cf85630abe3d3c79f86d501aa1d1c38f818290f3129424e84a91f26146c2538f97192a325c24c809907b60ebc1d988791e9d202e9ae849901320c6421984a5093a202c8b490ab0e6e)))) (q (q (ReplayFast.packedGroup 6 0x3fde18192248183026c0f7921f0496008c06c841f084a0304473c3030701179e45988e68bc317842f386b69f5710fc23a84589f2f1d4c32f4f4d8a3616c495e4f0d861619da6c8c14d1b213b76029827c9b6301b46d84ec7883e0c2419e4ea98be218fa6d8c06f070136466c881089b5b026424c93109b4f4b2c03e8da5872646e26d0c51b0b62162a6c8c023011933ae91882ae992f11345e6d2030c9d2f0e04c849903824e325b9c041012d2dc601c80968faf216c3eb4097812e12d25b4c4950132483a04bc8890fb6028204ac095002e025a5a6c47b16431cfc2a14b1d80c24b2a58dc3630d2e46f44254b1188f63d32165c2cb07010a0e171827b8506007413d40c5813601cc18680c4961f1b4c3a64af583fe0e02570c51d0d6d2b4e9d584a5094e459a54cd2d90ca52a5e16a8380934b2a5c0d189a4952f3b7c0cb9026950f0b7448bc7c3101921461b1886310a120264848808921f1054853490d921a066c0d39026921b42a40c6905a915708bc430c861115523f632286430b8a183a37dc6fb0f7123b6237863e91b71f3c3edc9090fb5235601c83bc919f233c0cd81ad1e69233e7a181931ea5231e04e9318915b22b4472886a916b13447a0487990f23ca40cd8ed490f3065c0d7906e90d307bc99347238e461dca42ac73f0ca121165b88b690f022dca421c367062521062e9827e90671cdc39f9182905701ac40ac047011919861fc86610429204e1d1928102a9201e20a93b2877f0d341ff83be8fef02649b547f38fe6068c0c681a71da51fce3f981af03363b1a3f9cee3032e40aa3f1c3f7249a10b21ecc47b0e7e0f623afc5a50a851d5e1a683be8cc30dac216461d8e6e1cfc7d545598d6e3c4422184928aab1cdc39f90c289ff0234206c15903d70da418941e9900e03b448387f28233105419141138e7e45d2063c01b005e09f203dc1e9095212747c7811303d2129424e807b0232031c0fd81ef20ba364c0cd915c8233044c03d81e9094a127423d80c703a207ec0f7905d1b26457439f8ad2818f044c03d809b03d2129c252849d26724c9406180c70046005c172937b03d6046427f840d270a38ea08cd15d02324172206c1e9093a044c03d84a703d610340f4849d013601ec08980c705ca4ce4191883b1212235432884ff8e6e1cfc27f9162881b026c03d81130186005c011937b018e0c3c0f4849d00e201cc25384a5081913fe04d80c300e216cc3b29357225d1036206841724320b9427f8651082e102c46988d5120e2424415883b06420ab499e8ce919da418c82f83810b661d9433f86ff0f6d13fe1e383d114de2a6c543866b0cd2099c13a8aa11532298c54b86e30ebe18541449347231d092647f88c683d7026c061801700464dec06382e52672458483081198e7e4e1203dc11303d2129424e807b03a207ec0f7905d1e2e065c23d92f080f707a408985550136129424e932500f6061c0f581191bfe065c0d48e3b264e38b20f5c1eb22ba06bc78b41eb830e07ac78a819b035a3b3c98c8eba83d7061c0cb81a9035e13fa08cc119030e026c0f58f17032e06a482e9327200507ae04d85b10a364ccc984939d03d61cdc328932111ba092423cc85b1085092662d818701360c64191832505ca0a940648023002e0094039807102fe0e0476782e3032609e41ac8eba83d7061c78e8197035221e208cd325082e04646ff8e811d0e06bc9998e7e82330f4c20b81eb02324c8478a8f1d033644bc2938ece83d74c8478b4119a6664c8478e407b82264c940f4849d0aaa129403d8dff1d0207ac99293331d0e1cdc96e407b80f607a424e8113094a0464124915d1e2e119e39f9320849307a4089807b0232155404d83190492127423d87370e7e3c548b180a5225e1f843ec85271166241c82d84671066201c208c171001e0b7a08cc49d0aaa026c25281191e2e368c6d39321014a1cb439b87e122d222cc2da884106460c9417282ad0192459403980710cfe4b5c3da8767249504662aa85b10a364ccc984809b06320464124c65111aa236448488e510762154191832505ca0a9498f80c88233018424e809b063211e439687371e3a36dc01c80a5259e1f843ed91171166242442087cf23a601fc76e832280f7044c99281e9093a155404d807b023237fc0f5d2df1cfd04660f481130136155424e932500f612940f581e90226026c2aa932500f6105c2058119022607a424e847b0ca2235446b88d9121223dc47287cf119e21a445693211e2a15142648f1d0b661d94897848909061494124874d0da61b2c3db867f1e320ab48f291cb1df200dc22e42498f6a1ecc33f86f11e320ab48f291cb0c3a3be401b8d9082331cb439f849d1e2a458c01c85b30eca02943da87db0cfe24248af87cf077901ee20b84a5093a01ec74093331d0d01ee2068411082e102c252849d0cc23c5c8b49321007216d4052872d078e1f643ed87dd120e242447b88070f9e1fdc03d905d036a14842b0921f0492132406580d5026e03b4801407b893a12946d28da100c20864254847b023205c415380cf00f61564801466180c210342088417043212a4252849d08f611e42d8851b26664c2478e8db91b6a36dc9908039014a1cb41e387e30fb21f6c967885b120e242488b886f100e1f3c225807f09920a9c2b08119036a418a2aac09b094e129424e8f1b22ce) (ReplayFast.packedGroup 6 0x16429cbc50d03aa4e5c0b6541d82a236c2a0dc02504fd473678891cca36b0b7c8da80a4a83316442c594178eca16fa3f5c8190fd546760dc919ca82712b4a09541583aa4de69bc80b8a827078405c51cd813a4732a08c8bb0ac9503e2b28183281b0ffc45d540b873a0572a04c05b00f9501e09f807ca80b011405643b9876e0ee458d5403814248843ef53eb8da24faaa00d3f523654ec602493b0a7ff12b40f180bca7fb041c36e8108877f1c7c1df53fb83f64c929fcc0c525664c929fbc4a70bea118293ad27508994fd63f387db01454fce067819125114fc623282e50be219da9f7d30b26be22129f6c2a500fd4f7625693dca7d70e7c3824edd81ae131a088cedd06bd042e088801b02154fa698588db25954f9e8e9830b018a07e40fa92b3057e109419e53e18be2119246ad3e111a94f969ef80a0a7c7236c05053e191b64c2a93bc1ab09a249da9efc7dd24a201f29eec1e301714f6e3ec91a927894f6626880eca67f074499f53d7801611929eac2bd0119241e3f087d90f8646a448353d3a36a47229e8c4d108954f3e3f393cd8fb602929e5c39b0dba0d7a9e4c7d9014d1dde3dc87b70e321dda9e3c4010e4a1dda43ec8c110f94f1617591b286c723241b153c385ca0c829e0c0c300e20e029b2c4af26c94efe95f847ea77b144c442880f02d94eee2838540a34f054c8d353b9a6be02829dbc87110c94ed6026810ea767013c17080aaa7630b3404653ad89d22afa9d5c7650b114ea6067819502d94e9e39483bea74704ac0978034a73346a405c5397a57e1fac05c53918e5a194a9c6c2a506414e2e39a8654a70f008c04753858e6a194294dc40b25354e06175937b0fce02ea9bdc82d05d6212c9bac01305b54286850844ca6db4db416d5373915215029b7cdb101194db641a8884a6d70b1c19f5367892e014405649118eb6216c488536580b6473a9b1c5b7048d498e12c9262a6bb008c0128db106b209fc229810ca6af10ac1265345843e23129a1c1b125d14d06169833c88d319f42c785f109e611a299fc2e501914cf626e86b6a66f10ac341833ca66306ac01f80a6a64f06c48ce531f8bca17b435b53198a4e4e7a98bc1e510a1113e268844ea62b1d943da531182960af2987c995109614dc32851b980a646e297dd1a50a1a4bec0b65301a34a14340b892fb80221fc2852c50d21494bce2fa8464a5e31194977c65d10ef179c43b52ed80920b1404652e981aa05fa973c03901414af6316833ea5731d44279858e902b053440a52b1892a0154270845ca54f0c2c8f6527f857e0cf2937c51311e149a602d80b8828f051c0a78380a4c7178c903c6030ba1474e185909ca37b016c05d519d81aa04228c7c6050545369e17582dc95a71c942008f08941f0bcc8d9491b801202e248cc1690fe1242e179865e92130b8c51742cf8b624cea15ec2bd059e0e02483c0bb11ff002c16d48f78072369a47ac125240d1d760c4875c84271de410948f38082474a478c03f237923be24e84b491d710ec99b48478c92211a474ca0f1411239637292b0900706444014837813220da46fc6e5231d17fe37285fe8bfb1b942fe444b8876112a227c43b089d112621d8448889b10ec22644f78dce13da468c6e723391bde37086f68deb1b8437a46f98dc21be23adc6e30eb51d66371875888d310f42344461887a1182232c43d08c90d5e3098be086870d0c1ab4463887a118a434c1b110d122ee1a6939090ff2b4c431c49d11d5034643180d09053218c414480590c6201242dc8ff10fd048642d81208f8b216c3e2485990b6216241ac85b1069203e42d880e8ff7216c3fd47ef90b61fba425c909109500564848014914322ec45048979176225a460c8e91181087e485821e90f7242c43d48bf921622fa459c8b31235215e4598856914f239448c47bf91ee1efa452c8f711a121d647b88748fe3241c3f847bb920e1eea441c90711bd1a5e47a8696910323cc34b487f91de1a5a43ec8f10d2d1466453851890f7229428c447f910211fa427c87f08fd212e43e847e8ffb220c23f47f190f611fa1b1c84f06c51ef6425836282431ff409040d18fe2034200ac7bd00291f163e280148f7f1efc00a47bb8f76005264bc43b0bb600f464b524d836602b4241817ea36712a48d9524b80961162384c7a90e114926376926e8c4f1bb4313522d8dd648b291ec43f254d48c6376923ca43f1e74931521b813a487a8f8c6e923e147ae37491eaa3fb1ba48fe51f38dd247ca8fac6ed23e9060604e818082fb02740be4183813a060a0c2c09d0309032604d80c88edf1bac3b743c1869a0f023bbc6eb0eed1dc6375877082ff02740bf44c78882131a058c099016102ce04c80b28157026405547078dd21c1a381c6e90e051c06374870088af10fc22b47758dd61dd206fc35101bd0d7e1a5835e8c171bb43054bf78dda2fda307c6ed0c1d181e37686068c131bb4304460d8dda18322e8c4430ba1117621f845c88b710fc22d4459887e1162061c09b018502be04c80ae815b026405644fd8dde13f227dc6ef09f5140e37785028a031bbc2805055887e4152354c6a92601484621f92b8a41f1e7c93446338c66486a8ffc09923fd465e21f9196a37b0644067927f014d46e61c0814f06b2041a850c8670f9d415602b849509be17b422e4ae18a3e2b82434c09b10d1)) (q (ReplayFast.packedGroup 6 0xf2c1e48b1496ff0d341a58b7f16ee0f5458546fb8e861beaac3d587170e2dec1e18b7eab0f561c5be83cb16f1561e1e383d116ed56162b99420a14300f4850957cab07049c0918034ab0306fc2708055021d55fe94c84b2aafb00f403e557b894602eaabcc05b00c2323a9dac34b06a24ed2abbc887096955d695f888caae71f6c44484b4aae3176c226556f825a00d2ab6c27f0d3a0d7aab5c6ed0dd619f205bc05b016d0f8e18d828707c555a625180bc817f019c25480beaacf128c25a5565a53212d2ab1c0430895558625a80432a652cfe30b8b3eaabf01043e0844aaabb1234aadc6ed0dd619d2aacc05b00fd555e02d9524aaab014c08354bf90ce20ea944c32300f62eee96094be96b32eec594816316b1468e8d192888c431884918549780a6042c084834b292d554e5b28bd90c322f82aa8c4a10fe14e6602d93990fb147ee3b291faaa9f0814992554d83a2162a8eed1dd0a81552ea67888910ce4f425a6c5a316995526283849f1095159e03384648ac315842418566a82b0624a0a554783160292aa2c12f024a023aa18c2052862009c06152d1a5a2029aaa1c1b5243555060338462a7ab469c9ea50a5a14a03bc1e58544aa7f1cfc2a253a98a1a4ea2a9ec859116154ee22588ad0a8154e60f780c2aa6f07bc992553580c2118aa99d299089554c62899470aa5f0a2430a82b2aa5b1dd43b783670d361c12a95c6bd0de519a6334829f0c1154a62938180904700d4969829907011076411841c8e371c6c38e84928eb318b422885ee87e30fc43ac5527861e07e484e521785da0b728f9c43f092a124a5efc4990382157a319c633242e116a5edc7b70f6a1b2c8f948f3887623ca5ebc6c10df12d9e3ca84050cd648b2331c6630ee12d8e36b92a096c32f5c5b38b630c262d825ebcbdb0c32185c5eb4bdb97be18545ed5525894612d43f780baaa471c643b9549b83c6144ca4d80b8a8471f743ed920128461132a90c51b0925547e25084b4a90f10f4a43551d8fde46caa8dc7650cf554660309517a5e65456a6388ee81670b8405955138b4212c2a88c72d0ab9543e298864c816306ec058550d8fe2542e4698650906f013c41b550984a60a3c16d4015802a09f2a11c0610f9e21cc03e807f08ca0e4ca115507a4a25212267c0610a0e133a1ffc3ff25d1503ea07817eaa0b14bc225550383f609329f3c68127cd03060da80c0aa0306d4a7fc5210abd53f6246855ea9f701c421354f98b5e4eaaa7bc04d038602caa03c03b280d53d6272933ca9e7149ca78c1b725d153be7848184a9db53a494a94cea9d713cc9d554e98072069405054e7a99a12caa72d3990f9951d641687db1096028c282800528ea060a0b2c82d0fb6212c05280a302ca001416f54e3836207cc97454e18dd218f200ac2510029537e2f592b0a9bb07ec06154db8d62192aa6cc0570bd61172a6bc42b067d534e25194d309651fbe3f78890a9ab1fc444354d3910e46a493454d183aa02e2a67c5a30965521ea4392f2a99b1f5c44854cb8eca163a8e5d1cb08c9532603093e380724f8aa63c8751115531632794c3a5fa23baa60d2a9297f223c25a54bd807252ee47794b9a52a028aa5bc50d10954ef606793bca96b07ec8e954b3a3a60c2c959842505860cdaa58c03f0145472e30a91caa95f46a441c52f782a24bdaa56c2eb2352479c47f91cea95716bc21954a9873a056293dc43b24f5529e8d491d6a94b149c10a54a38ba64be2a50c05b293f369c17587c30fda02daa4ec8670895526e3f78884918f0814463549985920ae4134949781a60e02a4ac475232d524e7848727092551c6442880f106a51c2a48c4a71095523e3eb807ea91b239ca45c209018551c6a38816ca913193c9b9d2a90ff9000ea35800326e5521e43a884ea90b00f422593a100f9133e2858509007a118c03e8117099d4e8626493a0a907265440b44cf889611342318465099e17048e0548188ea4842a3fd31d28fb100c9b4547b84164c72a3cc2f3017951de17582daa8eb0ebc16f5473830650340bf546ba8d6112aa38c00f05b5473e25791cea8df12640dd80aca8db13449e8946b915a4eeaa34c7350b4a151aa33c2fd236551961bd8312a8c721ac43792210fae50b6a1680eca8c3158c2af86d50e361adaa16c00900f91c96067942c88031c94200877087ff0ffc0c153d180864f42a2fc205263951760e88226a863081429380c3213a124c011830728620612a0ac03b00b6501c3e787cd101246a4a0a52b5a56a023aa2dc5eb04fd516626492010895515603588e7057a5152a2bc38128ab05444154a9785822a5aa29c8730fb64ada9b9c50d285a16648d29372a8a3144ca27c4ab0fe150fe035943f288d513606a803504ae0e0410183070191239e06188e723d9512e1ce835ea8930c341878380a88f01ac97654458192510e104944184160e02a1fc0c323da05440a488e78806239aa1ec04900d646daa1dc4c526a54eee2cc93baa8730b948f65437837250d606a8182a867124c0c194318e4e3c2227cc4f9098d50be1328034a85b0764289816ca7c706749f19406a85701c40398380a853015c241852b0a524c7c22e52f3894e4bca57ac20315e9504606a941125d1509e28a8517284b135c440c897110150460c182032821508e1448ceb11c9508625d84f709ae496444d541f95a6) (q (ReplayFast.packedGroup 6 0x4b9a4a4d1e705b92516342936a8427223c25b4029813200a404e8ed10136084c755493d8a1a576c93e80a48e2b1c543ad493983c2419a499c9f5141124b638a85750eb523a636888e892530fe421849218fc21f0c16d441d871a1074157491d873e0d7a474c39f0e0d160625493f084e3065c1d980a707ba025e9b087de805300a404b809b0b02326464e83b3125a24e4133827112511606109802884e324741c9809d04e248fc939929324320ff44b2893d12c225a449289330efe04541f14213812e123c04e83b3127209c491f9273252648641fe8965127a25844b4892512661b8c474877f03c60bf46e58d231ba24e7c6e0407985ca0cf2014c09d19e633bc04d8f51131e025c0158019004200a448e8921125a01e42968581127a23a44b086d70aae25341119029037e09341af929d07360e7c13a8569125225744a88619042616ac84f952a91d324741c7809d078e24e4138929324320ff44b28969124a24cc3bf811505d64a7a2c0c079131e24844968353081623a44a280a50fc21f7c42b88190b020f7a474c6dd020a27522c0c72d0732102c2968921012e247404d809d1ea2123c24384c90d8a15742c9925704820384814822b022a078483394210b5e2524943906d0b020ccc47486d10e0901e64c7892d014a02744c789210132072c10c81cd020a038404b891d19e633bc04d8f51090e0064010826704ea0234494845d1c7a01e482095a920b1263e04e898f032e06bc83249e393c640a40cc90b293c7062c0d29064931f263c4f184e10992065c04e955f2081278e4c786dd012e275404e89e3030e026c12782450aa216c42da82170e0a27a40c8924f20d927a69279010931f061c04b848f090e027400c80290212159436b9255131e278e4f1818b03223f324f1cfbd033a40a24c7c187090e123c2b2855f00520064084809d013609142d885b501f6085c382898f032249c4836498fa4e240424c0c98113f614fc4f1409793d2263c04c809d1da2025c07e8103091e121c1d9819b12723c7c939856493d3025c07e89e9032e24824f4c9e9012e04dc04e809b1ea240a40a68e3d260300e48dac05b27be028a7ced2fd0ca127a64c7809d013227a40c68ed093d3068c4c749bba516207a4c7c09701fa24820b3c09d0132059a0b8c1711ebe07647ce417183c6075485a4167838a08fc4c781cc812f0e7404e8099012e3b441af869b07660f0449c409786a604dca01809d02ce3ef482c803f094606a404b4167832e02941a98137280627a47ff84a30fb246a40b8800f001202e40b391b484ab164c25b417186a604dca0189e90fb23ffc251839d234a332c663809d06be1ae434d86dd07664c041e089bb236a05c412a9426a807027404c809b1e823aac7a889e9807e033c0c8940301d5263e07e848f090e0e741af8b630dba15724c0c9810a7614f44f44981930214e44c75599888256624a6c94f129a00d2b08c1331ff549360f7924d2c1f008c061560d8806023c0489545256a05441498380ac171b3c8f747698ed207f42c655e38a1a0eccaf18917242d58261d38380ac0f07bc98e5605834a0292a8ed51d11dd580e190838d064558060478639011957fe8f7824eabfb06dc90455fba35255da3aec19303aa105409f875c96fb12b45be55f985d61faeaec94af06411d763ae82250fd649a2afbc48b0cf957d610180d528652036030880d11dd57ce3d2824ea67307ec99c52f780924bdaaf8c06725e5086e06780831012214c075816b04360f5a983d3070a8557be2458034abdb535425855eb80c6076c05c54e5a9ca01f29a1c0d5268614a490d93fd09ce0422a59c0c52965117e00b845eabd3129cadb52ef894e4bbcadb55e78b8a181aaf2c4a300b612d4406d4cd00fd11f623e80112bc60ecc40687c305bd578e1d9819b02e1578624c81bb280907b606c81ed02fd577e15c825704f1577606981490219576e0cc816cabb30bac05d55d7858a0cfaaead2972661574e2ca849f096d5746250849f224d573e025845aab9b1cfc96855cb89424f4494c9512ab930a242ffc5c10bfd4bfe18592fea39700f444488871116219c438925123961132ab8c4a1096d55062549540aacb5594ab853f180ce46a443893f1017511fe1d9847f0ffa4afc3e18410ab8f105419255c58a1a063c0b6530183360ecc98055c3834e1664590c507164157060d180a6ab7f12dcaded2fd0c9d56ee01e844aaa9b0104225524b88d6492aaa0c8712352019caa080b909e65532adcd50911bd56de0308464ab6b030c126807100e64b5a9dcc543277222c2ad9c0dd098d47768ee80a4ab63047446855af87161bdaad6c49708ad56ae94a88eea9ff06eca7f55a980b6128c3ec87dd2352494405d80b900fe55f408a83ef050e0e4c91c55a780a21172ad2c05b0946539ea73807c803b00bc00e810cab470abc923d2470df1568625d84d6ab3f3c240c1488d911a12caaced29701411f9602d84a324d21f94abe559b874610c2accc12926a5565e1bb836702b9506e00b941aab2b27441a15593892a1172ac8c053021a563e017827eab1b506c046558b892a012c22e5589895255025bfc4a309652df60f1926896f31afc37b4b77a63e2c3602b845c96132ddc5bc8b0907862c325bccb77078a0f245bc4b7b86962dfcac48b7b079a2c225bbcb0b16ee0f3c5be558996fe) (ReplayFast.packedGroup 6 0x1024b6843e9887601dcb7186111e0e127425a8889111e221c43883e905ca25862f392c1105a265416d96d91096002c4b096df0cbd5b6632782db0642580c00582530566119440f88c32b710fa61f48f072dc6184403b909d03a2127425a88910ff2221c438888f11123c9462f8c6312c21674b6c56ef824a0e02b76c3592aa90fa603596e301923c1c03b83e8add712fc58d43e9893a12d444489950ca21cb40e888910ff2221c438888f0c22317c6318c612db2164c2d3859d1e4e3c8433f87650f5e082c10483e90cf55ba6b358886adcf21c497956e58292034c09a56e39e463c1cb70d6cd11dd5b160ec96c4adb3179c433882d132a10ec327884b0ca25b6417689612392197c00596df8aee118ab6cc70f0bb21774b6c844b0002118c23296dd897e5b6e9a295b8adb31c3c29984bd0f96224c26b819f088d5b5eabf8448a6ff176c9bf800517995b56286819b08fd5b4e28696aaada35904108537fa3c64dfc16d56cf8b3a4b32b66d2fd23c5160e2c18ac6ad97094413f56c7809201ac10496c688130124035840915e95b260178278ad8f10241c056c5831a111a9ecc18f007a04fc06793d8ac1f0814b078184a50b1cdc32849bb83124a124b0c5e725824aa4176864f0ca2197c32e83210646580c4b089bb2a5d5b0e176865e90b30f7c328885911b95b0603d96aaad7f0354027809b0902120c01a94f104ae2bd2b5ec30f04160322b5dc50d299e5ae6aa8888685970aec16556b7a99e4bee97d8886ad6b03640c256b38a421592b58c605244907a609f87250312033c0f456af831a0ecc90b891702dd4efe28993bf0e495ab6ae192db8e7e4b6ab55c18d08fd5aa620a83b30646252441c4ba3882a0ecc5d153bb83424eeab53c0d5036e04229ddc4d127755a960dd96a38a420602b23c5272c8d5186a308492ad430bb432e569f84a209f2b06c06b008a4c74b06936890c3069c2cc95c310c2111aafac5212be950de2909436ad3b068c0d48fca9f67026c035804925a50cee183909d07f20cea401c8031f6606740d5902a9f67200c7d98fbea85f09dca17569b86960d3c140569985860d6413d569780b24fb422f5695839e591c0e5548b80e2522ab49c2052d2303240118184ad1f1bac37781fb0b215a362388942ad1701cc473568983de0602b43c4c109cd4ea618381f90191415e9e8905727515a16250849f230139e6250849d1cf10b4621282d1067d5a0e0a6882aad03127424f8e76acff0104b3ed4b9096959ee250849d214543262ca85a1219159e67e693d1216559de85f81ab1fa559d603580472ce711b4048567183523f32b37c4a72a6959b603091caacd7127cb34c5130fe1599e09f94072ccb0024075566380c24bcab30c50d0a0e4172b2fc06b291905be28981d902dd53fea7f8542acbb0d441a68182acb704ac0929554acb316742d39182acaf030c0ff88e6acab08140614097814e025c1eb5653836a07bcb07921aaca30b24046564f85ca4da2b26c06b26ed4a6694c84b8abeb026c99181b92be9592e41a8890ac9307ec84e564781aa06129e0d2b32781591637781310701538637694e0ac870e644944f9789563e5ab20c149105558fe3a98ad8abbf11b4a1e5343824a05621f1c1b126850e361c683e2a93712b4a4d5397831e4e5a49ec1991279577624e94ceaa271284a894981830e26023b4c5b30ed111f6009847cab8300e4ae05277887649da068c34901a1113e021844ea5270fe494955c9808e5772ad6c0492bbd25861f389608acf12a42b3471587da1c52ad3c6152b912f5e1c58bd6a63307cc98c48e58c2a23925e6cbcd089953de24c94f6a4c70144ad64adf892e569a56ec64724c52ab656e8aad0f122b7ab1ed63d096946c602491b08223044413d563da5321132b1dc345068e0b7ab1cc521036a158ab1bc41b064558d61668094ac6714cc3265631808e05349935267a4ce19d24c7c049131d58be2d8855e8f8b128c21d8349068e016c01e84b50f8a2242b16c497106d58ae0c39366a64706e4991562980c255f2b13c49d2b6d51b60d0946ca623589c04793110121589e037806d234e0af404a5377808e4ddab12c5370fe1588e0a692eca36f01248db562187561c12b0fd4cf252a58128e2c04b08d64712b0ec0471b21586e2fa8ad0aaeb500caba8724ac33221c8d48889105a0bac47f95d8ac2f03cc01a5403893e500ab0ac05b2825584e9f58644abb7141c2a1538f88824e3a9ccc2ad27324792392c1890e4956be02c9484ab5306dc06a9484a9ff11ec25947fb8b4600f4268813f03424aec3eb87fb2859538e0db88c6a91f0184a034e7b8d9e1c022a4c43f09b2152473d544f887a141c25287f09f5701547d5488d8a4e538a2a0c541093e476c44653a7893253fa0bdc17b274d509e9e88144a807167425953f18946533a9efc4ad01714e66a47886ea6d7130427d529f8a0e513a94ec06b254d4a4e11b959a96431654aa888a916414a1e06a817ca4fb19c42495273813a02643f952718ae656c292bc6dd0206512a0b3c0fd02cd25ae247896b046e1632927c6bd0c321bd61ca86f49ba30e5c5bc492d87da24b26e0c1170289327631b91f699331e841d2896c9413155c2df49fb81fa05624fac0fd038927a636095ae931f0b1413e4969880a1dd24b0c77f12bb1c343ad475787fa1d5a4a8c4a32732))))) (q (q (q (ReplayFast.packedGroup 6 0xecc1e6873710160e1c7128c151c8a390c27184db108e2b7435b438789325a940dd81d10ac6164c22341419112219c22685d908961b1c26489950876212c3288505097a1cb43878533028203841598c2f18565092159c499038615920a0c8890876212c433844b132a1944299870f097a11342ec86c70282303c60994248283222421d884b10ce112c4ca86510a661c3c39684bd0a0a11342ec86c70992559444887f9110e21c444792c10106195c20a81192b8e067c17282e7101639d46178c2b0d2e087c41488c5056617f40a083872cca1192405c4990aba164c405822a9c130bb41914dfd81c61eea69ec187286923260db943483d707ac77743a7919224020f5c3a703d63ba4686d51f11122654416888f25822c4617692170ca228d61e3832283d70e9c0f5803d1e4a1284a8f8889111e222c43392c10bce4944add844d0d8e17644b0c8672b7620b44ca843b05da58ec16d82dd2d42212c328960306465424005871107c21b9425e957d043e04f43de41eb874e000c704951f110e21c44478889094207ac6fe43a7874e3b8244bc5d90bba00f421d88ef093a20344448887132a219c42588710ca256ec25e870f2b6e087c46288e4874f0e9c172970111de3c1a1d3c00323da427402c81d10cae111444b83a70cae3c1c01e843b11de127440688431112224418d85a3261e1fe411548978876302c6038dfd093a12d444488870fe22654416887123c6193c328846308ca17742ec870f2db9210e01e88ef101a2224443888b23960a9c433887124a2112c22695b72a6a501c36388df2b42225c46543a788de2a0a001c0031b36000c1d3884308764da4172931d1a7a12746868961040a57846a896ad1a99258668686eb06f20dfc3778cdf04220eccb5589490a0a221c12ac2550b11210eb818d2688131d343d843a798ca000a0f5c99508760bb48f1896080070e9c87183a7288207ac0019369214e519403593b110860564b06946500d64ec4421815923fe026ca2f947b06260a642168409082a24fc07848418a2611fa0f5c00303d642bc85682ed26fd07ae420800326d20b9451a946528fe07acb064a3596224c72420d369291651ec001804500d61114189836905260234b3a8158881310b420a890d1469000eb3c8003081201acb6c814927611026001967926d20b9498e804500d60b349d8812502b20e74b7c95e1081221b418fc31f1ffd10263e18840863f4f448a94003a6d20b94001937f2159000e9b482e52cf24c7458891ff26d20b94b76947f018a4c74022806b01361024b6c96d102560a94b7895c92cb613240c384150006176c22494bf063d000e8b2915f0006417a588d6f303a210ec9bf916528da457c24c95e1280a417c0c38b112a6159e6853843b2cf247fca2f947f018a4c74b638ce91b3a1434b6056f3a6fe4012b3cd6f3263a0824a2f81d126d20b94022806b01360b349d881591ffe41641d5839d0086415c8a984990a3659e42e983b3089a252443256f3a6d20b9422296f32ddb4dfc6d456bf85ca0462aa2c1512dd951061d38f1287d3512406496b128810e9e1d383e89a631434aa843a7874e011403584452e2234c49b49545108651940ac960d80d651fcb7c8313036e0dc4b5f9404a8cb0ddca32554585ca51ec7fe831306e25c24b824d31888a01ac022971126d24c7417281251a620b34aa296d92df20564af0839d2c19551669882cd263a111403580452e2204949b482e5018a5c340ac97092a895c361669369088a01ac0229711013605441ce83ab05ca583424c851b2cf25c262e9864f179a5bd6469800523ce0b6ab3cc27f0066124c33786650c795836b06884185b6001412888411799583641792012cf134c69b482e5088a11b4698960c9643141c5904d31a6fe34c2b6cd31d018a1024b7c440d8a1a4db21d3d7132e060e9c206806b2e2a5b641bb837b024a5c32b6cd6ff2e2a0b349b4884302b247fcb7a8889132a51fc035809b2e125b64189484386d2210ab8ad31d018a51fc0928211081257848768fdd28da43aa206d7032e260e9c21d82cd2e2a4da498e948b28f6517c035809b206e350c878840d23fe5b1cb8490eb2db21434aa888d2ae2b4da406282e5263a0744a3d945f206e350cb688fdd03125c2e06783b3150f2a1c0b55705a6d24c74a45947b008a01ac04d840d2e165b1a206d369291651ec2065545a6d24c74a45947b008a01ac04d96c72e125c1295ac25105b5354e41682da874f111423683a7103a0ae4022806b28fe4c74aa2821108124ad21d3c81d074e522c0ac91ff1aa55c4e022806b088a5c4604793b108d95c3e06c8034ae1b0c4c064570380f65c0c9b4570bae120a6413f570385ca5c0ab84c151008a03f407994050902208ab83c34b2e0b0d3c13f5703896a5c0644792c102315bfe24e849f21bd5bd625894030b4643d26a9c04500d6111404d96f50d421abc35992d31aa635242f7874d0bb61cfc50156fd80865592b7dc49d093e4da48a382e526fd5be6a3f821126391026022806b081206dc96a9208adef17d4b5056f5a8f6522cb7156f388da5832b78c25d04ce00d424080aea37f0d2c1a786a10d6617bc13f41dd808e05240698108824301a48df40cd819a01a409c81dd09ea0482b71c2c905720e02b6fc2e705d21ef2b6cc257009248a413f43e99dde0fa477056d1ad8e) (ReplayFast.packedGroup 6 0x20b44ca965196223c926c5cf070cae00f425a888910ce11342ec95bb0d8e221c438956508760184a9a846518be318c25d8d8aac1b000ca4284b51e0e54c644388712a6a54c4790523391ca48cca13557f80c20ace01e82b300fd550e289884a856754d42329629022e0acaa9ec3b316155216a428e00aa6313cc7a65509a666382a916c799245953ae0f79542a95715b42585485a90a000c9fd806b088a4c3c9d0814d18ca52ac63093f8a957218c576cebd1e423c7c57693d0a90b1114001805d000611149d08c6118ca4c94959c06b261e4acc11c823128c60b8cad65463a4ae0d7c36b8560a74301ac0249710a61f01240a9965095db1654abf4ae3a5fa19524b0c50d08fd08b61fb842e80bb0124035814d2e21000e001805d12c208b487148ab843e104c3de47d7889a480c329479784a24be2116c22d214d15fe20b90b0845b1f5c73e857f22aa08b420a803d0f2e01348a99059034e21bc06a81b7274251aa3cbc1d910c2454a2bfd1ff045b4c3c0ab9155082a52fc01e843b093252143e787cd0fa6219c40c844b099222ac82c852103764e9c2b285930b7a1e5c3d3822d15da15fc2bd87f091570764a75486f8b32570c0d388aa8c03076430087248faf429c73e94630fae538c82c47d782ae4c3ca5f803d082a2b8c264844b10d621bc91087d7288250d40048ff1033e03b2571d4bf1ffe41640cf81bb274e52ac57154eb831a0892a31d46300f6454c21d96d2a8c739f48ff9462a61f454c9878ffea97f04fc7ff5463a8c621bc3eb9485a88244aaa31c07b007a10ec8f2844b089a17742ec912b00c251043e787cd105a21c4a9a84650dce12ecb6083b305be145c90b83472db551060309435a80e3ffa267c43b10e2133c3f85425840a162a9ecc4a70fe14d2e45095b0a61f00f409f93d109a20684a315223a7a2488c9ec52c58f5a10ca721c3fb0ee921661a984150e7e069c42c4d8b905a212cadc8511268934d6a9e83de92c3017478941eb87d20d64141416f80a601fc03e82a5026e56441ac8d8b07d1017600181eb00ba05bc4b084a121e1258602e816f1cb610ec69a89612106390c84090a38b2a40ee25895491111390e25a843b1112221c4ca88672cd256ec81084c91af9258602e816f1a6a013c72d843b096a2224443888b1c86213443392512146258481d92c501aa06dca42806121ba5ab486f52c59fbe4a7c7f0503ba58a34c4ae1903aa58b43d4b349038a14743e4ae190fc9c8701740b78e5b1a6a10ec4448887132a219cadd84c91afa43b4b3490369afb12640dd8521258a159269ace431a6a421c84084b50876222444388671a624f446be4d359cb610ec25a888712c243c48758fdd1a6234d2721d07f1cb612d428d888910ce56ec26489951c86044c7ee4e439116494409f962921b51c4601e956482df01740b787111c8540d644492ae9c8741fc32b8e43280643b2721d6ff007a559472190da9c8b141c4254e43807a2224433844d11164944443887100c256dcb14807f19d72394144814319d534d6a71903692c31fec875471182de017483f86570e2225848758d35299d1c463888961893a436a388d0db0ad2195c21d80611a8a1c4425985930b4e43cc99989610412501c9a58fdc9afb3f14a7190209a6b222c9288d35111215a421d884b0e223f6c86e850d29c640d26bcc8d1113e56e269ac7fb027e58a486e49618f9e1f3442588710a0a53aca9a416f80ba396a0a0c18d076605ba02ec05d12c20502699c4d12165309685f93d11fa5300639f90b292c32584477909a92c3222444792c1105a265403d8961162200f44448867089a17642ee95bb110e21c44ca8d351a66428c40695352b6e194425d88e50e624d124b0c657213600f44448867089a17642ee95bb110e21c44ca843b101a54d4adb86e7097623944628d23043e1944387884a908703541084711807a2224433844d2b76222c928888710e2127440696292a6a56dc09e82b391a2227c4724113a58a0aca02ec14100ba1c440894829854a2032089c1132a3e4abc8ba4113807a2f342ec85dd1112223c44592c10bce494408984a112c1044e444899502261942388c7111051202e2e98bcc8e2301740a0803d1112219c22685d92b761b1c4459251111e179c960852d00f62584421913a80bb0504405805d11de4abc89b405d9016195c44489950ca200f4433844d0bb256ec363843b00f6017442585330e1e12f44218d791afa509202ec889132a194401e8867089a1764add86c71116494441687fb027e501c26688431af20204005805d1afa0aa416d82df2dbe1c4410f480b905210ec444888f1122219c96087f92b76132408c82e5082a2654328872d1016141403d884a901712642b281871015210e24e80611085211e20a8e088dbf0bb4b544387899256420a0c3871836309424e84b5110e21c444792c1111220b44ca8c010dbe10ec423865702820464002800105ce478c32782df08c611943f888df0bba17641da8e35897e4d121c3c3871c99304ea718e34981f12ec440c8812b410e1e1c388472a3e3a3a423c88f258210547048e8e870f0e1c414c07b09690e1e03d8141000a010c444882d132a10ec8f182db05be194442582e5075e14141c3882907661cfc4648e3e9053141471895490a1a38ccb498e24870f22244ca86510e5a0ebc44887f9082a)) (q (ReplayFast.packedGroup 6 0x429c22285bd22b6167c2378ab0827354fc001804101461f84960806b214e50e408c40e3800654fc853955f099223cc2e988eb22ae010405187dd24a2365c6cd809f01c639f4a45912b288201840b740e3800654fc853955f099223cc2e988eb22ae365c6cd80e324ee3ffc42c82cd00d65644ae4815107d1038ea9f8003214e23ac8ab806b0082028c3ee92010fc24b046cb8d9b22a6038c7ff81eb22b650e4b1b40e3a2a6146c85388eb22ae23cc2ec85dd2abe010405187df10321f648d287e12582067426680e322b616a433f93330b5e160c9d540e3899a17642ee8d951b32429cb1b841b05ca0c9484e828703a20814112905902720e4c07183b902d516a68a985691b2a36648ad85a9266622dc0e8820510b6416428b89baaa8701ac8d8553f8006010403d967caa730ecc4a4517d91d659f4250917ca9571284b3e542780d64c3c9fc41eb80a6010422685d3013e4ccc104820b059638ac01281eaa73b06e4463537f836a5a8a9bbc4d10a0e54fa421c0d3108520061fa88ba8bfb21c4adb95350976045c0a287ff1002230c91792590bfa234494f84d6a57306fc2b0524d836a1484b445203835645fe39a92d09bfb37f403e50e9894a59a286cc44304b200d283bc3970df13a2e1a5810c9cf314443f84e41853e18326ebc5210309351644494ab0cb533fe250865c96331284b3f47fd893a508a159c3990701000e3fe82b300063a2c82c8b119cf249323fece8b009e0acc8718b190566000c7458b11262610ec03d87fd0a1a066c67f47fd887645841d982ed242e1f0c8f3882d0ffa234c47085050a26194432f915d0e6e1d446eb916296330acc0018e8b16224c4ca9380c5213a030c172802300e2438c21d807b2daa367c6ce83b305ba20bc9008e41063d2c460018e8b26260acc58c82b300063a2c0fd931308762c44286819b1a892c660b081f9243203140e884451b36365c8a993c120ae066c39f83b31ffe06f40a3835902162c64489885c9d170acc7894d838b62146c9ce4d4599fe43a486c84a708fd33fe03d847e962310ec872915d22c2144c25587fd0f862bb61d99216912f4f44427d20310a919ce33586730c790ace0018aed19fe013c159884f249a4c4c6c19313249a0acc427843b03f65924172903721e243ac86d850d094234c4a48888710e6238425895350cbe164c95c484f809e213c87693131bd243aa427d48b03f64c4c92680c52a4e10ec8758d431a8a40dc86d83810a1a1274427920127a23f740de814704890ace0278897162241dc44b924d00ee10ec159913b1d16547a159d077112e493403b843b11de0acc745c88f110e179c6988e8b20cd41de44b8b11112e4c4c03b91752a3e223c44385e722e23a2e2508445087607ecb24846f05ca2ad432f95510d161d442828dd78b66163244bc43b112e375c6edc49f2145375e06295270cae01dc1598dd72272482c24181bd29ba522cb478d75004646e26ebd313088a13a4222846f1fe613445574897a626493444b849f096a222424f843b2a86419244bce8b0cae4c4c01e8dd71bb62f3444b913e9d17195c9898569056644da722c4c92b752c4624f84b51112223c960843b249a4c4c722882d132a2c44aa190729cf3005ca9c4e41837a46e2159c061007a12744778889110e222c433887124a256ec159844c848b030c0118107073209126a8c359021533fe0018aed19fe354472d804f19fe354421d924d26263a2c73c8e412ba6221c71e8d311d1d39e69268e7922fd3a669a985909d174c4c67f8e891aa34fec0228bc3249a35446c1d0eb21da10ecae98887206e34c48784d51808a49346a893fb1bd245e483384a105da143483b4d51808a49345e18d5108764fecb42917520ca144c176966b10964db4443887311c2002c258865f0ae2118c89b4d5197864fec8b84cff99fe396ca9380c5008a01ac98e81f51aa22f0c6f48d4d1a92469c74c808c9aa34fec2228d511a9e599267fc04f19fe10ec989807b1b06428c7444d83a49a360c745917fac920b9483b850d1c7941de21d884b0fe24db444488d310ca0014258965b0ca1360e9898e8899ff0314a93806b008a2f0c98e81f519fe37a46c18dbf1b7a59d26f4c49f0876428a6c1d36905ca2f0c6c1937f1bc1360e5e1936905ca509c0629527088a599267fd31d03ea01ac02293fb018a549c67f849d1bd2360c6c096749bd34fecb7d4cffaa4e031403593fb008a2f0c9b482e5263a07d48bf81d12c0e10ec6f48dc52cea4b5467f94050a1a061ca384de9aa4e031403593fb008a2f0c9b482e5263a07d48bf81d12c0e11146f4907720ae11b49fd806b018a549c9bb808f19ae469a8bfcddd1bb245fcb3ad1a7152e0232b32d1a727413a666a68d492dc5390672084a11d31390621d8e991c823a44176850d1a624db443288872a1a0014258965b8a72112ab28c6ef0dd6163ab06c73f0ca95216133810aa84f4dfc6f25077a6fe41da6f4d37f1bd145fe9bf917e9b172a5c8d3809495db2bb4777461b8bea186a576caed093a3c1a576c4b51112223c4ca882d25822bb4b2848a391462014a134aed9b165214001960d0ad212d444488672b7613244459251110e10ec7838aed2c52014cb348137264e3b42b06c657290a12d401e888910ce1134add888b24a2221c438957f1e0d362ea42960d1b1612d4444888f2582) (q (ReplayFast.packedGroup 6 0x36a46d588fd1d0a03048b2913122bd23f60208b1910b2417c64b8e3a90d301045e685db163245b218fc2c7017e0c0c22288fd0d0a0c7c58c842510d2368c37686e908de190a6d1c0bf060e0c0c020843b2ca64f046ce91311b4521a61728041268910961b68868863f1a1421582c700821114a6e81fb0b66005cb03824b084a061c18f970691fb02fc172805d0082027c222843b11fa3a1458c91692262594c8b15131a53e06bc9e44e85813650c4b29849a91fb010458c9422818316d406048698dfe11bc47e4425860e0c0c2d99503278211bc1d588fc80bb017405f84452bbe01749a08425017e010493d91d303de5a2482f4425a6820174212916b192e3a12212c05d268202fc0208bcd0bb644c4253842522be0e1cb44900510d2417a9a0c05d017e1114aef80bf00ba4d0458c80411d1e0c2cb2496812cf94e86289819708fd4d06020844500ee4d0423b92e1014629cc19987db154622243c584b8a68301dca994baf872a568a3c7ccff0bce223ca8f44258e6a010421d865125a2234c46b87f1240214d4225405d80ba04ee02093aa80bb1de405f8041088a0b1c02e830b23a64a743409527067a07d4212846f101604ea02ec041179a174c3c780bf088a01749d080bf058e0124b838baf1f6301ac9d494e1234e0c0c9a0823701912ebe05f82c726d201ac9d4804906520c0c13d969b234e1a64a2548a78be223b23c7c445017e1de42e98fb110fe1e3cb3f91588f1f02fc16385d3088a1de47d8846f10fe0104b3f8737070e4b4432888d311b2220c45395db0ea6196c2f886410de24faca96878f079e2ebaaedd15d200621a4b44905c9f630b1ca6e9649002e009422f846f0652584c13f4f4786165924a93955b0cf24f9c35787729b2311bc5394d098d020ce231fc59b096109c66838d09070104ee31f864529c2181438286a1070102fe4758271027602fc02095db1f620e1c7a34c37986e30d41c04271827602fcb2d88eb04e24f0c8b642718e6e0104b5c8041193e014c1388e8d058a3642138c041236a557c09b84c902164c9c1a98270ad73061c96854e580b65392b51c6eb0cf55a4e0e8816aaccb5ae4a8f5459835206bc80c4db98e6e2b5a09dc0412cb6327c05f915b2cb604ec0208c9f1b6b4eac8a9413b858e04ec02480412cb61cdc6da8041193e36e21f0c04107c1508e42c90629b730e1c7ff4db5837e36466c884c9116f112c6dc886c90af4fac13f47c1837e36421c3c73703524b4209dc0bf070e596c9e1813a870f0104b32965b070e04dc8da8e7c870f596cb3280530c2202fc18c8041070e1a046da83dd2d121cdc71d8651264e516446b4387916e0e1a1f0c4a928450e1e16380bf00821f0422683870ba6584a09dc13b22b50f7639b9320827739f498587dd00824944a0487e110ae1f0c3ec955f00b61cdc3088319087658ec6cc8fff035237f409d80e707ba094c1ef83e111ed36e695486509b6b3a1c6da8db922de0bfe17f930aad131cdc0cb92d0acf3265432856658082327cb2dc0bf00823e8c39b92e0ac0f1ba437587b6ab9b4b4c8d340bf817e5734020927b2bb7010464f915685ff12bc02d87d90fba46a492880b901760bfc03e427184e2417aae6c0bf2b5f23ac7cf55918fb62224ab3553fa6be028aa87d5712a1e5542a99c477156951068a984d11ffd4d5e25782fd120d4d1642c90589377128c483c90701451bee3899344862f54cc25a40bfaa7e0c5c4dd842b0d0a4d0417282c70b6a48ac37d93c3008202fc05381a91ffd02fe02480410fc21f643ee87c32352480416d844d04a244ac2e9827f017e512c0e89356937726eca208316aa9b52ac747553f862e26ec342842b008251049a082e52786454c93b955f09923ffc42c963120b1510673e93c38082327e251967c862f4f0c64f8f8f0b6a1a1421586fb058e26ec020944100924d0491582e5062e0d9c201835f0496061c05387e10fba1f0c900844d0ba64ad413f431788561a142da922b2682012437d82c7062e0df41b8836904ae4c441af827f0ba618c43dc872d0fad327e9e185b5058e26ec342842b0082386464f8c9b26823b1c172830510b2469c7a881b5049d48ae0a6922aa93b469c9b75441a95638829e1c0411f364eae0d795cca5671324a4e527580b61f7492887d9235235b46b89133095e02e48de82ff822a0fbc17f88f68ffb01043fe4af7894a508a4ddc685156a01dc45bc44508dd21661d9819712924f223afc29d10451b8e39a875e8bfb1b8c372865a8b5306e4b5944cd85c6031a071c49f2cfd000e07190db01c6438c00183b9808252ea1c3c041089a55342e98386863f029c2e9927481c7000c1dc80e32a7e16a473e930b0fba480418f8fff24a21f64438955f0082111421d912b08de018403e80e5099a455425290e92a6a1fc482c857903de06d457b44cda6161f74900831f1e9a13cc26645a99cfa0864070930b0fba4944aaf88f30bb217743ec88eb008210ec8958b1d00c20aa4153807d00f617f22c1c0232b5d133602080a30fb221c4895807b2a690fa696f91528773000c0208bcd2a7e038c6cb8d9b0006027c22285db22ae01747ff927722a64c9403592b3276107ae15293c281c7000ca9f80e322b2010485380a30fc205be960884682731664aed40e3800654fc4759157088a038c09c816f0cfe11bc55a416fa2aa) (ReplayFast.packedGroup 6 0x4cfc0ed492180be24842d48049008210740d180a70fba4804169844d0ba65c1c3f092a90d0a017c9428dbb287d16a620e89210c2201040d180a70fc21f643ee87c3235221c4900844d089616a47c74aa391be4d2c46548ab83b60ecc28b81d311560f5a3bbc3810eee0cf41fd8678883b1074490c05f00920b4c0208921014623cca5587db0ba62224b8394031376511c0a894bb253a45246c6965e93770104a5d932f2cfd248602f892105a601740248041179a174cb838d27287d248602080a30fb6222402e95671ebd1dde182877691fb0d4474548a7a4f642b2449c04101461f6443891a90fc21f0caaf88f30c2216a62d4912a90ff1bb437486428ffb0d2c1a782788eef0c241c042b380e20fe415945a98952019c2b3958928ce57aca098d788b070afc19c42b3a9c20aca26bc96d0e0a1b3c2b2442580a65c1c0128071275d0f869919437281a16a2159c27f016f0d2c159405f91d602dc02f9156816f017c05b88eb1d1902de02f80b7084a23ac18c8b190082028c3fe87df23b61f6c44480c126a2500c26b914f228e4ccc0d183e12281135e02080a30fb62224a0187d9234a1f843e18319163223ac3fe914703a20bfc1029068884b01040518319163223ac43f40c191d6017485b40b780be01040518319163223ac3fe80c1016e3e221f0c5a30e7e53fa060c04101461f6c44488eb00ba559c7b140b781461f6c44487d92352128c8da9269043a2dfa02fc3e11cfa02dc1f0842500be42741f0842505ca010405187dd24a21f843e186110632030202fc0410146184418c858300be195c8aa84d72255017e02080a30fba451492887e10f861f64aaf88f30bb2177418c963b00be459c26b913280bf21c418c80410876455402f86e52bd235c2060d63b05b60b740058253076201f409e80c08b07010405187d9234a08140e887e10f86068c0ed905889af010457b405f834612ac94f87f11cf2143c10f87cb1042224c26b813f27c6599c040805f06aa0aba212c3e1083b017485343e1858e0f8420e849d1ce5107605b83e111e6174c02080a3083a0c2c21280c900b21a043ec8871088a39cc4538464884b074402080a30fb246943f087c32cfe1274b40820505fe38e220ec0412a990f8605b861106320104a5580a30ffa0f8420e830b0b06109437fc0c900b24f8c7f94425816e23cc2e983190c220104a5580a30ffa1f6c44483e126a20b1c20e830b0d020c0416394e1088a11bc3228d750849160e05b804129560c6430880a30ffa0f84163841d0d020c2c47985d300a65c1ca7083010082028c3ed888928064d443ef91db0fba4804928844508de191421280c9004a160c13f818727d644e49999137169a53b2212c04101461f6c4449403227a44e437f9442883b010405183190c2252ac3fe913a87c3010405183190c2252ac3fe805d21350c0603996b085ff065c0ed41dfa2f2081483541db876602fe16f800f02d502de05b8e7d016e184418c804108763e3c02d91b5261623ccaaf87d90bba46a405f93e3027a504c0ed83e12255076e3ec8871236a0c6432b84af24ea54d43f894210a664c8205fd30b00ba0c640208d1b1a3e426417f83e0816f010464f805d03b602dc18c8041088a384416394ab014638843ed888926a2500c71180bf1c39076e0208c9f016e0174308831900821114a5580a30fb61ff44448f5b1f160b1ca0193511f0e3e3405fc76508de299c5418ab9050e0c0205bc04105ca02fc05b8e17280239c205bc2e50c22017418c8f8f00b64c2c3ec87dd235249448d980b7213235c46b681db03be23dc129892087cb1cdc20c83de817f0b9402080bf05ca017430883190082555ca5580a30fc21f743fe87c324a23d6c6488c8d05b60b74005825300fa04f41d888f68183366447b40bf9376386202ec05d017e030418fc4452bbd017605f80c126d2030416980bf00d64ea494e93fb06060c7caa193b100ba10ac1f2877704724c92204c6990d461bac20443e580921ba43189707234d017618f80c1017e01ac9d8805d05ca010442c83e506a20d347d98d0b091207bc0c243e585a6202c7d8431f817e0c0c06082d300d64ea402e86852a864ec4024930f0c5a052cb838dd50701030618f80bf01824a9c02c91d303ea0c2ca9380c507ca4cdc15282c300824a4493d8c3687cb0c7c05f80c10616592402e8041179a176c8b680e323110c7e05f80c106160c7c1639336863f02fc060868106165924a93805d1e8e19243b9867b0dda4f9c6db80e31bd9030605f80c12c920f9418f8041179a176c20e916a8183010402e831f07ca02fc21282e5063223f48b58daf1b66176c42c87d720c21cfc060916091fb010493d8e9b014621fe3fe914c884b49ec8c5441d81c6461a1f2c31f00ba0c6430883e5058e3a1443f43e58c220c7c02e80bf0632111418182c710fe1a142128041017e0c7c1728303060e23f418c805d10fe10ac10c844508de028c5278aa314ce1f841f2841d0f86368e12982da91fb07bc0fa885904e121fe0208e9d22de028c3fe9150863f23f405f831f2c9221fc05f96491b46010493d843b163245949d0905e91fb02fc18f964910fe0b1c47e8e8588561a1419e48fd817e592402e88fd1b4707bc84e48fd88762c648b493a120c521a60d7819720b50c7e18f80bf05ca010493d805d013e111421d88691632)))) (q (q (ReplayFast.packedGroup 6 0x1ef644487db263515ee2bd809b00d63d1c74d8c630f7a33fc0a890b5087a12849d090288f7b318c74d857b00d64714250881d216a4da41728a7b1fa617d432e88e111c620b443a87bc94f701ac9b482e52caa471401f904514f606a40535045807e2164816481d887a42dc2fa881d1f9a00fcb3880a698c715ec03591c51d36547c44487db132a318c0a880a50c9e278c806c5d32561318ea8f88890fb64adc3aa900c8af70b14024943d0af65c1c7d991bf0c5a256a2bdc43d019a01ac631857b2122595467f93692046453c7e3457b9d361284066806b2a3e22243ed92b70af633fc0b280a5208a061c8a0c0d528e915ee3ed809f0af659540b28fb698c73a6c066908d288e04dc066806b0b3a500c44887f92282318c06481d10346089a8a0d40311121f6c95b8fea9d3744ac74d806b013645047a391512156595467f9369204e453c7e551519d3645048a8809b00d63d1c8b08cff22a9318e1628c62a2c317d403584a722c2400cb2a93691f760b9442c865d000a354c4705161a56e50e453d5151813601ac7a391c522ca595467f936920be40148a7c2e5229b00fc42c4e9ba14e026c03591411e8e4534a1f8e9a82a3511c0a88149013601ac7a3843f0092513274dc5f5094e10f47ff92b70fc21f642f388711d361fc28a6d14100d647148ab51498c2211b28a0c0cd221944c60668d5ea04b06dc9b3481b9036089a7cbc0cd253a446a7a3c43f00964b4a73cc50d08fa5aaa6a2c7db1e8d33fea45965f06ce5152631c303060e3aa262fd0252ba5245e94e83030c1a245a5a7d2b7162f4a54a8f4a7b8fc21f643e188710f79245e568832914f524462bb865a903b12843f087d90fb6179c6a287f08f7b0b6c00592f28eab1284b3e80012a2d15ee7f78eff256e4242287c1290a010ac60668efa845310f49df40cd80d64a7406080cd008e08a41588dcf0a1d0ac663a92d5106d08a6a1e844508da0334a238151029204dc0359623058a50f4023857b23fe4ecc41b82e1030e06dc07e92d5056209ec98e947f11ce102c2e981d104224c142c98d9b094212c44448891132a1fe43268229180115ee0608c6118ca143ea1f80cc863f026c1838822819b511c06693b3063e08c498e40cda53a44c403580cd0a1e4ecca2382310185143e066944702960b14024806b2752030422296730a1e318463296748a1f0b14a23943d00d63fdc18186251f610336066831f87060c7a1dbd655039105ae48b816a87070b4c40e804500d602349d9931d024a4d0c8ca839d05630b8495e827a819b030478980c11d7a03049b480cd008649ec79140cd80860c1c1728049018210ec035807705a6023409b80cd0ad2522cb2a80c302b207441ce8c5f18c63b847838ed103120ac422685d304f6071490c832907662c5a158c0cf03121284436886510d648042f391a52aa24884445865f19fe05ac28b851501d603b425885f9076e1b242d38910819b184402184a108760c647908c5f18c63b8478394031112223c44388911cf2219c42585e7019a558c226850f1f2e197c67f86c70bb23c9c2bd87550bf61f2c10f8685103e1ef4158838326862d3a898c0c11e4942be6238c450701418602487fc973b3b9c2d18f2a973706347734b5f97362d7c30b8b9ca04b4a7c4434fc9811257327d8c06b019208dc19e4f8b885616d41274f5b832e06bc7df4f479112500a754d64128ad3a76acc85889a6734cc7e64e9b8cb615dc9fb4e8b8b465962742c5a522b937b66f6819d03163ee271cc1a52001385e85490ab253e42ba708d16920124eec8b14deda04a06447e44dd58d4648da5f0c4db01ae04225eecbe117ba185c5b24dafa94a060a6d1c36902b50b0e16182b7070128fe5168615147d246e0ea891b2b89363643a882e9af30dec1b481589ae312742594d6d81ba13b268fc823053a0e02072c86701ca112a68dc5a7227926ee1c9805b237a02e414389ba9a1711ec2084c918a3606fcb174c8dab42045c44a4b4d83b23d3a58cc48d0ac92bde2508fae9573174c75447c1808e1f024ddc11507de48e244ac8950289248625694e4914f556c3bb489f8362041a449c1d52b8915b6900888b2acd13d60a6846d0129107694c844c87b71a9c27343b583c2475a0efc731076a0f6a060c1df00ba010406084f5114d030602f80c1253a077c020917c8183077c02080c1083a13d60d180a70fba480422685db22ad10760ef804111d6327c7cf441386b25b2a207c0470122507404a40c18182077e20e805f05a60174020843b11264a740359447026e077cb4e80a70fc21f643ee87df25521f0c9008819089a112c2ee85d922b244acb1d8ab927b24a1425384bd214e3ffc6cc905922b61a14b2a91551cf2087c2b6857909ea103c2b58228881f102c209840f067a1ef41728da28adb129c02080a70fba45143ec88710fc21f0c231800b00120b7c07583cb25a1077e02f806b253a01042b681a3014652ac3ed88891572500c0ef80c28adb017c02e929d2cf601ac020843b113e06a485c80a715721f843ec87db2052179caa888890962595485a856d2c9e197a44fc05d083a3f32449c05d1376227c44990a6913f26ec7c745a98ace56248eb91b3051e237c44f9270883b017c02482d3008210742d481a3014e1f74900844d0ba65c1c49094e1287d2ae602080a70fb246943f087c310b2) (q (ReplayFast.packedGroup 6 0xedc21e80cd0426393c7238c1b27a2572c4328e57253e415ca458e5084270edc26982e1009e0b1c3fe81432c5a10f410988971a2a1cfc74d8651212e234c82b929f291642421f2d2a910a9084e1db803b09a6050c41b84992766072441b84992c5a423c16382e1009e195c066809b179a174c22f80c704fa4364b2a82570c1e42f447690c30aaa1d2c2dd859b172d050e26988370932120cb1682e1076e033410983e5028611c453943e5894e10f471885a309622224443954910e234c47198e251c225954279805908c5050e1db821309a620dc24c84832c5a129c21e951f1112221c445887124a2589cb3785fb09e6050c7f6929f2d763fbc7088fb68287219c0308611087a0c6401e95bb2afa11344068143027a1774157881f104248bc92c88d12a925682109c4d3106e1264241962d076e03341099045094e10f41f28e170b4612c4444888710ce4f446c64e17894e39acb7e8e9287cb385c2d184b11112219c9e883e49c2f39ac749804324f50f96735873f07ca1944102960f11a642741d78d87a3ce361a109c4d3076e20dc24c90452766129c32b8213039136367358d311c6d318e2d385a31d2d084e41b8499090658b4170804f04265954102960f1c22016484e83af09e60b9416e8d8d08c5084e06683e50426010c4054213858e033404d845f018e09f486c91ed04a20b945fb82db11da1f0c745821287cb39acb568e6c876f134c06693b3106e58b42418499076e318c1f2908b1c96220c8564c639fd238b4441900487cb129c1f28e672226443c03085f5204e521c977850d05ca40fc102909c87cb010c1f2927b1d050f96441915f27a2488ca36886520be45944388c631c210ede2698837093258b4170804f076e174c2f48e871c2e422c85493d110da4aa43e1938b07ca42c2743c3b70bd2174c2698837093258b4170804f019a3fa47169001007a113443692a90f864e2c1f290089c2f0edc2f485d309a620dc24c962d05c2013c0668e171cce39fc021844d10da4aa43e1938b07ca3a1a70bc3b70ba6134c170804f058e1ff441b8499090658b49d9843d1c2e356c88790272916415c88b938b11a621c49ec966f0a1a13cc708903ea0af0b1c8985027830e10f4888873f0321385e01d880b076d3846102941f2c1d0f961638685128a0ce44ea82e5256a09e21dbc4d305c2013c163883709324ecc0c3962d087a195c066809b08be031c86c91ed17ee23b41f290091f96400439a8191076e400a1f2c4d3106e0b1c170845f0186074424c962d087a195c1f2908b21524f4482b8865204e081470b43e5819a134cb1682c7009e026c17080c708be436432b91ed17ee23b413e825104f60d4c1f248ed8d0a23b21f2c4d3106e12649d981872c5a10f41f2910f222e1cd40c883b722210f9641b91ed05ca12649d983b7030e0b6c418936123b60f947084d01873a518a269cd0109a63c4a8a7c0c11ccd453610280c88e2711d42eb44d39a02134c67f45d780ae125422c44d389a600e40308d0101461f74928943489a7340485341218bea010c253843d1112223c44388672922179c438844b089a12f432d92f327ee134c2eb87130aee0482898c685128a0ce418184268a23144427b4ff78a4e5092680cd011a7a3fdc6808ebd208b018466b500d9116547a7fbcd011dc13f2624a905500ae564c2e985e51f87193457095109f63193c328870f0d8638be3e588bd0bbd34066808f97019a2d3c7174d019a023e5e01c94aa9d37544c97e93849b9f55c4444888f110e179c43893f709e6129c21e9491253e196c282850d1c0a1d446fb82050b2134f60668e009a0303347264cff819a39f266bd407299a547a631c4f32cdd3166a648ffe94f70814b2346e38a1a063c371491780c2129ca4348e7867a01cc2134883a3ca4edcb3141518a1a42440a8909c8c970e5415743838e7e151a158c5c70c95064694f88a9027105461029022819b4a740c88dcf019a064494e913a819b05440c880cd253a239c6b5838282a3064494e82b12c5a3c94158809b00d63d1c4418191253a0544b2a8cff26d20b9448b8fd5229a40ba48bc49d087a245c44488ee922f1f6c0b292b71f8505461588883093a10f40c8929d2172245c0a884b5111205948354917a2f2500c44487db256e403a441c191253a4562158cf9703230ac46bb82b114f658b4632806b14f64714253843d058a245ca23962327f60ac437586e9253a31642fa88e305ca03247d881ef047208dc34387b30e5a194446988dd10e2220c9ec935f25e64fdc32d80010aee029c66b81911a0131660358a7b238a3724158491785620db41bf944714f658b40ac8c6318b235cc250951f2956222400280070fb620b4425816505be0294282891719cd318e1588a7b2c5a319403582b114f647141b6837f288e05646cd8d272a3e22243ed89950eaa5814327900d1bc9238e253865d11c2238c416887527ae0b6a53dd1310561245e1d78d3c8af7001416d42b1856215ec473d44700d6588c98793a9058a0124a1e929d013610fc8e28fc91fee095caf3956d0c0d15ee15880cd1aba0e0ea23814b00d64c3c47342b1856258b42bd8f0700d60ac48e283830bea01ac48b91ec87070ac4b16806b238a15ec79142b1819a0124162857b14f650fc2bd943d05620e0c2364a7b8ffa0b84627457b8af6426c74d881daa3e) (ReplayFast.packedGroup 6 0x2fdc0aa8b7119b604fca038a1f0f9e05a44254bf786de0d941b8837304e247fc6f3850d17ed2876250805f19ca427450e91ff1af614346034a1d973a03341b2837302aa32fc09f8a29065228723efcd4306de0dcc2b487df0422304c60c91d3183647fc5b881d91a0e017c6724c1b9bce017c6bd4b71973a03341b2837302aa286409f8b70983303346788c191812062c0668c23087a43a43ec80a49833318460bc18b1a8a4b9a609cd75181710f46ed4c07a3a62fdc73c8ce497ef0dc41b7836506e610f402f96ab04e12e760668c3900be308a5b8ccdb00be32fa3efcd430fbe36f4ae98889109a570a5a7c0cd18511f7e066834d06a250dc29085d7030a06ec0e88c611992061c2ce803f01421f7c40c8227027e30a2539c1bb0bad25860e193b4928b149cb07491780d63d1a47bc527030923b62418184909f057408345d78a4259722e5c1d915f50fa6084839d021d0ec609083e9109e0ec478380cd0b96175c47693948baf172c25080cd29da064489b45cb819a23dc25094ed0182440c9ce903d03162dc21d8c84f07d2048478380cd0bae39dca0188890fb6265448b83b11cea06942e59548922f03342eb88f7818239922ebc4a1019a53b401c88f70322175c89f48f7818200e42eb910491db128495885d32b7a12d2455c18f2d6d220e00695509103174c9c8855c909f33fc4278f128707069c1c1484f87d200e44278881007236d2440c3b12a7e2372427c0c12219207623a845687d304841f48f07169e3fca2ebd4b92805172e00380a0827b04f48aa45558b961822206c4eb24790fa6090912a863f458c2cc916885ef17ac2eb413d8b32454a090c0cd087a048402f82f723fe04f47258e4f0e7e1944469929f1a62304c728413d85ee58b417b812100be033418f8471019a47fc2aa804d094e10f432b93b305c2061c0db813d235a2584816431f887a129c090805f05ee47fc026881d05c20b1c3fe93b3030e06dc41b8481063e195c74d83e90ba6193c4698d31204600f45e643e9858e033404d80c708be09f486c91ed04a20b945fb88ed081a40c218fd08f1a5a40ac01e847f179a144c2e9831f21790bde066805f1c9a0fa417b881d80be429a2a3d4c30ca10fa602f8ee085ef00e41f4411b807259f202fc121019a017c08d91ff05ee4094253843d1d125b4c71e44379a62221a17bc11b024247fc02f80cd0a8e0bdc25384cf1cd610dc74942f7894e10f417b480b836e4eca17bc4cf23fe03346188c2d27660b840db8e3f2d56144c748948b20ae318c74b84b105bb4bf4942411b8236017c09080cd0a8e0bdc16e951f11121f6c4ca83b10eaa581474943b1a4524ac216ec0cd1c0e17d41d882dd1c050bde40e80cd094e537c17b454780be33fa16ec5a31b9d046e16e805f0a8e33fa068c11b01a1151e25380cd0a8e37ecb0f8e6a8bf74f344444547894e030406682f7899e380a16ec0cd05ee0b7402f8547094e59fc3aa8e6e8a8f03346fd8e07086f49ec8f180012dce234a17bc12100be0bdc16e43e9894e59f217dd2ab01490bde066881d1bf6302c60382c700a6129c21e83e91bee06341d996ab096a14544448887132a202441688531292193c16f82f705f6174c2ee85d904a24be445543e9894e0334a1b939d075e3814a018889110e265441688710c9e4a1416f85d31c16002c9f088ec85bb017c066914f1bfd04f68fa95e7086e09f202fc13d2c5a0fa409e812123fe017c25382dd2a32133c89043e9827a58b4308813d0242017c16e91ff276606dca8f888710e2589c2fc84a72a3e223c2f385fd1112133c4168995087a410ca488515109d0b7609e812123fe017c253843d221e5b4c9d981b7207d04f609e83e905ba017c09085fb0762547c4448887109a265443896272cc61b942fc8c6f1e562e740d3873f0a8619342a385090a161b1c71745fb85ba17ec405484fac763ec2405c4a7099e3c7a2fdc3e929be04821f4c05f1df604f618c813c87630334a4042dd80be048416e83e91e250b7618c813d019a3be40c8d211256217ac23a413d80c2129c01c95c10fc21f643ee87c310e24944b1d96632b6e01f437285fb027a23dc17d83b105b9017e090884f00be048401e84a7087a4ecc41b82e1030e06dc240880b11061cfcb6987d7032233a4676905f0ba64174163831fa9160c7a405c83709024ecc0db82e123fe00f4253843d1b3e367482d88832d56457c28982c722ba522c405831e80bf048402f884f81c2129c21e884f299e22244ca8867109656ec299865080bf033402f8f12863f014cb4c827d08be031c12b831f2889213e01e84a7087a2f34a8f85dd0bb222244478887132a20b443394910bce21c4328963b2b7617f4b37870f097a2202410cb212189134e2e994948427222444382131115133e2d183b78e7e3e74258421390ce4944267415180c2050e47794cd280d04861db84d3019a20dcb1684990286084c0908fc71c4e220c7e94121887a15540a88e531c8e306460b85db02424f4443688652552543a0a8c43d1042424c2fa966325de21cc48b82e52a920542410c883109e30922aad0bf1c9e220c84742138286134c41b849927660edc10981c9019a389cb168fc7007a20dc24c8fcf196e0b8402782c70ffa1cfc3eb8e9b0ba63f5c22f827b128a0e64b2b421389a60b8402782c70ffa050c41b84992c5a))) (q (ReplayFast.packedGroup 6 0x2d3c6458cad014e318c6558c8f0bea238a053cb4f006e01746458c631956015c21f8ba7195a300c10c8341069e0d2c1a88ca90ef210ac7cb8c0d058a09fc2e9864f11a6235c46e91e710e222949af8c8f0c364bcc0058059000201a416f8035014e0e341e489ac969f2e9c25183512ace2d3c44482fd190605946834ba7974e30a4654c03700ba0d2c1a88c8b195e1cdc65481a9035e31ecac08ca29953194446e935f106a00dc96892e7000a00fc60682df18f60ecc44f8c80974f00dc2158683185232a4640834d06960ecc0cb8bb7174e0f4432892d111a600148f382de995300dc2eb805f194632a465fd5d3193f222448cc99510a9001e002800712320b7a631c057058e09c2614c4a3006e0174ab38889110e1f6c6148165006e175c1a5835119c25604a588cb2985326543ed83511852318c641c7db0946028c0528007030e51d2631c4a319f2028c0528651000e5892614c4a302cb1f6c051800702c905b6404816c913f011c44f4c25809a47fc0de8c189837125c905489f86960d440a6889e98331a8435a834b06a2139c0874c13aa3e2224b3e882d180f00148e44c05808e475202fc527069a0d4402f4bf7869e0d2c029827e97472a3454d83cb15ad2e763f7946696e315dc2bc8a5c8baf06d42eb4a8b819a000a538ca9515160f2c564484f892e08760d99404830b13ac56f405f83e6061201bc05f063208740018037122e3554ad5821d006e017c18c8003122e3ecc2448d1114e20294aa381872cba338201bca7106ca0dcc1a5835116e222243ed80a529624c2c0518187182200dc4274b7191de35d248bc09b122d087664d805f05d608725a7d5250002327a10ec21d00be0c641b8836f06220b8c5364aa78946586425b4a7385da29ca18ed4af063929ce1758cac94e308746304a1f8b46010caa584d108f654ea10ec21d00be0c6450f8a711a2e25446414a7180be0c6410e8a1f008a0dbc1b2842d14e20c641b8836f06220d3464784a305d658645d194cf19ca29cc6bd4a71869e0d2c24e84b51112223c4ca92c10c9e571c2e98a70943f011404c8365069a0d2c03592d3127624dc98e928d143d2a9602280ae951f105449f4a8985d6549210ec05f06320dbc1b2842d043a1abc350834d1512344420a8a8f12de1d3453983b319c12a261b883730132013c54492d300be0c6400180749513017c18c836f06ca10b41a6834b127624dc50fc3c3127d286e09f8a1a943b00ec47bc2ad1019087602f8d2506320dbc1b2842d00a2125c35786a106e60d2c20a821d23f24d9c544896f0e9a156c47b845d154a05542f5826b144229940738c11055a336210ec05f1a4a105418c836f06ca10b435786a1043a1d344b7c34d06962a2454783cb155508763fd806b00be10541b7836506e60d341a58a7311ee08340ac936715122a3c5268a21079608745558557154d2586a57811892a30baca8e48fd87a20f1c5d348f789c225820b0c6b30d420d3c1a582e1009e58b43ef85ef0501017e6a1805f02c234923fdc099087e0144969416182c2326a3efc2e1009e1f7a0b0c7fb11ee062c05288fd094607543ec91a9017201641b7837302c208340248927124a4b4a47ec8f703aa1fec0c58951185123de3fd88f700ce33c42518b4f030e02943ec87db2352222447e80b891ef33c447b87fb169e061c4b787d90fb646a44448c290946016c4a888fda826074447e94cf143925be0c380a491ef1fec47b87d9263523f61a683511bad23de8d484a3069a0d4447e80b92826074447b48fd8ff60164672809d1e8e03046aa47fb98c2050c3fd48f799ca23dc6c0414385c2050a3fdcbf723522e745b884a30ff630b402d8a1f24d11fee5b88c61173a1fec5fb84a30d5e1a841b2837311fa06dc0aa874d12de019c02d8c2292df46a41a683510172504c0e881850a0a149c6198cd50e7e04fc4b787f091fb2dc467847fb969e33e460a936719c21fec47e4bf7973a221c9f88dbc973b31845b88a7319e12dc60ea836f06e60584106834d0766292a5a7c36f06e60d341a8817d294a5972511d4a70fb1287ea0981d1143923f62d1803d190232cc9f895a5009a222409b88671c8a23f250ec34d06a233e447b8dd88ffb128cafd47df858e1ff2138c34f0696516a0a1c2c520c1017e6928d4300be09c40668c29087e026c0a1805525a601646ba8c61093a01541a58351007253b43ef810d021e04dc0c393e48fbf13846de41439aea2d3c03087df028631023efd4c9199109c602f8d431aba030463042138fb640d202fc7df1a8603341a6805f23a607441388a1d042625146e14213842632fc6598a1f1156333a50fc49d1445084e8ff8213143d288eaee818f25f5084e1a08a23076630146728ce119f2127410995dc94470d341708a6e943f30546118c2d087a1274b694a1d84e21f7c50e9367030e33248ff8cf11b7a35d423e850d093a11fa50ec34d128a409466a42719a8658b4066837306ca03840aa82711846308424e954b185a22ae24c883684e304fc2378a2280bf0d3413889451bd6017c6c04271943a0744066836506e60d345ce827100be33944558155143e32fa455c4a123fe22ac6bd427186e20dbc1b2837304e2362424e8bf7173a03341b28373069a055466d8a1f827e0ecc50f4a1d819a0dc41b7836506e60d345ce8a1d04e2362421e849d00c2) (q (ReplayFast.packedGroup 6 0x24cca2c8f2e9317463c23846098dda059c248848f090e184492b839d06960d7423b92730abe15943d3959b0e8e0dd435587770c1111de0a6847692eb262c30c897486af2f641ab8ab2960f2d0430a8b0693b736bc0be499d853626724ecc43f0c2211cc4ec835713b52dae5b58b6f17e9312629f853d13c92cd69808b3181823dfa4cec2a1231505ee1fa839d069631245988f090d4605ec6d89204917714fc29e8aba86073cac060912082f70c0c91f839d07ea3c246ea8b35085a3124598869b06be0a141a586a305861c9c3558ad3117605ecacd8ccf24ae462c15184810aca3a7433c91c113393a7619986850d06579c088499d873a10b424080b306be0d2c161831924ae19e43038e9d02ba01dc8e5920d14161aec8ea82b51339475629f8f1f034642ca74ec42d058618a4207815c86070e741fa8f091baa0a1434d835f06962cd421686a305861aac56988bb18922cc40bd83192b36333c91f9257064e0a7419683030222462c10a843f0bde184474e87ab02ba01dc8ea920d93d6268c50986bf056947564af86bb056a267a8e5c977130626444c686c505693ec658a8de49893472c9504b158e7e2c5259ccb391892069c6344b39835e068c6964b35846e08f4598d1d507ea2cc49749218966312247d84afda3161224974906495f70fd47844af995f22bec598857d16712bee2ba857316692be657d8af90ae22bf28f2c0730185477e0398303019147561ce83f506be472e34d8f08a38b291455f853b1591463e8c79672a383184430351bd957a29a452b8ac315aa04741ca925e965f1cfc0d684d1165d46ae1ce835f02aa1b6c4c74ccf84ae1d3a15ec39d06960e0415e8ccf052a0a448c5c1012c2d172614a85c8a31323bca639588a30f19ac189517d8c92124a8bdd5bd2a3d3ec62418fb092430784490505780ce415c9794e45a356504a451c04127ea504a265c49d007a01846b88e451112221c445886710e24944225953500fe132c08b8393114613da8bcc82d10960bb49ba517180d603140478091174e049cb04516f809611ac2f5845a8967475cac48573096517261488034862b172401a429385260c528b5c4a303aa12d43f791d692731214a7e417182e240a449c8f50a2cf202441681da90ef0bf443b5161887e11ca8aec3b3208d45462728ade97632ec41e18bc897e70ecc8114b6d97b60cf25b5cbf316d6184c5b64bf38c32185c5f94fb1a4323c2406a852b1f61453e01e9398a263104446e5113882222c2874c52729e2232410394929237128c48d93f096e712745b950c9a3ae1fbc6b850c583ee07f4b7150938cf219d414f860aa117219ca8350618002559282ec3f9085d415ea639566a08b1d2c5644dfdab7a55c26f5c0611c892e6608b91c0972b0c3c0644b938b16163c2928dfc96af1b6427786b124192d561498dea87370d2c1cd838096a72d4c5c98b550afa2e625a9cb9516a615c45ab4b958ae615d45ca503586d20dec0ae5031a8261fbca01502b892e5012648c495192137663c18dd886030aec1805027887a43a20f4c03b03d1405610c96ce9fdf168c8644e87887a5242485c4af121533c62d88e868d930e9467843ff81aa0ffa138c05704e10d0e36483429b0707f46c14fd780da5b9268ec01728dd04b6096943a8a9f00dc68e45498a9e15227d8c09d2865086e0cf821a9f3b00eca164f478e42124a760c83906413a5e02585eb059a116c13d925725c908e6290805509c24c8c9098239264d3a1e28d8bde8b5346a443885a89c1702547058267020d3a0e0629527278139e621e93d89cef1f6c9a44e75800a51da733c46b2651246e444891b110d399625a94cd2811395e0de93b28b074a9c038830b0d020cec2c14e53a54e0314a7d4e45893a539a717c6b10d3a13aa716c4af28f1389e123824b0746056a70bc4a32aca384600095249c17006c9c34dff8356477c99847e98fd2562243bd5f110ee17d4253865c9bfb19ac202877097ff006c0118090955b2ab490a8dfd0f062ffa6fec77b17a12ffe3c48bfe9bd7100cb224dd98ef61e045e44dd7a2ee447426890109b9f434487584d11fb90c76175831d2bb119be29081b90abd1556337829f0aa9370e0ce9243256d36f62e98ade9b6b06b49bb4da3807637f26c6c30b266d19de33e86770eca1a3a6bdc2eb120d246e40491a9123535d69608322992313846484d4582ae2862692c2050b19345e2d99314925f24bc3f84d158132498c601d27918053446b0287e125524e12683c06b0191173614d85cd0c151f0627087c099ff011c988814d2c460b149ae4cf18f5218ac38143898486566c21983f706710d0e1c480e70685052627480d52a8a02741ed8cf1122601246d88cff020605241c096e304ae09fc01a86d9271d33fe27480d512264ff427384c32b3d0f6e34c83da99e31ad435084e6968f2d1c5a18781166d33962cd8cd4824f049409380c299b333648bb859522b533662cb859b22a533568bd91550b4245c2667c37b1b4532be17295249953354c3f34c2980c212748e584b48ec7146c3b14c03887e1254a904ba7a3da100c0614b4f969e59dc7734b4f969e3cac0ce9014969f06840d28ec0935b06f4a0248d783320282262c4c5025a037a059c04f0165229602d93de8c371b3c3824411901e20d4208438d806e35621a0d5152c4d029e01b805d174e) (ReplayFast.packedGroup 6 0x122438e8ae10e8e17444ce84268d9349540148097073a25d43d3918b2526566c244959907f616442de440f813a026453340978052006418c9257012e0ccc1968335081e1b24a05842b27d61dda364c335065a0ccc18c91b708be1b243bbca5f14da29fc3258a748ee328b451c8a311486192e143864b072a1afc923475982423922207c0970db60d742074643a50e08dcb458276881f0cd4199839d08be46dc0ad432b890a2c62181c3cd14dd09ce2be95b0812f025c368801906ba0cac3219195276609cc1218a6884e7025c34c86d106ba0d2c1ce864306560064565841f058609cc5ff815a84e70d2c92b817b0032025c34c86d70da21b6c1ae832b0c862b2c11b841f016e0b0c2159195276648f434d813702fa29e48db877104e60c9c1818b47081e1dda181c75901822b02139c25727660ce41398035060625fc62489e08ee31dc418289da94f305ec04b869906ba1b5c368919524ae00641958643159608dc0be841f016e10ac34e813700de0a7453c89db16292b2e8ca93b314d32d3c51b440fa03e2cbc8c2432b803205ec1ce8643232a34049d9824302aa03341628bff04ee486c5824097873a103c1af842b27d6190c0bd92a1046e4a1c9d9841f01e6040400c80970e9629a4193832b159602dc6f28d0518e606647d84acb84ae0a7413e90d915fd29a6207842b0e960e741af93eb0c8605ec9508237250e090c0a6841f0032495c09b89db162a1bb405b899d1596122c33c49dba7660d2c3758b410586477c19c8275247a29a41818ed70336276a58ac6430cf62b2e9d9834b15822b2c16180b70672477c13a923d14d12b2e6f88de51bde3a6c6d54a6981822cd47374097873a103c1af842b27d6190c0bd92a1046e4a1c9d9814d0032102c1a992111d1a2b04060803914d2457404b4ac196b23b5a207c39d081e0572321c2c70c8a190c13a8b0a908b2b2c560857d14a9103e1ce835f108a05eca1b92a10032495c9d9840f160b2b4451b440f873a2c14162840f0c862c2e55b8338960b1c1464c87ab0ac1103e162887f069609d4207864508421c12568cad117363b5a568c197034640b2534d047032e3c02422c84502f64a84acd839d06be4ecc4c08a3693b72c8c596853916491886310902d033642fa422c39d108a0b140ae48458032211443f8dc8931703340ae4845873a0d2c210835f081e502a3bbd15d16151d66823819b224118860d3818d20e117169d985c48033184447480188b8b1fccb4589da856f2d0c59f8b0484ef0fe44c54019a4ae2b4400c86db254209dc3108b5d0eb21ddc2e29293073a0d7c0bd8a6906660adc1a58b61168221123acc56124ca1aac28f87590abd2116943874b108a45dc836819b1629211639b88450c2e2e825b0c61106fa0dd49128db108e9171636d839d06be184437685c5083e053405b9161005226722e2c5c52b360dd43054b5d8032099436d8ad1056e0e7474e80190db64a8413b925715a21e942b0879d0856108431093b3073a0d7c0798a69056e05ec0ae80cd010a276c91287f3041a02dc5adc6ef2ca22c9e57c8dc48c432b441998777056e188430880190b8a29e41ce86db06be03cc0148affa85e10fc2f74a798542182a4c7caff0c2e2c9a310cb5d0c2e2e2a13bc0190db60e741af827714d22b4492b8621131e25d60428974931f1eb4121959b06ea4a4c3089231131e4d4c35885bf242217ba4c7c3fb0f5a184453c85ef0c22171c4c74a7988ae4844241926c8d0f131c39586b68c431eb4121959b07f60dd41ce861102ba46dc236839d0db60d7c079843f285e1a1c31084910cf900665688019066629e25a0c6eb07f602da589c39d06be1a641a59293046e109c12b91aa95a329a415b8339003209d45664a698eee0adc1968ab714d2185c5684ab787ee1bb414f80b68eef1ddc53f498b93b608324c0c3f9083e4a1c3f94975848605723bbc01904ea0ccc5fa4473847a03f40aa42b784de0cd4566801982f60e741a585d300320cd419782b708e6090c20f8237047a10ac8cd839b1baa59443b986990eee184c5f28b5b17f215d46e247778e8e262a239c019058a502a00cc5d30c22495c1ce834b003211cc4c0843f00ae2c3424289750dda173413e833302b226743bb860c92eb11cc92b85d313022b7c02b9593156e2dac1998974956f03f40e7497588e6495c2e9898115be015cac9817b161a120c063818312e9263e19683fb0842263a4c0d14913012ace07e9194947f163c0608b53034642424c7c67d0d0d25d63f98a3e88e700642e9817b083e08dc11e84730902120c0c0898f12ea2602533ca6715663acc0cd8ebe9567064c92e4a6783523d6a4c7c39d04c209cc1998b6b0dda02dc150899d126600d24bac5d3083e184423b814d08e911de1ce834b06be056c34c91a704ae263a239c41f0ba6495c1ce8b0d08ee0ccc239897493172b6c58983cd1539260655b861914cd11ce3088101029a09f412b80b70dda11cc5b0497586be1a6405b8257131e056a499c35f0d3e037a23bc5d316d6107c37680b7053e0ce413982a104ae554c92b8b0d0c220e7423b898b06be1a743034609835e06a47f64167835a3b0c74d8eba8033174c3089257073a008400c802b0132121c247816712ea09f458683270666554c5b586ed0c120d7c92a869b0aca49cc121841f0856260405b898b0ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9844bf84fdaaa619143104477857a52a2211c00b26d9103e2ce8aa6857b061c13b83f904ba2d0400c817b24ae0e7421182bd06be4954680869f0c12103c0be81812a52006c24180ad09fa0a7479481a92025103e0c38d01081e025c533804f015a02ac2408261213a00d402c84768c13061c45d91c488ef109c23b86090c96190c467464b8326416a321c427032641bc83a859b154d18267df900120263d0c28984a3270111de7ef81932071107e0d6819b1f750e260d48f42864f3f7c0d48ef0857b05ec00c8b4104ee0fe421182bd27d6061c9439257083e25ac2c79599084e0e2419384770a7a1c6c3a4453d830e2a7c8e2816320c911de29e83cd153a1e1c8bb4389952a163429287490711109e241858c883f1d2c0448a9507130f34564432794a2296452e853b0f0245da14ec845053a29742b88a52857b061c92b933b0ac21b5c8ff928705c61d1c52486ad14ee13f414e82a39e42065c833429d8ae615d45624277873a006421680b70d320d7c0a6817b046e08f4943824316822d6c34c835f19ea59440cb819b053a0a8c13b8d4d1862329c1d981e329410a8e37791ff05c62d4a14ecc6d23fe377212ecb41003205ec92b839d07ee2adc116842d016e090c11b823d0dde1a64b28835f250e0c44189825d164e09de1c48c1b0006359c0cd8ce284bb158449c87a50ce9059e1fc821082230fdc14e80b6812f0e7407989328113336466a401985461bc404480f3020209dc088809700320c6492b839d0052059c132827504de097401a8975010a0574902841f0ee200a40798101065a0a7415e8b4116b509764bb8983084e1afc55b8baf051226220b3c02905461bc4044810104ee059c088809700320c640bd9257073a0d2c193847704ba18241fb87708c13178c05b953d19e90976163808b04ba45848c54477810a117c0ae841f08ed0c9e01486f101e6040418c839d065e0c9c19982610c12109c01a808502ba190c20f80b68c87267431e8474884f25e44bb864b13050a8e044835d0202025c1ce834b0c861ba447486310c761c14314842b084e057412b85e3010a0c9c151464384ee04445214609a9c2372223bc2c71b920b0a044c39d02b6059c1ce835f0d3e037c36d86d10d32025c13b92550222006418c9257069601dc0458089010a056420f8477234e098414291cb08e700a401a427782ce08f407e81c9115607120b3c09702f6059c13b808b27664a8407e86db05c220dc58980c711d909de0b393b3073a11ca0b3c17b073a059c07980fd250e08dc4c5827682cf0e740b381588a5703345988eb082cf0e741af86db0da21a6c34f8699022205ec92b834b0486107c11b823d08564dfc161952903021dcc36484fd28520ccc57c8b4723063ccc80e92772251044600c817b073a0d2c0c38167022214ac304864306be2c4c3bb8b4f0d321b6c20f82c30d91190e295818702f603cc9439437030608dc24186428c13061c9d9452b830e4ecc29542bd873a02dc15e875f067114ae00c811115a2090c181814d08ea025a181c1871a02299a088c167030e025c0bd82c7022218b4342929327661b242958777256218240c3816702224ecc0bd82c7012e18b434292930d9214ac3bb92b124ae566c1fd83030ac21b5c3a386ad0a3e163427e8a3f16a63b540c68ee486070444342818702ce4ecc0bd82c7012e18b494986c90b262694181934c8eef0e74680824302b11b26063817c8a570e740bd81110d0a4a4c29580970c5a0b1c0b387f314ce107c08080b70bc7095c13e452b830e1a641af93b3250e0e2636481af032e33f2088c2c7030e025c0bd839d02221b6c132863106be17ac1c483790d461bac29585e30e9a1ebc949959b250e4ecc364805d035e359a364c37d06f231a40cd90ae8bc70e74163811104ca1b6c1af83890a561a8c0798029030e025c92b85610e8e10ac2e28777285d171624084890abd14ae1bc8029030e025c92b839d048625d4acd93b323161e9c59c8481091215921c4c39d058e044436d835f0bc609940b38029030e495c1a5852b15c20ce41fb80b7053a462c240938f0abe15943a083888a570e7416381110db60d7c2f580f302ce061c04b817b073a0d2c19c83f7016e18242e2411182ce0e741a594e10a5618f4368811127d6095c213452b9616059e0c380970a56090c13a93b302ce34049588609829a11ba0b3c27502f6006404b8327066614ac20f82370856059c197802914ce05349f586090d92066c63489811e551b261ce8ed70d9242ba4c0c0b70d9318f44ce843f08dd18260d7852b02f60c9c199841f046e10ac0b38a67029a04dc0cb8cfd1c7e02dc01c91df236a3d4a0b3c18724ae4dfc0c092872a52120c2468723276619e413a8b0d0c12059c0d68f2d1e5258fc79741679d7e059c762460981821822295c18702f60e7429584830d92060c07981588d93061c36493b30fe51b2629584810052061c04b839d0d923404130897fa3161dde042815c8d93025c1ce87768a57061c92b852b0d924ecc3f98565091214ac0148187012e495c1ce85610eef25d40ac871d84c2462a364c18724ae5acc321c39d02b2061c0bd839d069603cc90489811672190c05b452b830e05ec36b925501e61b24a1b81830a561d32364c18727660984364827524aa1b5c199832f0052006492b834b15a21fcca70855f1272) (ReplayFast.packedGroup 6 0x36121c4c2a5237d06160668388810f2f0c02280990d661a8435a8c8f1956328c24e81850bde30946458c7b09de176c26889e717aa4b4c04391be830b323c21e8bc31946306c42781851902174c286948887d72a2c48b8d58830b1a8435a818487132a2c48b8d38868b013cb83432b8946586425a43279a7652f460e43039842313c6ac94bd1aa90aee33f86810d5e1a843a3836506de10bc6a182bb1ba5017e21e865111a6513c3f88d4f0a1a017c66e42bb882e25ba15cca8b122e313a151c3ef022a212214ec05b21410a561fb832d08690a460e88d06850b0fec3b94265900609947698ebf03123b8a13bc6a709d5056e024815a84db120c1fc83fb0b21099613292451d6909960d0818f1d65098602280aa84bb1eb4347423787f20fdc6834101858a04020bec90111f6230492c85df0d2a13520bdc4a31cc9058e24895ee82b70ae42f141018092117c04840f386fa5a2a042ce391f9500b62688fbc803300641ce808506ea10b41218237047a058c0bd802d0572056a016d2570ac20a4414a80e1020203cc0be825d0c1211cc2409209005a3c7c0cb8afc84bb00a42e49599130625cc4c88987130a1d2429c811d2b0905f615d88e882f702140b1829705220a541ce801906ea10b411e8237048610bc0bd925724aa1e643d087a504de0ae415d826d01e605f401485c906562764130417d86ea10b411b823d250e090c0be81e5887e5a320b1c39d003202140bd925704ba058c92a810101e60dd42168237047a4a1c12b842f0f4a1e843cc824312b605f415081e526b20534943850f0546306c2378bdd237907962b4850f053905f64a68035013225ac4b286c9124a15d443c416384ba0e7400c808506ea10bc0bd81630f5205f41e68a9a82fb0e7400c808506ea058c21787a915ad058e0bd826502c62a7c0bd8a9d04ba05ec531839d003202141ba842d048605ec54a817b00320e740428375085e10b410c82370a7e292c3bc8277120622e42d58575073a00640428375085e05ec550879d1535058e12e83cd073a00640428375085a090c564839d003202141ba842d046e296c12e8265068a0fac0b18a6b02f600641ce808506ea10b411b823d0486495c2b0817d250e14f20bec17b00320e740428375085a08dc11e824324ae158429d8327043210bc142835f0d721b6c0be830326ce416c8218003209e25447a9417d8a761de40be81810036008c24180c3015a2b3c56d8619249e1b84379839511f221240f283891d590c9e81c928702fa0604193801b090602b2132d257157e09740bd925704c911de2ba83f312b909961e68a9284bb0e7400c808506ea10b411e925714720e7400c808506ea10b411e824308ee192c132842f046e05ec12e879d14811bce3798645a13e16aa12eca3b14861cb43a4825c88ef192c1328019010a05ec23b426192f6260c4c98987131a1afc1304477873a0dd42168237085e08f41219257148a1e6451d84770c89192e1ce8019010a0dd4217842d047a1ea452042658c2223a4132839d003202141ba842d047a1c12132c611073a00640428375085e10b411e837d02f6495c36d826506be053447480290ee21e743d2864b054211d438e47718c2223a459482b722c226723afc75f160e2cf23afc75f1602184c581475f8c2e186459d447794721afc521425d88ee09745194645946611dc521825d84c2291a042c08504ba0064171432b8ad2143c57c42618f020caa12ec25d04c202143228a2e8e931afc3628b488c8b08f44fa408595660214322824323fe3402322c08523fe52a213bc39516f10216042874b0f4a09745b18a40810b09745a08019010a10cc11e9257147210cc11e8243148a4fac51d853922ee1e1c3be8b4a810b0974130834b04ee0de496b80fd0c8a1d2404b9209090203f40428a368e930e741a5827706f24b5c0ae471d931e2caa382ca3d148618645164645873a0d2c13b837925ae0562042c04f01320214322803481fb03f40e4426184ee0fe40bd839d04c2120c382818084c30e741308705847a27ea310c5210ab913f612192c488ef28ec5158575148d0cae37982bd938e1c52130c17b04ee0fe40be801b04ba0064056890884bb09dc1fc817b073a061c15e824304ba4a1c0ac425da4ae00645a0825d057a090c21987ad0f4e0cac1308187009e02aa130d25700322d0412e82bd048610cc3d687a7065609dc23b839d04ea495c0bd80191682097415e824308661eb43d3832b01321eac13b837904c2099c27e89750c96056223bc18709325014acb432b830e1fcc1958704857b061c13b83f904ba2d0400c817b24ae0af42198477250e18843f9856112721e94382c67905c61c743a487051d92068c81047499db2068c817471d831a065c76d8ee90e0b0bb45ba46c9890e123c2af4687a02a42ca322c261015518860c3862102f609dc1fc8477057a0de45a086450d0e04040554687830e495c2b08099250e0984325808524122ac4213850f053a4b34486464b86ba03cc080834b23164364244848b2b321a1a322c18724ae18842b0809902f609dc1fc8477250e040415e80190c8a120424b8643000601d438e80aa8c8b061c90446438c86423c0c690428c4311dc8ff818700320af421987a50f4205ec13b83f908ee4a1c3104643834e066c8114621830e0e7404c8101241202ac240827504ce)) (q (ReplayFast.packedGroup 6 0x1bc0368d8a8583023c04882c1234d13562158d1689230b741938d5c887315442734389894e22121a8c4af11090c0e163827a85bb365c16e83031a850b760b08d42814f0b746a180cd02c20d440538c6086a30c9c6a18d5900ba316a193cd43064e08ee6cb80cd014e08ea193cd43064e318c6e343278c22001c13842dd806e365a138c475156908eeb168c60828708ec061405f8b6207ec99d400780be09c40a18007019a1f7c631850f05ba0c9c02e8c5485bb017c00387df18c609c40a1850f058e1a14066834b094e0c9c02e8c5b181200f45e685d304f631dc194964918d60b7431f43278a723562003c3510712001c0a1805f064e0ccc35480cd04e20b8426a8439092217d41a6834b17822eb41e18bb889ab0dc41b7836506e61352248c49118a90d460a1805f064e0334138835105c214f2193c05f02860334138832706a2058429ec5390182302464b8c708a73313c7cb8c2086a3017c0a180cd06a23562287c3b10a9d0c9e02f814323f20334138837106de0d941b98389064e135661b8f9718e10c9e0a1838900be47e4066827109aa30241938c5489ab001c354805f028603341388439235a12467cb8c228873017c0a180cd08e90e266d48d6f00be050c0668c2704e20c9eb318873132a48a419341438286365a1a8cc27192e36a20a1c05f02c2017c0a1838904e200dc1a8805d181230ec1f7c05b05fa54921c4c27100be0c9c2e9917a864f015c19383312d35050e138805f02860fbc1c4440d8a6239e21f7c0a71876318c638887718a90e260a1805f1aba0c0e181803686a3029c627430380ba31820a1c14300bd061601c8185014509c60038dcc832b0bcc25787ea830b236c58e405f9b2e017c1528007006e1a243178639059a06140ca8389000632f46128302832b09c40ca835107134ca402b82e32d350d4669c8d6b19161284179834580b61faa138cc39183a303417994ad1d81065601e957904e10616003805f0d1218bc31c82cd032a0dc4152836f06e60614027969b06260d1403a80031a7235ac1768a82868b02641a8894304d109c603f95e524a2403465641858606061402183b9295636220cac0e100be001c344862f0c721a8435a82f7081906166048c550076203202fc0071a8606146cb868900be06541388003122e35aa138ccad094612d4b0c8cac832b0d1413883ef23520e24021819517990fbe443951e8713322c5078d54868b000c48b8d5c832b174c024970680bf001c6cb81851a86017c1a28c39181a52b446987d9032a52c46044195832a193a1a2c345195a016c5399524868b3e5ca8f8889110e26548d4864f26ca174c1a28c3a8577170414ec8c5117e177a02fc0071b2e1a240c2800304e235ac02f83450ba653146aa405f8006308401d80b52956017a0c2cd97000e00dc34482bb0bae06140df81c119b632cc6208b170d21061601b80071a861a2415d834b06a20e24ac091ff000e1a2401b831106960d44aaa8bf700a604dc2e9810f09920614604955f184106161f78185053a313a1f7d55f1f2e35aa1c4ccdb07121944327872d0ba62dec1a282e2871300dc2eb8cb311a623748d4935f0d2231045e18c1126ca364c63d42bb85763322188c34b06a2301215dc03705760e246f392df18e90aee01b83110712319c15d818705f6174c5fb4389837a0aea188c85511a64b7c15d8037037a06c46228d31087609c462742bb84e2014c60c41958ba60d120c2c27100bf30ec0018c4e800f017c0b0800680bf017c00382bb06e20d9416b81851b5200dc35786a1069a013c8df8dad26ce37843a681b30e7e4d3c681418586ca0dc402f82bb05ae001c0c28c27006e1abc350834d009e46fc6d69367185a1d340d9873f269e30520c2c00700be0aec0c2868f06ca0dc416b834d06960ab45308a6307860f2c53287a514d5061635786a1069a307469f8037192e34e49b38b69036635243a68cdd010f1cfc9a7405f810e001c0c281950622017c0a18c868623021c00381431a7d017e25480371786050c6a4873f00bd06560a18d3a810f001c15d8087008a026403d819505d602d418c837106de0c441c489350fd6016496941958ff601645448d96810f001c15d808703290ae64b3878312bd06561f58c94810f011404c80371786021c98e936900d6245c5458b1103a20b949698d5519c230946b18439093a32f4286819528e1001e15c8c9b000e3184175838d1ade4f143f387db105a15ec051438d85d6128c7088d7a800f0ae4003838d1a7e321c6258c1d07bb128c08d438d800e0ae4341838d18ee316c61d84a305ba12d21c6c0a71b6e0f7461340078572001c63082b9014e365a003cd3f190e312c01b84a31a7623bca5d8889110e00fc41691a91972475c44f800719b90c9e02b970685730ae40c282b9071a0fbc1938c4a87df00dca5a91d303de0fbc62a8c6b08e631121f7c3ef184630cc60a8473887a5ba447743ef807252f46c0849f2cf90e3615c8c2718b634fc01c868325c21cdc6db42b986320aec00183ef00d6245c15c83eb071a54dc99293fb23da33840e88d6905ca127c9378165197a20ec9c6968287df026c35986a107de11cc2e985ef087e015c96980590922316ca628c548923124461194c5184d124615693e888e70d941b8831905ae000cb83805706050fbe61a8c711b524c2c3ed888911de) (q (ReplayFast.packedGroup 6 0x122421f8033003e248c4b889d901ce18ac19886130aae156c4cf86eb0e3205f44fc89f5000e4e3c932881f05020b1c42b417d85e2272c491897113b2039c31583310c26155c4cf87190ab6184429683910f1a279435f926513c205f437c46138c2200cc00f897d1326154c309898f04fe187c4c6828912be1e244f586bf082e2eba309c97d0c22110c3178627131a184c45f88fb0c621e245eb89b48c27184c3c489eb1406170435f85de8c27280450986c313b50cc631580e713b2110c21f83310bde1b4c309863193660f445094613887e0bc419884430bde1b4c4ee43318c56039c4ec89711246272c1788033003e09fc14087930c621e342219249087e155c4f089f713e60cc430989f08f2718ac019801f050209fc07389d912e2248c1788489087e1e4c2ab855b13f227d4198885793362f7c1714793803e18ac019827f01ce0a044e582f10c6325f4198868e8c5727644fd80e78066007c073863110ae110c21f86cd0c5617ba318c9d912e2248c17886310aae1e4c4f3463181ce272c1788443087e00cc00f93eb0c6209fa073d3eb193a2764152896d1362039a318c6cd0c6217ba4d8c3d1136127ee4b8892305e2257c3c4896305e2155c36b923b133d27d63c68a0a93e3105c86b499f933e27fc3c189f8933f1e343c28a1492db25b44cf49e794221e144fb49e193e21e3450049df887e18d423649dd93b21e244b149db8b82177a4ecc9cb127d18ee31d827e92e30bc439b874b12c5039e221843f01ce1b342f7862b1419039e21f8033003e00c49f589b504fe0ea430d89eb13b225c408680e693b347c431b8a0c81cf039c7f549cd8daa13b24e5c9cb12b5207e019801f0da6207a4e5c9cb08660ccc49849cb92620ccc4e3874b003e36b417149c785e21cdc4b149c58c2e25524d1c43f003e009c4d0d6732d19050e0138142933b0ecc81f498985120ad2318c98912fa18c44ee49898c5a18ac4c449939326284c3c689fc88731b5421c496d875225b24cdc417083241ea4c9c7890f1627e248ec6eb09171c649c74295891624741d082950cf926464b1895f0f1224fa4c7c98f1345185e30b892a931b2634503498f93361e244d0498d940a1e244e54989938a277c3c489e092fb2834505878913990bc6178913c8e9312a442442f18e923c9c21f911d05e2068c5b9915a92f713ec4a548cda7b646ba30bc61712bd207e36b827e8e93120441b88cd12f642c440f90f287ab1224018897d07aa1d244e948cd919a43cc2408836919b25ec21f83191312233484b498b8dda0de41be86eb25c5262618c897b103d2336001832b1ebd207e2198a8e85e325ec85d42a7854e0aa401e856d0896113403384a311de1f141a09525110e222c37288e505e246a443892512afe233498b926885470a8c40f82ae92ff18b44a1497b890210fc00f897f1b5a482c4bd497f92fe3c9a4c3c2a5026e02324c2c4d12ac1260e21f846f128525fe8ad913d077225fa4c0c943087e11b238ec19300861c724bdc4e912f525fe21f911c92f7375c4a34977813614948be4975808e06dc055413da02a04f24b9c88723520bf4ab4496f83e654a24b5ca0f0fdf1fbca8f4965853e48c433a45ab8f4216aa4aed44122190c56221831492671db433c4929895a141c9c04195832a0bcc00091e8924b391495b428d851a0a2c3df485b8f3e1d2a1b0c4a725e109262e0824910b60d8446f47938e321b2c3c98746923b0e8419a928e845b1e941cc832d045924561958f6292073d7c19590a691db0d9c1b4836506da0dac9ea48e3813a01b4b8748db8a4e3492467c3a307ee100c1c081290b212306235860a91770fe41fb909c91731afc37c43bf8ab621720bbc177077d227e0238e0a865f0e84197842e913308f49c1480587420cbc21647ff873210b237bd57301491a4e1cb8781022e37043ff8805245e241427b86930ded198e7a38662910b50ac064486b873210ba432c62d08d90a7e33a829f0cf115663f087d90f864dd43f844e38b9a182c221803489b7136c271855890930bac6bd800500020b6c8d095d8908b2f9c5f487891789200e8f58e7b2b251ff694b80a28ff7136457094608fd72fbc5f8878917951f7e02b90550bd62b74ac987af95c2136478891f28f570dac1b382148f5308fc50447778a3616bc3b1855c8ee318bc0484749a8e648721afc6d706bd1c76067850d09a24f44432886b234a48848ed90a48e0b1c6c99646db851e196446f45418a4e05fa080c5950a0e150204ac2c5020246ec04a82790db64a82379c68105a63b1c16046e189460bf470889068da3193c46988dd23524d7c8e7800101451b2673b96048d731654aea46b5833a4ab2359c0d519051abe78886d3259d1aa6b25951e8d4f03540db804d21151a563fe91d682db2df40f18513019e05b43f3469180b6453a325cb8d04d62d9231fc5f505da238a0acd58302b1182623582f681fb117c13d80fd25d9175e2a9854d0ab64b3a2e4c1c926cd152626f85488603301c05142b386160c0434082c7254e427419e8017004a0aca19dd1ed00e20ce419d82c284e71afc13988990ded16ae1d2870288630fec3914181886224a41fa81808807100cb77457b8d9e58822b0c57d07e609cc4ae88a11229153e3cc842e8a7f1b4448e4133826655ba29ec7a1085d14e62648dbc8a1f072c08442c18582) (ReplayFast.packedGroup 6 0x25ea082c26712b60794240801f015a1d2c3ca896701ce24fc42d895f0ef200cc0188027129a1b5c5b181050e9a247c4a3870b066a3742133c1e505ba099c365833305e21e7c4ad4267806600c400f8027129a039c49f831903ca110c21f895f0f1a0bc4133893706961b5c48e87b70d0a17bc4a986f90d7a1b3a133c0e7127e257c1c8878d03ca27a448287c923260f0c493893b02ee0f3c491422d8066007c0138031129a257c4b3893b04ce24dc15e89e8820b0414116433587ce23e494582670eb50cce07d894e85bb0b8c4984243a60634ba0a1c0e7127d03ee073893f03ca1e144ad861f12cd039e073814303ca00cc00f80270062251c16e821901f6495c92a83990a9e247c0708967048614f4217895f0f4e253413386930742252a121c0e703ca03ec1cc854f12ce49540a1894724ae0b7419989230902007c056848908820ddc1fc83ff1d32091c49385030aa20fc44a540fb83ca050c4a386d50666248c00f8033004e00c449b80fb0aa22534121833507ea0f2449d4243806600c400f802703ca050c4a386d505ba03ec2a8894d0a5a24dc10c87790f32259c133864504850cd60f28143128e1b5407382f1085e0d941d2891d12be1e044b342dd83ca050c4a386d50666248c0738481003e02b4221844108660b7414a86b706ca0dba14ac36d06f210b2073c1e5052a039a16ec48900621c7c3a081830fe5039e18c81e501ce0b7419a86d5123a259c1ca8343129d0e5e0f2843f088210e21a1c1e5087e110421c83358286251a199c1e5028610fc22089470daa156c273424383ca0bc44f487a112bd08b621f84410ab613ba0a1c14303ca08b42bd824312b50cb6365895e8487195c0f287190dd60a942218441000e199c35b89550da61b2c36b861712a6257c49b88e5074e2f5a116c96712b60794221843f045a1b4c4bf85ee845b0cd41ca894f01d2257c0a1843f12a6250c30c822d126a090c36d89550c4a11b2121c0e912be050c4a98619118623e41cb8931123e0ccc27e422d866a03a44af814312a6186435f81e5065a0fdc1168243126e247c1a189d120ed0e5617881e50f02257c4ad85ab0c6a250a19ac1e5052b1e944ad426784ce11da0a1c92b0286256c0f283350f4a250c31c868c828724ac0f2844312b6189c3d2920f052a0bc44af921f12ce57dc3c0926b0286253a1b7c36f085907961ca895b03ca007c0138983012213b431a895e872b079400f8027130602444ad843f10ca11b430886250aea271c3bc89630d761bd44808825072a260c03b89532a5e2552133c5690ae2099c4a5457583ca24aa121c24323850a4e360829289db07944d144778aea249a1f8c57d10f107960f2895a87db0dac1bd82d68743122422084fb07174d4c098858c85270e2caca89e884cf11040988502844700cc00f80270062088a0f2c1e51301088e49f894d0446247a0f2c26712c60794276879d12cd0796133896309da19fc3bc83a107ea18bc30884430c4e079438683ed052625544a989350db619649a383f087db079437843a184ce0e8431786370c22110c3138007138e1de43d6879d12ce0fb45038a13140627044fe952b11f2230c94586db0e2a24b44d4857113322d544f743ed8c2218dc31782670742271c3d6879d12ce1de438684430c4e001c019801f004e00c44aa895f12a624ec4a683ed2a5623e4461928b0db61d6c23b89350ae2249c5aa894a8de3009c8f68ba71ffa19fc00180e684cf24c4133893f12c60f4449b41e58de20794169898283cb079416286f08df31a1416281e48de310fc00f802712c613b44ad868513411b3e378892b0632110c341860703ca25544e2807713110a1e2218287051224d48c889548c6310148c3454f87f6153a29ec39f0a79135634184d4871310f41c4462b8ef2339223bc77d08ed0e5e1cb88b8824708ccb2140978246025a309c04d2d4d180660d8c248b571b2c2d5457b87f648b2122c20b2d8d053e0a78244870f00fc1c344d7807e480a212c0730849122e2358e96881316bc3b143d58342287a1d8c21907610f4e374840886630624300417d83c640a2074c9df1285039e178843f01ce061c07483d302fa0f5426b848b0662285c39a8fed09d2184a198c2f109ae2764073817d0efe0cc226bc74b01d21b2c1ea86e901ce061c2448481087e007c01884d7015a0d949c7871f030615ec0d481931d9515ee7db81971d6d0f560be80e901ce061c00f8031021e15ec08343d393960f541e989d309db1cdc17843d581d2039c0c3848909021b2c38c891d0e8a0d9426b43d387a60f52245c489090210fc22085650d9e13b21e9c3d301cd0f56073817d06630f3c4da417da7d603a617880e913962642074c33101d205f407389cb05e224fc1a586d7123a1e0c1e289c281d3039c0c389cb05e2007c01880e9021e1b541ea855109161e344cf89f70c3f1bac38c8007271d122e21f89c90f0235746af848b13ad0f560738187003e00c408786d501f710fc22084e681d3272c07489af1396039c0c383c907aa26e2074c2f1087e11043c189cd0e96039c0c382f10912120421f855f01d210641e783c51f8e26dc4d585b110bd03a60c384890062184c07d817f23320f144d580e91379184e4f680e9136d0cc607389cb139e0cc41e789b28663039c4e589cf02fa0f144df417d8dae4a8a073c9cb05e2)))) (q (q (ReplayFast.packedGroup 6 0x34ac69482a1211d0e5e21b951e872b426c83f895102c50e3e24c81bb01ba503a17ad44f11a50b66a60885485430954033849d087a23bca928889110e0bd44ca884b10e2193c32891e30ace56242ec85dd11be1cc471a42558fde519a0bcc2f32a4905ce1d9851303c64ffc3f38809105a05e40b9416382c63d7a121c73f0bb62b8c25a4179801e0b620b1c14502c603340bc88ab1c9d05e60a28163019a0a848e98e49093a10f4b6a9029040a3944a2788d310a9058e04c838f072a125c02891f926ce061c1c2931d26d201aca3f81d105ca058c8ff95e1205205e4b858fc482f340a417281d1030e01ec0bc9471002600441d9816b82d60b7a0bcc01f205200dc282851324fa05e422e85d70aa6090a0bcc01f0ba6098c32793a3006a4aa410884c5111e09520b1c01f071e0e14a3f806b26d24c741ca849723f24d9c0288099072e05e40ba849324fa058c8c68e670c9215543328263011a11749c1960b077e2dac3d88aad21990e5e1c7838528fe0e548fc9367018a026401b902903920e5c68c8d2d074310f424e96d4872f007c03594991d510e561c2931d26d207441728395093247fcaf094052052061c0018fc717e6033c5434395870a0e545459088872b0e1421e849d072a553c001908f212221542839372872b12741c2902907262a2c84743918a0e16542a1438f872259ec1c2838f21350e4e23e96d4871f01ac9b3818700a200dc21e839323fe51bc8148e67072a41fc31f8fd315da0ecc067838e872b01ac69b847f0a26431ca45947b26d25b8c27f4393887a4d9c0c38393210e4204b6a90292a9e2c848414393887a4d9c0c38393072e553c73383950c7e20821cbd029087a399c1ca850d180254321cac63f217d0e4e21e90c12daa40a4aa790a3218d0e46001967b028a422483d90951c8e01ac0228391093247fca3794051f8e40a40c380cf17e60e3c5764391a11e10f4b6a90292a9e428c848429185ca0a421c7c83101864afcb494385828a39321b7c01f20aa125404d845908ae17942eb85490ff5034601e8061087a1cfc3eb85d30bba176422f827d23da094417282db26da20bc28585090a1a480443a87bf0d2e4f440689534869b14341d9841107110d2e3a0947309b200bc78886b70bc2481a1a4c7370a8d0d1e37696a2857b4a9c00b86810b0602bc242955a82db064c0b64145a13623bc44487db2616051477042b588ea3452159d4170b210a8e2f582b2851f0ad485c4145828a58b415e417b86820a3c406817b07260a8a19ac76512c90516846814506690d0e24e843d11de0d04b1e8317101a2224443888b0b821774472884b10e2494446288cb097a54d4b14821f1142045c288433ba886221219ac2bd06670304770431b893a10f447790a311120c6c2654145828a126441b82bc828b426c0a282bc865b0b84185833a8637219ca82884a855f00f403b8889110e219c438844d2c4e11bc55c414585c20c644778889132a051442a908e828b00f461488290289079e0f385091022227427b4145893a23bc44388712a6a222c9288341009e018421e803d2c7a0c5cb14880d0ba60e4c08b828904fa0abc12888270f8e368c0a242bd857a41fa178c51b29f10af684d82bd05e21274477888710e254d44448995068217e437280612a2e11142a3864f0d86177c45e87311a461f2c25f917885e3426c4778889111e265441692c106360ab447b800505e10c6e84d82bd11de2224416899506821114328864f0d860a762e0829d2b710af615e908d000623bc44391a9141e3d7a15ec2bd055a23bc47b8889111e00144ca882d25820bc632882df078e0c9215ec49d087a0af46898d0f05bb23bc1a08889110e265441688710ca2193c42595b92a6a1c3c36185c11c690af60018902802b018424e843d11de2034b1e8889054a174c00a42b9a46658f208ac38f163502e602d84a3110e222c8d49251017602e4aac940905f20bd408a8da4856b048484d42a1819a1d6472a429b868e0d243dd4297852e188c91842878db216b2139c1c329ee0264290812484cf16e4563412fa1aa000c7b74125803e035402688c902fe0ffc10a87ab024a04bc9fe83bb020d08b682c8fff1f1e45549f98f128447007c14d82a10069079600f84051a3d05de00f87231e8e1dca073c49d01ce23ba0a1d55324622f72082c18b279e476207dc49d2a8255da074c49d1ae2039ea638464815b0dac9404033854e2032018c0412801009e85b859d22ad007e4ad80e9004e007c4a14027872e00c200fc95b087e11b423780770c7218440a1895f128e02b449586bf003e0a1c18d82b4803f07944ad8007123a1b5c5b38031006610fc236801f004e11bcb0087a90286269c1e78978815b050c01982b905e100ce0f280310f46256a018c0e7127e00cc00f80270062253405681e501f61e3419640ad815a0794111855b128e110c22082f10e861d040828937070a0f0c49d834d02ee48d435b892712ce1bbc374894b04e6257a111c0ad03ca122424089230abe1b5419982f1020a0f3c49b410583ca02b43a0874301ce110c220834b0d6e0db41af8105044608b42ad824f1a4d08b62e281bf1a4d0416244848116c64982056c1e5003e120413380ad091200cc2208027006225344ad885b0e96257c3bc8795020a24dc11689e90e3e05dc47c83bf124e1634917894724e2) (ReplayFast.packedGroup 6 0x48c45a0867c82230094036811104f10c8644887f9111e4b04190437986f2188c081429d887a1274444884b132a193c328873b0a660a721f8ce151cda538c71b429d910e21c44448867105a589cadd829c86f3040c1bc84f72c5a13dc1f88e670c3d0fc627b9367030e18e4812832b07e240e227bc4f72242378c6ef82a08c3f0cac87b44f780ce13dc3318caf0c3d198e19590ea89ef13dc74491190cae0da48054659868205443728fed199a0d0a27bc4f7185e39ac61582a089ef195c24e843d096a0d0444488870dca212c8d4850523b2475c0e894f1208633dc1a1437982060de48b98e670c7213dc7cd46399d12054480544f78bd62b7401b8dbf15be13748a884970132127421e85431e22144420690150a0a57b21bcc65706f23e9c6ef8de322422a2c1a18e9286f300dc27b83788c6f03347cd44f7a23211965458f9a80d323bc4438871111220b44ca849d087a212c328864f2cd6145428b86c30bb2087c462889b2b721194230806909ed0de616e83791f350b7632b849d087a18dc6b28d6105ba39aa31bc003194a328470d8343807a0d0a313cf530006410a30fc2cd05c234221c1c5250c9210321bcc2e105790c4e081831307063aac78f83791e490e0e08183830c3d14f673081511fc50e0e24e81030a7a125c2f58b0d099218dc1c186268c6f17ac24b8b0d099212740818f9b0707168c1c194ce8a7b14f431b85a30c722e74ab846459fb2054472c46398a7a18dc6e5911b00ce168c07486e5054118de29e862784aa45d229ec6231f350de65ce95dc8627040c313837906263c9409086370a0e168c29e95708c6f3bcc0b795dc8c4f0de478f83138206188c189453d9d0e2222189c103062658b48ba90eb02de23ba189c1030a7a0c4c88c454985da212c2bb865e8a7b4604891859d1516000c6b88e9506322224443853d11150de6081854906f23c94312c5a3193e55c229ec86710e2494429e454986f23c7a0b7c16f111d0de61bc849d0206133c24b85490006434c686912286f3040c1bc861f8c4645ca1bcc61f0bd6399c58684c9093a0de42678e8886f30de42d195dd07072224426838286f320dc875917511de0544444900b105a0de230fc61f2232188e24e84ce8c3f20dc0014379a9c62bb4832420d86fe0de41069308887f10fc25a40bf901220b405f41c38a364c0c24c809908fa19240e184db127118660c683f08bfb3474953453792d61274a8f888f0bce17f401e87c50a6d0da60218067280e04fc3e787cd2142569443385a92ac50c4e09080028533105420c90f282b3011404c947b23fe01ac9b483131ffa0da414c81590119185e24c809908f917be11b88048b5b16b424195fc8b8b168c55345ad836e0354a398a44864301140359369263a0b940e88321130e089a2d5c5a320750fc68ec81d507e1161e39f8051092e498c22c84c90ba62a641c145838a0a212a2bec30b068d15ee39f932a8aeb1b9437384608aab5574981454f827e24822a4c12122e9150e56f915126790fe623783f88a7b018401e8deb2c4e01fc675844c8a6f019ca8f88872a4a46a40bd91d6806700f401943f991164944030803d27da2224443886710e2113455c84648773386ca478f42872b3c2453d4385aab647442064139834e34d409c416585ca58da081c1032135058e24a849d087a11742e9864f11a64aa443887f1111e118c28284b109e610342c984c70d5d040e1ca81030772127421e8163006e0e140668ee10a86152429b849520aa23bc34a918911121f6c0b2884b07f21bdca5890290af232dc7e8818728ea03742204537893a10f44778889132a14dc29e4549893a10f447788892cfa1bdc0b2803f030e40a48a08f368a8742dc7af9057217114de42586510a6e1bda29ec7db07f252c47e7439587720e14235839505ee4b7c85944698b425672081d07f0206240a0a2c1d105ca11a2081c103072a0ee424e843d006e0e1402594bb007e051429e8cb711de10fe21f88888a7b4ac421cc5d3298905160a2853d2166127421e90b5087223ba29ec49d0dee061c46389e28873141ca6a4145828a12740d786f6828b3f3c01f94ba82070e541dc81450206150c29e87551c9a10e485b45439eb21b84843453d8e923d9200fc01f11c5144600f89768a17007c3314509803e1c12281c01f274513fe00f8d1e8267007c0994159803e056227ec01f21d113be00f918a89db007ca1744e7803e3eca265c01f2be9124e00f927c8913007c9694481803e1c6a23ec01f2a4111de00f88228883007c8e6425f803e097a206c01f092503c600f80f084d3007c1344035803e00d2081d07f072a11041ca814502c60ee4726806b08d60bdc85c840d007e3f34235804b059a024c2f595cf02060a0a206d0b3093a1ff405192e1081a1f62220c49d2cfa12d40008889110e21c423284410bea42e2221c1992051110641687db0602432a21cc01f009611ac2f582cd087258d4ae791bb0042506c081839d02b110fe4ca809b1096193c32885050ba61cb4ac98549259d10e623591b0886f161c0bb43f982ca1acc81443f1a2ce1f9a1f3cfef21850ee684683b907290f3e1728858872b058c7704129825216fc2c540fd858a03f20b1c16311560e521dfd1a327b90eee175817282c7058cb16839482c7058c84d43a5995e0ce20b1c163074a0e9e25182d8874b)) (q (ReplayFast.packedGroup 6 0x1af400a904300663fb406782dd060603347bd819303d6447c12a83b322460b84537921d150213542fc4303802a1af482182dd093a10f486980e90656144c35d8f7a85bb0b741708d9085bb005401986bd1fda39ac01d849d21a623bc47b8889132a5864327865105ba1b0c2ef9122851b23bc44489950c2205ee269864e82c310f4b6a40eb8b46040a074d4d5096903460198fdc802b027c24e801502060c4c06885372dfa00cc24e8fbf22d63d0c06687111c610056019849d01a214dc17080e9002a3efc021956520e20b1c1a49075018f1a14a6b4015a766061c02782e1088a00cc04c849d02c2195ca8f88890106402c02180cf2aca58f400a85d306d20b1c181845f0bc6031c1a9853f21b203ac30781370c824bb4237416182c20b840278033093a0a3402180cf2aca00541b4846502f50a366698f432966405a074c53727660344019825501d233ec67b82a081d3019c0c3849d087a150c02180cf2aca07ac47795252c7a0c5c443888b051a16a443890c901d22a8cac44543999a3344150453781a2000c7cd849d077e010c22280330656373c18b43bf80660cac7ef43699f4e0334749417b98623a549f38e1a81a312744c2804f006612741d08cb1196a0ae417083691c4a00f4ab28fc1058e05ec0688f3482f7127401e9565063232d4658853702f50da60198a8b1e6a32d465882a0857300cc0018fb506563cd2154c4d1062d07ae03383be806747fc01941c3807a018424e88ef101a0c5cb1e888711160aa4363887124a254d4646957c822b16c40e140338a86045435e8637022a58b401982b9022a187c35e84711cd654641a48ab522461a0c89241158d7a04540f58c1b06d243acb81810286d300cc2a3811483d71af42a18f9a822b1af41b485430572434c7bd88ef111e4b0408a8e6b03d6040c08bd64f02310456477888b24a2221c438888f2582222441689951ac2359424e843d055a23dc1a09535010200142fb85f3022e212c328864f05b60b7c19284bf0e2e1b0c17481148a870ae424e843d0d7a150c72b810311de1a5444481d103aa212c28294f12c5a410a2a1c2b90d7a187c313849700ce00cc04c849d087a25446a18d4d11de1a54a9288772312039c44482e521f2212c2f889950af2193c87a85d30cee0e0c32385428c4f0cac869461f8d7a0da615c80332242027c1b44581865640ca2a3c49708723eaa15cc03305721af454585472dc23e9a2a3c2b9088a00cc026854705c24ecc23680948a8f5b8435e80330c3d14ee0a694852c3909860de814d04c211b444f42d5a80a061c19042b981c2027c24e843d05720c4c16a871111de176cab28c2f185622244438001132a219c43880e70892118c2f9884b0c9a1c3c3628c0e85ab027c15c83130206127421e82d5299d0ae615c853b1cae30a40018e5d0656386a29dce5700660ae400190f707f30cac7d3431bad9a12d2188cd51292d0ae615c849d087a23bc16ac5db1112265443384492c66212a15cce5704321114019800305aa387c7b8854705710b560de8033088a11c424e843d05aa00f4188868916520c5c29a853b2bd90c4601990ef0cae086415c42d58656398214ec49d07f100ce04f86110626395c16a809f0c220c4c0de829d135a306c0198485029a0c4424e82cd27625874011806d00de58441ed91b903fa55dc8d4858123ae19fc0e8936283fb120c0fe42d58d7a027c3088313053a306c0de831100660b540018f9a83fb1db40fe859085ab359c7bd93f905aa5a0a14ec09f0c220c4c72b829d0c4e18e41958e5b21a200f404f86110626086418d43f19c26000c72c429d8c4e027c30883130c7200cc24e843d096a222414e8995270a428ca5b83f10006383c71193191c390a7631380330cae184414e42b9893a12d444388712a6a0d0444592511112219c01e9629101a045c15482b88c4f00cc31c861105ba0cac6a38d4b21a6397432b834280671acc04f8611062600cc31386bd0c8909b613685b68d7b127416c4645a1f23a5460d912315161912313c6270d67027c3088e570625189e357862683d75a0c0f593688c4f00cc31c809f0c220c4c24e843d2a3e221c12a86b31622000c3138e6b2cd21aee9fd911e8d6734347b64033813e18441898e5700651a4eb6a90488bf31cdc89240338c7218442a3803300060a7489140338c2218e42a3829d006505ee01e8061093a12d4a92963d062e05ec44385a9219100ce87c8fa90066448a2a3c09f06261a4c05a8b11000653142a386c30e7e177e1a085f90dca547c44486271ac23a1c2ef85150a2e21f2349c0e1013e0c4c10c86930d5f327ca8f4693893a547c44388712a6a222c928888910ce1a4c7b68f7b007a112c2269629101a1b1cad0811705522252349d51f110e46a49b2853721a519161958fa8853b0a74477434d83360d3231cc09f0c220da660d831282df126441b83690bd64ac408186391d1e547c0b78e5a8c730544807951f02de3f721b4c8ab020618e48ff89510c8a0da412a8e6286d314dc1b48fe48c73040c31c91ff0d26384c0a88f388d271a340a88d0d1c411a366868f488c7323bc027800321a2000ca378889105a4104576911a8c471a0ca8d448b85c6122a1bcc0031df50c4e081862306260de478f44f7858a221c44891a90ff246cc1728337081608bc09b92ed004a01b4037845f04f2) (q (ReplayFast.packedGroup 6 0x10f462f8f1e86ab3bec2358e008643033474442e78d020b9a189d1a913750ba6340831909220b4c025887f0de50b9e185834727cd07de1789333037e2f840fb935285bb005479342b580d60ad2160c7db105a0c0215acba705810aae00a8f2485230054790428d802a3aaa0a2c067235221c405d814523ad0a2e00a8e0084cf0dbc068847483bf4f141758960823f10cc3478b1e80d31fb41758d74802b005403480e7837600ce24c87f6802b1af4019809f093a005407382e1022e0c4c0ef811f019a47e47bd96fd1e85047e0ef809f002a039c08b831311de222c928861102060b8435e8033077247e40908471023e2ad48e98683040a3a2c2dd8ab083bf027c00a80e7022e0c4c35e8033093a462437381df2dfa333415041df813e00540738117062623bc44388712be246a408183b50c220b8435e804f03be4ecc0c391f9106e447c8918483090a55042c984f683bf027c00a80e7022e0c4c477888710e257c408186bd0066077c32c8e6a83bf00540738117013e0a3208fc36902a23a5208bc1b32765039e35e8033013e1274073800305220c4cb7e83bf1e85039e00a86bd0066027c1488103062623bc14580e71fda434c7bd8a1d1cd6517c88f859d033e0c82073c28b013e0a4418988ef11121af43088103002a026424e843d092e0ad40738f6d28be43d42ce884b04ce141434493690cca1032073c2b50516027c148831311de223c96086bd020600cc08b88ef110e21c444792c11112214c4ca849d087a3d0c6528ca1033e1054ae3811901d21944a6282e905ce077c15586c30baa18540738461023e5baa15ac09f05220a3614683128523005458886bd1f360a2e35e86628437019c24e9381154e4f14298899683af141c2ca93072ba5074e11188c080d3005424c883700d1034682a8add0bd61ebc22e406980d240dc00a88ab01a20e2410c8069002a063430c815100ee00dc019849d087a32ec79c800308fe3f642898fe103a61844a8c82b51fc9074e0198cbb009e00dc24c809905ba3f8a068c015093220dc068416f83a2076a068c06907120344aba818909a6086400a849d087a0fc40b796ab0766145c28a81d303ae547c444888722ce0a444a441d782b243f20e9c3b3031232246428f732a3e22244438995105a459c4a486510c9e0b7c0eb81d305161cf42e180050d2e086c1aa885082df08640198e6307661aa416f800b2a2e05bc29e43f180d20e2406895750312033c2698219006e00541f883b31ed64da498e82e503a22a1a1f8c099183e397c1f88c0315be17ac15a44d38c320e26269801502062da40e08bc303260e2226ac51b2606300a269c0150206070424c80b301a111966018cf087af13cc17840d180d203421c4c46f146d070e41a838880d301a40e1849d096a040c269815108ca1354146888f25820f5a26ace3d1cce41a2269c0331f7a1196034849d096a223c960888910a620b44ca81c3020601441a442dd82de17ac16e4069893a12d444792c11112214c41689950386119403442b9855a571a034c1c3020601a40a8831900660ae2232c04f02060d2620a95c7031a1192034c49d096a223c96081c3020601a41a496fd09a638dc08c82e506564da47a544d3893a12d444792c11112214c416899509a50d26034849d096a221c8d4888f258222244ca81c302060c640198349057200cc8ec811905ca478c9b48f3a80d3127425a88872352223c960888910a620b44ca81c309aa01a424e84b5111e4b040e1810307af0464172936906563d42034c49d096a221c8d481c3020647644448069031226544168853111e4b0426a8867082a571c08c82a505ca4da47bc804f00860f5c2264069863200cc03482b985723eda034c1c3093a12d44448995105a214c44792c1110e46a426a810302320b949b4849d096a070c081888723524764019868d0066127425a88872352476463c8c7d1e76195c03444d582060c64019834909aa38dc001811905d6383a26ac10309a7062402784152b8e1196152864f07af0ecc2e982df0f2e0f5a1a4ce251c5247640018e0c85bb300c22e42a7882a4c320e1c01516d2127425a888b24a2005410c83190a5a00cc16e834900c2013c98981c3007601fc15385811e950a9e1a086e5054e31fc6868342854f018415341c383863eda153c179054d0d2616e801517860c6471b80030656383a16ec015043214b401982dd0692070c027931312a23cea16ec49d002a07045e18499006610f425a888910ce265444380e90ca259ac282872d0aca363c71984c92ac639b200ac2dd002a00cc2e443699c62546480b43039e22103216ec2dd002a47e435e82e121d50b7600a82dd0d7a0c0c67c8cfd1cce41c431f832b20e6509c7a94303893a12d444388890d7a005416e9367030e10f419580e92cd614144ca8651076634348b3894903a20b946838fa90c3a4e7c7d242dd802a58b435e90650d7a127421e82dd06060d2601d8061093a10f447780e91112221c4458341298a144c28b8515132a21c414d92510dca1704328953500fa1b0c5cc43039cba03a419584b50a26386c4438e910766361cb2442dd8066127421e8fdf11de2224443882d01d20cac5769669069214147a19017202644bc80c40158d7a00540198fed20860b7408181511cd623bc4478887258246a48ec8f7b019a4da4b5f90d285bb) (ReplayFast.packedGroup 6 0xabc00a8d3d0519054624e84b5110e21c42ba828b023e005429581e681f7054410d84b300ce146c2b4805f002a127421e84b52a4a03ec444888705ca164c4ca91a910e2475c8ec95eb2b12159c0e884f30be2134c3a8884b0686127425a888710e215d444788b31112219c08f8657043614b402f82dd083212fc3c887330e5e21ec28c889b049223442244151802a0a2c0a88eab04364e7418580cd00be005424e84b51112221c4ca88710aea079c34082a1068217c414e862306874a1478142a1932a37dc0c691670ca2074439b950883cf047c32b801518de3c041a18e0682a30054755828b019a017c00a849d096a221c438857502a2079c75b4151802a017c06686570542054470042a1802a30fc1a18df4823f017c00a811f00ce0a841b4d0311e410a8610d82a120aa047c1aac05f043200dc00a851b0d2a46240e881d509e64c2476883498a36125404e8441180656ca150c11f0436017c00a849d0d2a46240e881d50dce0d241aa93231d96310c1504355802a3adc61f82a086935bf477d416589c20f8208fc28d023e086c02f801501360d2402b905511de22244ca849d087a05921a4c0cd002a12744778889132a0d248f18dfa869359b477d42f98136125402b826683cf05446fd411f802a047c7554165909614140b2411f823e026c24e88ef1112265410d905500ae017c00a843d02ca14140744165843200dc8f9864703ce193a08fc003002a047c02f8eff1dd6500c2ce8889111e22444ca882d25821fe408c95c705720b941528dfb213a01240e882e3088e531432883cd0ba65a7c16f411f8436184402f8219006e005408f8165187a23bca6288890ba6176c4ca8ea50ca2015cac9872d1806255c3bb868e82cb017c10c80370436026c0b2905500ae047c23e8647002a53140f3c5d32b2631943d741658436000c02f8015093a3bac47794c51112223c4438995258221c432895c70e6e185478183d708c1047e308821b002a12742438485092a23bc44388710872047c75295650bb60004566846307ae1a3a08fc8ef111e4b044448853105a265410d805f002a000c775811f00a64e741a48eca823f00540018eeb11de223c96086110436017c10c8eb702a237ec024806b02ca105408c819f040a0b940e28677023e088c26282f082cb4ccc68381651e05047604e85210819017e477811d00be0d540818015110e46a443891d72b1207442798da11e41047647780151e3e047402fc0150206017c0f383550cae0e24790411d893a10f44448887235221c48d991d72b120be408e4355802a127421e835506d23aaa1aac01506aa040cb2984731da10da61dc884b06d22dfc44391a910e2475c2bc958886d315bc2b583f086ab00546058f1e83cf0054777895103ce0a2e00a828a83cf079c10d849500ae017c00a835500ee3aac6328c610136099a1aac05f02060054148ceab18ca3184a138e0085170de4755421b802a1af478f41e7802a25447774193989a3a8ca138df8823b047442594b71bb6079a02fc2ab0206064c10d8319092214c400a849d087a0334145805f2a3e221c438846f2cca3804a9a84f31e9a3c8421e94510af23b440f78a4e80bf005424e843d088a0bdc24a805f2a3e2224443887105221454a9a94511da2212c0f7924d278e2dc2148c01506a90a2e066809b002a127421e951f06d2221c24d8871051611bca9a8291156a13cc0fd96492cca1a1418385050a1616421b4c5eb00ae0b1c066809b05160d042f8829129ba5924a45802308be506c183832929c218f41cf84fe8517005424e82d91c05086e0c98103002a086c24e84b5110e46a47558a0f1ddd086e00180151df6086c00a82f708d63bbca8f888710e2223c2f38889093a10f414585150a9254d210dc0150006547c44489950436215477e421b843600541df8291093a547c444888710e254d4279888f0bce07ec00a84e285230da414843bfaa3e22244ca88551c05086e23595428327040c00a851706321244791821b0a2e0fb400a849d0bea14dc02482c511de0efca8b8889111e221c02c80010012019c4ca80830bce21c4b1192ed2ce630f4757865b27ee3a7c09b85b10ea213cc7e4858f099207cc07681931d4114de00a95172a32019c6f943ed802a3c8c06683ec8a2f00547918517002a23bca8b88890016019c41691c91d45145e00a8f2301361a24a8c8517009201acb0d8e410c0e18348fa82231a0e1ac41bd968303de037a28bc0150a6d086e00a821b1e46145c00a951700ce3aaa28bc015093a03341f682d91e550fb600a95172a320164a6e83bf1c09086e00a83ed016a019c28b951704363caa1f6c3ed002a145c31f8eb087db005424e843d0a7e14f4a8c8f2b1dea23bc1cb8889111e221c76b85e710e207bca9a84f30a920fb4798453f802a4fec1b48f310c7e3bca29ec0151c0e14de31f8df88a6309541464517802a3a8c82b8ef48a2b005424e953089ef006cac744e39dde0fb61768e870cbe14143a8859087370a041f6839a8447088c27144d38b22123433e44b3a6660bc40e884f307e31fa48eb43bf91de221c438888f0bce12742fa951727ee196c2bb8882877312743f38873111212ca190c3211f350ed62038b9487133aaca5a8f2480bf146c04d94b529163d3402f840d26a61c84a6d434b8b6a12540da85212a020d2c2b14369802a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4a138c5431e29076629e8eba82cf429c0ec816706a647fc0ab853f145108de11b889882cf0764028828902ce4dac9b3834b1586156c2a9946f158e15cc2b88a5715b246642038ba30ffe0f1a0b3c05115be4d9c8fc834b28de47fc0b3890f1551059e13580ad02ce465452b808d00d60e720ecc13904e204e4144835303b23c4c270936b05263e3c89590a71ffe019c492429387d6026c26c84e109be12548ab8d9b2256429c7ff94b1033a1f843ec85e7234a21c439290590a420a4c220830322b1110625285f5122239e2149cd9b16664fdc220915883b30a240ec85311e25076678983eb06a60a2414985930096564c2e984951b36429c2308fff0cde41644d290550bca144c0ec92831f851186a5887e10fb24aa48d286550e4a1cb4310905885270d4c09c82890096564c2e990a70d6a3ffc82a846123de29f456a827505262a32230d0a7233a269482c96c5248202921a9c34b051109a6134882a869716e428c8ac6845b141c0d2859923b904e6116834b051204e45b4813922a6125c2f58b0d09920d4c60d8ffe86a71cfc28381ad25b6151209cc49700a2026473e8139214e44ac0308415032252fc6cd8d971ffe00eca0389210faa3e3c96082671c12456209cce7d0b7201448a990a70a32118443084150e7e0764437813920b204dc1a9938888c3429c0ab84608a8f016c4944461a97e289a116cf1305120d2c2308e7d0a8e44ac24a930b0fb246943f092a9087a456c2da822d0ca25144396963920b108b66cb8d9b20aa17ac958915905f208b22a3c34b1cfa4c2c3ec912b0512513c8a9454390923e42230c34b0512429c2a181910b72118456345439e2639f462c912a8a7f52fc73e434b9cce0d2a29ec52b1e7d14de037806d25ad0d2e1448f1308d6550c29840639b2a36647c7806322b108b68ad8d9b045a0d2c8ac45319f1e14ae25688488a33118485343f38c96465a1dfc00b1aa50ae65dd82b886c7013ca37820f02e2295a144d155002a44e20cac5b9077d018e17984af0da206548e7890b141e38b4b01865d0512569c03183f306c5145e98e8aa528fe57841f882108a2b1f0c96084ff05d628d46d3450f8e9a21742f6845c8a17125c04c8481161e217456f44ff8ca20bacb7a92e0897f47949e040f58ef22fa425f80f50ef647f45f344fd8b7a12fe3bc8beb1c86496c25f40f58ef203d425fc4bf108903ce07993c089f30bb4160935a89df00f4b1e44e3837602ca269d6610a26416a265c77512d207e4683442f846e10ba23dd18120361c7483c426f802a09ba1c4c38908f61e343c28bfc88f70e245e98781179d11a69dc847b08d10d561aa9219013a103225fc7750ede0d9c34d8702803300649b744b3a256440489b848b87aa3fca243c30f126511ce04d82cb00e209a214ec48d0539074e02581d2828718440a1438f8a3a0e3a230c56902790ba623582e8850f1bbc14340f386e203ca224c4e7284d07c624e81f08873148c21c444780a6143a122c4e70489025602480948883026c2eb40f386f603ca21fc09d09f910e606d84f8886306bc0cd8ecc8843040c84c441983f63a621f8c06b01862e9c04d804906d60dfc093850304b64dba1f6ceed035e437218fc31f07da0fc474290aa873b05f45a68f5c8033052c00c95ad234d0da65f3839d17d10c7e1b4831f21610fc62cf859721510fb62d38fef0b3642f21f3cb3716861e3458f40f597d62fa43bf8bc4803703d400d43c795522a6c1e38ad68037006cb64439d8ef62faa164c04905920e7404643e395522b543c18ad887730ee45db8bab07962f421f0d06d223a404438e917687af091c82e824e87a3080c5ca43cd8fd637645f6877f178d0f0e1e18bb117790f0e1e183d107962ed21e1cba5078e2ea21dfc343158d0ee647e8bb307862efa155c86905563c521c4cbeb17ce1e0c5e243858ff24aea1bcc49f0d71007600e95c926f90da674583e686ab1ca47844343a59a16543434341882e01a2189c4072a450c460f1859529a50b762d18f9a84df166c89c41f1893e128c7c341b186121d9c2108b6c8217053495884e1037e1f04137810a829301240a6963103620f8c0f88148855f400c0a08fba82db40a472590ab02da3f2a155c19b1d9d05ce175817320b105f60f0817c854306a40cb8fba85172334145429d886219e214cccc519861ada0c2c18526020c4c3ec428d87060e12145c01521c501a603495d884ab0a642bf907c81f30964029809b084a436413f84ef01ea03e4188424986ea48c493341f7a63e3eaa0b2c49502c900560fb8015093a23bc444967d000a20b44ca821b0ca1043e276810e84370f3416f41f791de17ec00a4145891a05120f3c1cf0ebd05464ea95d6823f17ac1668eb9091503ee0a681f680bf11b4b264015802a09540a84015802a3aac07d805f002a047c07d801500be127425a888f25823c944238eee82a303ec155411f8432048479240fb80be005408f806706d2047c10d80fb20aa0d5208fc21b01f6125402b805f043200dc00a811f051a026c63280d0823f005402f82190436047c07d849d087a3ac401b8c7300ae10fa07dc0fb00be00540a8806706d1054607d811f0436017c00a849d051605447528f011dfe0334a018dfb110e222c0308871204e4944adb8ecb280e17c475b92ff090a132a0a8c28b093a12d40a88681058e) (ReplayFast.packedGroup 6 0x10762ed841c87930f2477d826d002a0f2407d8431071a09b2218c7791aae3dd49fd8449220a132cb1f910887930f245458eab065609b21e4ca8b086209b68718519178609b4274895d157909b628c8045037a02ac0a6920b01f62f0c3bc874b082e1cdc5a28bd1029214ec48983c1177e0f245d9835d073221acb43826d07ad14c63bc874b1b71146628c910d15163e3a28ccf1301f61cdc27f44618a0e54320ecc74921fd05160ec900281f7051407d846102d90eee1c98f50828b03ec1dd8145002a128c4278bc30a2b44dc00a8393209905161dd8145178645dc3a5873f15ad091e00a9100828b05b49fd85151ef214540b693fb077616cc0a28247178603ec28c80151f0914667a8871d1e81145628a83bb178605b41238dcf09d22af228ac32b01f5134e9e88ff288ff4f0ca558fa087770eec07d834502da03ec1c68461802a4fec7c14431802a0e347c143bb81ce03ea155c38d1f0903ee07d90e283370eec88a40fb81f62f0c0b693fb05563e648b1819b109e418c23091348337445c0cd90091786458c3a584310e3a418a218d0091786458c88b81b309d22cba0cdcbc322c622340de90630e961cfc0cd8a44855703ec0b682ab109e2f0c9fd841fa2563e3c25483c687d73fc47dd84611e7d0aae0b680fb1786454c12393fb08fe107c15584311eee40fc39f850d0a8a22bc3e183ea88ff16cc0d9821d03e654a4569842688c312a40b044319ffe1c7482c43ff88da2aba0a2c1b30a4e07cc0a28540848f16cc022920b029a06f43008483260a093c1238769085243149b743b98f6a1ee48cc88e907710aae7ff84d1221903ee07d90e284cf1254440959281f73c4c8ad816d27f63e3c07d826722b10516096858a81f705b496f931927f605bc0a28f911e9e4ccc0e880fb1e7e52c43f087d903b71f0c8d281da828b0514052416fa6320a8415580fb808e03ea0a2c7d9234a1f843e19319028a44b4825816f26650fb605285150fc1065e98c912b20b23e3c0cb814487d726746d341458eca16cc2548215014a07443ec8145273d09c6872912d1f2212a413843bf802a44da1ddd03f019e578a1cec0151e1d0d8e00a913a86a7128c57b426785e612bc16089070fce099a125c015220a440c35c8fe684731654218959c842b288c05241d7837208520b6c0bd0283039c871410f80964ac427081b901aa043a099c5b5047206d40f794eb048e092c21492268203127c1f540e7802a436a071c01521ba0fb439f81d6817b05b408080bd01c60a240738015211a500c4448809028240f2073d37101ce04ca0b9c3bf111105b609993710067070401940e9954e3de2071c101221a02f605e800302660a24071817302da0d8c24f800308760d4c711803d01d212d418b8513111213247ab89951af90d4e24f843b0b6a0abc01e84b5062e2224264858317bd0abe0018e1882e705cc05e8293800605f600a8f8282e70a24099800301c62f0caf0817c81c705b405e82890006038c755416d865602f2077d4a301dd02f61a98173000602f40998289052647fc027946f041e0e740b683bb07fe585450c87e7027e20241574293851205cc0018293041e0e7452b4293851204cc0b980bd08c2000c1498661100d118614981e1264614fc6a243ff902610545264293895a212476f40bd851204cc0b9835300060a4caf0839d095a416428980bc842b4ba41ff81dd042905ce8ad80031f1e04cc080828908c211fc0b943bb877638ea23fc1c1093216d429093a72c721d0ca3980d51ad901d61b9837100ea1222230c2930511101e2da922b0a6e20521decbc31e250e4678988eb22ad099e00091ce826704041de81332231070e89181c315d906b624f873f10aa0e4c46c8f4b23b605241c881ad1e7504ce144850704ce127c09943bd877a000c13383f386563e6a1f5d06120610ef61338de90511099e080910d04ce454a1a9c0031f1d099e0018f8f051210ec256850705d64db40058928832b36d445693d0817b4dec17587e70179059e00a8ef68273005488185950a0e4782099d5d302ce2222080c139051204049b88133032a2f0c08180150b3a0fca0cacbc30206500c2ce849705a904ce9b8828902720654028936723f204cc13342778d3209da133c49f002a25645618353096e2b1c444823514ae15e44254101a6e204e41448101077a2da4081859d093e0fac0819403111e4b042ce8103006e014424b8099080e0054ae38847054a5384133913a88830cac7c143bd893e52542e98b6902061674adf4101851204e49b881010779101e00a83f3954e3e0a080c5eb15be132400a91372c5604021dec13905120ef49b843eb8ba656fa1dec49f077a12dc444899502f50ef600a83538b2a44da0bec17d041e295a1a5c4492a6e311a1a2c0151e0d0bd62ce8ee082cf2564425413982ce4dc45b4834b051204e47388e7f05ea110209cc16726e2306c0b39371069604e41448353080e0fac156803b068a0ef448c87ce877b0ab41de95591f010d4e03d8b1126ce134c1a98187087a0fcc23f905e87e70ab423a83f28883215473f4345868a3e42203d15f0a8e3e521f5d0010a8e3cfa1a2c2eb095a0d121a5c1670696213c5e1807b078f454c1c9905886a744b41c9904a826702649b5850115be098c099434b851204e40b3912b22ae366c78985310c7e11248ac42938a56)) (q (ReplayFast.packedGroup 6 0x76608f8f068387051cada41bf83f6030c011948b0a4e2514a778ad30d5a10620d6c11f0359066e0cd814c835b58b4783419b802a065e3708f828277051409d814dac5a0d1209dc145029a065c09d8102832f0d8c24891d3296a07bc0cb962d197e3c2c1d08ed4832f474c0f792a700e252d4a93830b032e1a0c6c683470585065e00a80390336452c0cb90508337005401c809f093e08e20a6c3a7029a05120cbc1990b421cd4234414dac5a05320b7c16f0af5053696f8eaa828b39a40a68145033606b458884a1032d06b608b84a107de0e4c7a5419b829a18940814197872641020c9c1b303e6149c2a0952915a604b42c8416f8766444a0a6c491028a05341d38f78829b0534081816f002a20dc242910923a60c2c8fd92af040a442c444903d109a1b8a0b7c2e102de0af489390952ba2141cae1892f115105be00a910508e225046ed414d829a10f424e8b1105c220dc242869302a752cc185956a829b355c17094b32211051677d84671cd1047e0d7811e8277084ca74411f962e4b9a07dc06b0bde08dc04640e390aa0bcc46e8479023101be3bc805f8cfe05b2023c05f009603ec08f806b008e1254037846b0ee2492a037c0fb0d1203ec02f811f008e1a3c0378bc300d602d404d800700ee54dc8f693250cca07448f985050892038c0c98cbb11e2337a071c0471786047ca9b932503a2017c04d80fb00d647b433291f30a0a112407182e505c6549c90c807b02a602d403b829081c7317466288f119d901be2da814d037e01bc0a24047823e01ac02f804b01f6001c071846b008e0244317845b04ee0ad2071c0fb0d1203ec347811f27f6017c0b7813b01c6438a09dc11f00be03ec347816f05c654dc09d8a67039a28ba0b7d32500d647b49b3850b046608d422486e9258504ee08f805f00f601ac8f682e52a4e54dc90c8c1b05c604ec0a9844906960e4c63441538dee29bc1e292888277047ca9b83c6823f047c073811f21c5038e00a80e321bd047e09d805f1cce047c02f413b81f604ec344414589c24ae209dc13b028a054c02f807b0276051400a8345109e14520a2c13b077a017c09d8f13109e107a09dc0fb00f61a3c02f813b028a065c00a86f703520e3479e4145802a4b7c155413b81f61a3c02f813b032e027c03d819b035205bc0a2419b8b6a125405287e125520fb47c0843d0ca21cb4b1c87771e9e21047c941978b6a012c003814d256213840df8be1242624e428f898b263d059e1f287e08277027c13880fb0d1e3e3c8958197042a455204bc0492dc6023202fc09700be039a09cc0050435025e871805f80be2f0c09c8063012e4fec09c813b002a355c8828449093e304c884413b8272443204bc13900be2f0c09d8015012e3bda09dc1391eee017c5e181d91df104e609c805f0276054e5e18344827704e41de805e8273000c0208139027611fa0a4c49f06a504ee09d8139002a010407d80a30fc24aa40a4867f250a3e320a4d5af02774f0c09ccf8f119a44aa04bc38d1ee9018e0b38ef880bf017c03193fb162204e404b8d672086447c28984490386440a04bc13900be018c588806b008a026407d8007261e01ec09d93f90d125804aa182cd02964da43168097174e11da04bc09709ed04ee1c98ce282732a2c031c063048e018c1df807b027204ec44b8f40827705241dd413980be01ec09c8063002a04ec25a888910ce134a09dc2cd037a587425a84c911120c5c4168e748273018c09d8139027603ec34780630d1201ec19581ad1efa0e4c98c8f4a8277018c1f9805f00c6098403d8985002a090c7fc405f80c604ec02f8139802a440a02fc13b02a64fec03180fb00be011c77d8015220a0de47f3405f8276018c0b3806302a604ec09c93fb2ba2017c1254139a7f604e46288448827304e400a910482a704ec77d813b1ef20e34031413b80c6005489b806302760d12036d2d70f65018e031806d03fa2c44035804501f6001c136960102a608746ad910f1fd24fe40cd421d800601b20fec0fb008e2a2c3448d5b089101b6036910c80df1e8caf9406da2a609b407d821d0ef21a2c031874b0e720b34036895d275901b607d8007241605340de88152c3a008c037806d07b63fecaa291b907ae07f42db421da2b6454c07d826d00c60b3415084e912ba1cfc557862d07d606cc10e83e309060e421f5c89707d50f8e3d28abe87232afc3d19473049e13dc0a9835e8543052420f426d84da13a44ae83fe84db0984031c06304da443c77c82a101f61de4347804709ae3fa2150c26d1eee3be488780630e6a13fa136c0fb00c61de4347826d008e1de49fd85b7011213a44ae8aba808f01ac023814d2c0109b6789827100c6010439a92e080c744340018f1301f60e4413691af0fb246a43f085e72582018a136c67f22b5085628381af23c2029410a87d90ae621c4ac440fb81f62f0c21840fb84da03ec073426da1c603ee07d8737054201ac98780fb0ef24fec265826d0862012c3048803085e0f8a150c53701f61cdc15044cb8dd6112426542a184da10c4304804b01f61de44018ad720aa1d1c38c871f082e3c4c28c806b249a4c3c2178389170a155c2a8853b05422c7a29bc0151f0613fc7834531a3e24fac8fb91eb2b19146678984ff1f1d10c629880fa8793128c24f8eae84db03ec1368bc30a6109b61e480e704d9) (q (ReplayFast.packedGroup 6 0x3cc03d84b51112265402f817a829300b419580f282770cac7cf40d180761fd4040407586563e8202fc149068a04ec02f807503e200b40798015063212d444489950656194439b816d0cfe3e3202fc02d002a440409d8099002a014424b805f16d200dc6bb80d080bf04ec03a802d01e6005402f814f112205ac588936700f6061c1db913f209e144c1d9841082d704ec03a805f029e22244268015084244e4ae19136827701d443184b5111e179c444882d132a00b4079801500ea218c308813a82d3133c0d383d880eb01d4308802d01e6005403d84b51112223c4ca882d0bce04ee1b180ab8c9e194436191c92d42094c09d407582920054783817102d200b4079801502d6026428d805100ea05e42d89303015505e6028851b09320264a37820d01a105c60a480151e0e00b400a910102d24ce401b80151aee0be20b4c169077d05ae1958f7482d300b4079807b05b1054e27584c30b21053e00a92c9096d017e01680f3063218ac02f8088829300b408d80f282770aec2ff411b80f6046a055c09908c900b6055832b005a04ec055402d82920cac0164149805a0c64149406585e6385c00a84a10876547c0bc96650f1e223c00080650bce58f418b890b0bba17642ff84bd0df504ee18c82ae824b3af42688f1e82471a0493f41098766075405f87e729a2002c004816a815700540168e72809b013404c81b72bfa02ac2418124820f128c24f812e805b039c01688ab021102e61d98d0a816712640e08d8f19e202642048508805b005408480b301e610ec248802d020e048c09d80eb01720b8415e8ddb228d04ee41b82e1090a054a091c10723a6005421d913f024607e41018103209e5ba4a014107a54e01c400b802323a6074400a94b504160814081812301d60f5405c810702de414a083c0c506161a041a38381057e0cf47298399081603ac08180152b36041c0b78fb8820f041c086818709920e141154123a54e01c401280170616474c6bf93b305c20cb4161868304f2048c19b402d821200b409d82e10b720d0c53b413b805a042405980f3092205240a793b305c2072409d906b020603ac0b7413b802a10ec1cb8ce70275053e00a94e30916040a0a4c0b3005a0424079814f09224ecc1708148829f0054a71965500b2040c8a18cd71fe9052600a8d7f0392450c09dc03d0942547c277888b0ba64944b4c9697291900b624880f3021202cc016813b162210ec72b8ddb0d5e11ea09dd6851622005421d93b3030e44fc420904e805b2c4400a8445087659240fd846f060e293c90c8a910276052489d84e9072e00b45574149a9ba005cb24830703f6482c0de8483029e5a3c25f413b802a450c82781692cc902ce059817c817300f420e40b381e60efc059810902760524251803d2aca05c41ea93f11996331c05c41719a6615b4add414981e6128c01e95650212052408b856d27a20e4c7e0414980b60b840dc413b9cae04ec02d834316fe534c444888b0d4e05c209dc149094600f4ab2813b12364fc46798cef017106e634082c707490526251803d29e607443f29269026e1f9c9598612816707f408480f3037208040598faf0b2a141cae9888910ce4f447a48e57040e3d92059c1490876084c10a80b31e6e16ac7a240b3807a10ec1cb951f062e222442680b31eaa570c81440b3aa3e22443fc888b24a2222443384c9110e10ec0db81db0c2602cc441813709064a7c297853525d251747b042158292084c72b8f40842700f4154420184023e82103c84d0af508062508201007a084a100c2010942005401e95651f11080616382e1009a128421d839709de174cb4c85e31ea2149ca7988c90402081c3a74213916a0c5a0dcc1fd021203cc02d821503720fbc10990c70622574c81488891116219c92893d103b63f52109c05b07aa246c9f8903120f2222444586a72035076e02695a8837303cc08481fd042a084c10d93d1201e00f421d844b0992076c83594f30372184a10dd20111164fc485c42158426395c2b693d1201d084e251803d0876547cb328317111214ccb3c41fd83fa3e6a0edc4a32da906e60e881370fc9042607980c1068903ce07380f3028901e63428078817732a405d40f3821203ccb1688ab223106b657983cb15d50426123821304360d140798491042a04240ed8103061600541df81b9043a074489c81ad1fe508760dc80150dfd076e08180152272305c8264109802a08d4081809b002a0efc24a8383043a076c0c3818b1bda339c02a921109c24ac4084823308e9076e0e8801525ce1f843ec81db209908d6102821d226d08ce06b85e0843b146c98482f8842b0b9c23a92a7002e03141738015077e1254908845708b2137c26c85d3246208547888cc103524ab210dc0151f060f741a24215aa4e474c24a830b013647cc786867d0d0610da0dcc4e1092a14840dc941084270d1400a8f97227506b62ce81ac83fb0fbc8ba41d99ff62dda079c0f301cd05be0c7850d02dd03ce0798145802a39ca09dc393205103ce0a280f3027506b609f8dc2823f3c243938354821304241f4903511e903ceb16819b0762040c079811f03b207f4030964905ca0d842fa8f2281e758b40d680610336124408f8121087a376c790964905ca0c1c0fd80c306c2005c01285f10bd60b1c22f827f065218f4a70839f01e507f621e8ddb1e41) (ReplayFast.packedGroup 6 0x1d2c2db93b1047a575c19b86810c6a25a41e683e0806f006c1a28837093200dc0818015227e01d448d905080eb00b441b849905c225d407e40378036009c1a2802d106e126417082d3018e02243a585b710662e5a013c01b005a05cc5458095006e009c03a8f9f004e006c0b98095006e01d40bc80370b3a2a9c8774075ad9a500a013c01b02e6025401b8075005a2a2c0bc80471ec6421401b8027154d01d624f831a806f05e40168a8b014e00dc7d6811921f500de0168a8b02f2029c023807501ce00dc7d240e7a4f6478c002804311a63d148f3827305be0ecc7aa40a7805a011c0a68f60812b00b40b98a8b00360f2404a8319008e3c8418d8eb1081e3b9a04ac02d02e62a2c00d80a7012a011c7798edb1dea0404751409582e602540168a8b00360f2479082f5096222244ca8f2323c605ca04ac02d058a039c0b98a8b00360f2479185db012a03ac09296d681cf008427a802c812b02540b9802d1516006c1e480e72d9a12c2073c5db005a0b142cd8c651e4e101c75e8043089a21b495491e2812b006c7904065805a0c640238021020600548828065006e05aa032c02d0632011c081940311221fe42ce801500425b14af0903c806f168c0b4401b8036019404a8037000603d4073811b002a17147c1411b81ce006c0328095006e000c1f940e78036039a07ac01b01d3058c0164037805a011c01b802102d6046c074806b020600546ab80f5008a51fca2f931d207a522c0e8818f152e02349578137103503a60168047023603a40d84095803602540018065039a052400181d903aa04ea0ecd0ef03ab176c9578889132a58320a4c0650036025400190eb07f200b40238148839b07340168047122a05260ea832b0291025600d806503b2008404a80151aae00b4035804702d6046c01b84b911221fe407a947f28be4c74a4581d1012e04dc321822683b3019400d81b102d600b4023811b01d10756b6684b8839b00b40dcc04720fd03a601080e8812b00b402381b8803701941a2802d106e120c17093b3008a02640bc8095003603f60818021002a12ca00dc9750035025641b82e127660b140228099022e395c04a815125da03f411f930482a30b14012845f04f217a43168150832f0b8404a93b281fb120c4768319014e02340a5823f047a08c419b84270b1613140f2401b812a0b1418c80a7019a08340e480fd003618b419f833907ee044497680f109da03fc12b801c82e30b840b893b282f300b417093b3004205c6236809482d7008488c411b80424baa032c17900ca046c0b581710006065c0be41718132126423e8015005a01140108103219e105408c8f75154a50149b480fb0cca2aa20b5c11b01ea000c755832b1ddd046e455834480eb128c18d406582f205c4032811b039a000c03a81d482330bac08c816b1071075608d90f0839b008488d411b8236040c20a82ed2511070608c94ad1071046e0e08003002a046c7b441c1804200b40ac8f79065606c20ddc1bb0ac506e6010908c836300848684173802a0084880406582e200841ce80151dda3bdc6298c57000601947534171915600b4066839d002a046c753416ba352479c47f957a82370bf4a8f81732a49006616280490632029caeb82d1003103d677d8021838200b401080470206046c00a9137004207040168047020603d43de84b881eb008400a802d1aee12540d8809b02e2011c081803701ea05ac68d81b926661ddc46c82050e5a4d84153904c838300b4010804702060d1424b8171002a06c49b482e50382168c16a92ae838344dcaf096a9209906c600a81b11f0506f610282b31fed06e660192292b1506c60108197802a0cac86d4171802a008486d4163808e040a0a6c02d008e0cac841410b819a05f2010c02125be0532010c015005a03347c1814d0042040cac8931a804300b4066814d036203d4174823b058a00847c28c9302163cf401f81a9070e4b447c6872d0d0610ac2da8196804300b40d88077064200b4066814d0362042c0108f41070e3e8a010c02d058a08ec06680f500961a0c21585b5266e581c763830502e252748d3930f049a008c0108059042e300c0b141b1829a04e625184b511121f6c4ca882d0146194409c86f683370b141748683263210ac2d993370aaa06c41828cff234e07341274197877205ee2da8170817f02fc40b4179802a05e207ac363002a03d20b5c59d227103d6016816b008e040c07a85d321b6193c0a7c8dd08f2211a07ac14f02f600b40b586090d12011cac590db08820564815816d0aa609bc2ad80f482f705ac0bd90db005a011c0818f071bfa0bec11084f882f705ac0a785d32562547c44487db105a05ec1808f0682f700b402381031dda4adc7ed4179805a2f0c7834171892a06d429096392a023e2ca39874109b2495c98f84f682d758b4783802d019a065a0a7c015226e005489d802d029e0334250802d008e133c081414f877e0d8c0a78103005a066c023414f8c4a0d8a0a2c1e112e6500a08dc5a30d9103ce3bc816c805b00b40a2405f8b1a163c291814e805b00b4079811b00bd053e29281d880bf017c1a2414985ba3d7a075cf1f0b2a3c8202fc05f005a03cc00a814f220e013c0a48f7501d6440c989807b05721082075c14f005a03cc00a81491eea03ac588903d00f60e4a075c015084203ac0b4414f805a)))) (q (q (ReplayFast.packedGroup 6 0x12a402082190036008402e8047235e0614063401b801e010400d888d043a03a42548215022a0e4c016401b808203a40dd86570036008402e80310281006e144804101d2019c0dd800f1cae050402380c70d220464037801b029901060dd80e900820084145804d8376030401040418082009c0748067095206ec21d800f009a019410e91d90fce265403a82a1005901d604c821503fa185c24c851b0c92136c08940658282003c03394f30a4e074446483af293d0136074802700ce12a40dd843b001e0134016880b05420872026c00f004e02d413981090439010601380e900ce06ec144804111460082020c027001e02d48ff804d005a04f40b7821c806323ac03384a9008210ec051955f11e600c43ec86c70bb20bbc438829b0aea56242b384bb11be231497087f10e1e087a027c1a50885010e05c83928033016c15695f8801f06ec0b9800f00860064027806524ee00b2032c03d00ba050405187d900ee019415a821c809f003c021805b27c6009a021c0430032003c01e804f00420504059802d002a112c43687c3010606cc4b783af1b4d013e03b80210282009c027801509d202ea027c04f28de1d7410e40438086006400780750042064c041c71d043901d6268852d00ee009c2748157046e2892021c02d0032010c05980208087003c010802709325054271821c803305cc00c8288803712b41a0401980320654016401982e6003c00c801b0a560a2200dc01b00ba050200dc05b004e24941444019801e00640b980e90632016c2548021003605a4037834103b1006e2548691007a10ec02d854f003601d404180430b6a0d040a640838632058c037812480eb12a401e80cf16fa078c0f587e701ca5392021c03d274e01d4264872d116d006e18c8111020d00660c68020801f031c0dd800f0032050446680e880330304007c0190042006c0b9800f008e009a007c0e9008601140a0819f082a003c03384a924f64f1418e81e50fce0a9439f8995105a214c329947707be174c3cb400f8282067c02282cd00860bac9e287e7010620b443382db001e094401684d101de113a00dc01b0282077c074411180ce12a4037824300d1006616e802102e6010c00a8171005a07f49d9818705c20b1418c84910d020ce418480190222009ca35828883c30abc0f042dd9156008216cc965049205da16ad3eb0c750b4e73d91eb15bd0ad61759538824b12b415a83410249073639b873f03c105a60e6810b0d2205a2168c2e9008d0ad617582b483370c64248819a85874ccc0e882fe8577011c0ea42b98d0610ac18c8491058a3b1c1e98cfe8253125404e9501023a191c1374111859a1a0441b82e1067e0ce4241848502220c149d888cf07461d94453840302510ad625685130846526a139c499087e09ca159c4990a421034323826f071e3c42157c7370fad0aae96c94688533120414c42a9890a192432394f508b90a9e92180a48177055c1238a24800b063c0d2820e800312bc17e9357000a000405d42a1a96e1f9ca68429980ae143a149c0490a61043e04e810e817b0c6405e4291891e10da13cc4a72ded094e350825284e314a4ad9426f89be1eba00ec34f003903e635280f88223005c088426d80ae0dba130c37307e10956240874484a71a6434f869b09ca2dda127ce7b23d62c32125c27d27960a020e0c089031a0bcc0e0418d893220dc0a04109831a042200ac01512b9091e00a853e8487005412a423d802a0a6211dc0151219021600a8084847300544d24237802a52fa11ac0151b5108ce00a8cec846300546cf4229802a316a110c0151e35087600a9058843700546b74217802a36da10ac0151b2d084e00a8ede841f0054767420d802a3c72105c0152009081e00a8dba840300546d941fd802a366a0fcc0151a4107ce00a8d4083e3005478a41ed802a36720f2c01522bd078600a916283b7005478b41d9802a45a20eac0151d01073600a91108377005488641b9802a401a0dac015200106c600a8eba832f0054804417d802a33120bcc0151f9505ce00a8ffe82d700548ac4169802a439a0b1c01520bd054600a90a8829b00548ad4149802a36520a2c0151b3104ee00a8fba82730054674412f802a416a092c01520c5046e00a904a823300548ab410b802a4592083c0152159040e00a916c820300546d540fd802a44ca07ac0151e0903ae00a912c81d3005489540e7802a35ca063c0151cf9029e00a8f18812b005462e4089802a3e3a032c5b10a3606d40f681f31c4d00ce00a9153002a00cc8534037858a1f0427a403380660082016c01522a5009e00a90a680430054789401b802a3c4c5e190a6802b05cc00a802d15163e0c09c8065004e006c01b8021025e022404a8003219e302c0b5409580423d9c6f48f6c81130224032c345004e00b400d8065151605f2044c345006e009c074801b004204bc083802d012a2a2c7b54027804e00dc08c80e880eb126403a40278112005400d8037014e437ca018889132a006c01b802721c201bc94290f2814f00dc044801b028a43b204ac021005a47fcaf090cf1fb208a48194089805a00dc0dc40758a4206ea01bc037021600b201bc345003600dc04481030b3a07840168837093203342dc8a5500ea083a044c037068a00b441b849927660b84013804505a6006c01081171cae031c0cb815119b2) (q (ReplayFast.packedGroup 6 0x71a02ec02b122e00541bf804b08a245c2019c02b019a011c00a84970906003c01981ff01b25ad40bf83771e12073c35684fb1fad00ce01580cd008e005424b916f06ee0dac007842d05c608e490c81cb161200cc0ee868f06be1eca019c3e702d9005601580cd008e02b48b7804b08ba00ac48b85ed001e033402385b906d61c1c00a848d00660174961806480bb026c14c40338056033404d868f05b10056015837f06ee0dac066804700d6026c2068f1101b6131c09880c90cca124c0b68779086a0e22007c02b122e012c066804701361254ac5845708d600541b5837706fe00cc3478803086a41542f28ae1001e47cc788843900cd003e1b5802b019a011c1bb84350d1e01743ba85bd001d01761bf837b06ee0dac02e406782da16f40bb83888067005401580330ef2033403280670cca19c40b682092669019e015801506fe125448b809b081a147c28e8b7680cb4da4015405da8ca0cea02dc30f26d100ce019802a802b005401580cd00d6016c5ca800a80b751f401540158096125422b846b2b1600ac066806b002a1de43478803018600ac06680470ef210cc02d838905221574369923a80b700ac06680470ef210cc04d85bd0b0a2ab42409264802b00ac0668047029a016c00a8501042209c402e802b00d61484af080cd008e0054025849508ae11acac5809b02da09743d1811f05c61594ac3817509d90176015806b021e1484af0804b092a562c2e98917013618842af87410e86061c0ba83150d6e08f49568094802b012c24a958b122e033404d82050a3616bc00a91f30aba157c98185c70e861adc02e80d7025a0714178815880bb01ac04d803509da095c131801d154a071202dc14d092a562c015809b00b6146c99985af002a0ac48f9405b8a02053402d802b019a011c0a08415004d016e025849508ae11ac02d802b00d6033400580c9263a05b4171825d0cd61e8c5a88b8917062e1c2b08b8080b700ac03580cd00160a24064931d02da0b8c3358b5280830104b3882128083068c1078189036100de15b80a7255a082a007c389001d00ce066800a80631264a02402b8002022200dc3b101f9004606281fb0b66549c0e1400d803604bc0c481b48003003401680110056003400080b5038200ca00ac6ad0a4a00541c58588802b1494390840c801b0034008c0010041003601584af0726003401881170439003600680310a5a0044274801505c229d2008c497106e00c2006c00d034e009a006c0270e7e16b4015821d006e00342578011006f143425782a106a200244078892806300c40a0802b01c6009a018c141008e00ac42a88d323524d94063401180224e5a007c68902d90006007800102d500ae007816a8053084c1d88220803706840184013811205ac00580130036009c45583b08037033406388ab004200e402e81bb01d206440b994b1070e1f640a68871085604ccb31821d0232216416380788033164c40c945c8027002c0b58013024203a2009c16b0032004c0104019801600b40668467018d004e0168b11043a0d34074400b82d605040058021000606ec0098b69004e00640ac95e105125abc10e4019804e050420a816b1c121b7c41d883f043a20b440c8191242e05cc12383af033e08940e896a4802705040b5802d0026009c0a788548027002c0108141162203a403d81610439002e0a0816b000606ec00580650026009c00d860902320b04470827901d1004e24a8141008e16c4063803926164b843f0872d0f8658e400c400b800606ec0a0816b0512002c0138013005a006c3048689017a1de43a9859f09f9006e02b80c726161f843ee92a924a2451432785d32562564c0b98247099206747ce40138016009c144800303763444116801302da1324063916f0d11002e0b582890956000c0a08047018e4c2c3f087d92552179c3e1887105da4724b6192c70ab2002c2bb84630155004e0a0816b051200e4255850727de028c00993d280332bb410e400f801e019c00c400f8032019400d800f06320c9c0208057003207f4063805b00724c2c3f087d90fba4aa43e191a9234a451401b82890b6232446c1851b0252099c0b9821d0352132426c84d505864de406780ed005600a40e88137059e1dac98f827f05020cbc126403790e246a4063805b095a22945be81d1043a4dfc1d782df002603a43f8857908c5006e0208019013e003c074843d095200dc01680690512066c0a684d7003605cc286888d043901a6007802d095210f4283944f00361f640a69331057205ca01bc2d103fa0b1418c8327006e05cc1c3803f029a05ec99b83cf0439019e0a0874901d1010600c804100ca0064063805b001e0644063802727c605ca020c0190082019696f802c8083009c10a81fd001e415407484a900ce041410e804106920594279817328a6118a020c521004e003c05a8289124a05cc27081d68033010400c852d001e008404c84972c5a050402380c700b624a4144819307060a6410e83c1010d010600c8021001e125c04c80270a5a02d4020814105d60a6439f8415150a1f8c5554041ac5a003a00cc041001e0084016962d178602cc0a080c70512016c25680690032105c08c806f0299010600781fd042a009c010802d01324154159821d021212a40744031831e04ea00dc7f10e6a542a007c00f01c206ec0a2814901d2) (ReplayFast.packedGroup 6 0x254114807583ee148c246807480234fec03c80c70a461234288806729ba009400b8083002208c40f680eb11aa01d40f240838a4612344468139023608cc46a807502c500469fd80c70072537402c88d70fba494400882ad259500469fd80c70072235c3f092a90a461234288806729ba009400b801103fa085403ac5e108ba1164a7a80750ba101fe2d994ca8023019c9fd82351f5604042e9938b0022040a03ec03926161f843ee92c124a20c8c94d807c80f352d400181bb1e9a16c428d94dd00e207ec24a93531ff61a7c9d2855c80eb180c23a406994ce0534010802d0e6a4b72033d4b5000606ea032c39b04f9017e39a814c80bb0fd408f4047928a100446d40418082011a02dc2bb0082075200ac3b30029013e03b8156809710140bb4041819a00aa019c4150fa201fa007c09d001d00c61559384801f09bc24a86470239002e063802b019a003c018800b000a00ac54581bb03fa138402484e701360334136826f08a60964171824a806300ac066800504322a2c0dd800b0062154c24c84e70136135428b400f806600ac04d806b000a003c01b902b23f203dc07f8268806f008401681672c0900ce10c80370066073c01580cd121100de024802b09ce01ac0668005043200dc54581c90376517c8fc80fb0002057c13b85b926d20f4442e8f0904c25124164813d0785003e007802a806f00ac815800e8067068c0d381f0803f0b8441b832d057a12643418471039a1d2c5c7401d893202c200ac8550a1a44c2002c02b000a003e54581ba800b00ac066804700d6026c025800f000a40ac56f91f9263a098c1358035011a05d407881c8800b00148b78118800b008402580050ba600048b78015001e00ac48b80cd008e007417181af00b6007c34c86a303f207cc14a874d0e7e10545c3401f82b65b8c1c0827b04fa23a41ac85cd03cd0076007802c800b003c01580cd008e00140a881f10c9e23749af931a800b0084002802b019a011c02782fa800b00040028067005603348b7868f0066005448b806b01360f4400e8501285209c401b96e3099a007a01bc5ed08a20c0a00fc2712dc650a48b7804b006a43640e982570702007c47486fd1e2210342288282803f00dc324840d08a2007a01bd31f003f0b8c5af401daa9e00aa002c02b000245bc00a800f122e012c066804700d6026c00e877902da5af43b280052ab60194849829f2dc6117435890d926a603e424181bd01bd0016000801d005603343bc816d0eca01acb5e803322de0054007804b008e121424686470c9211742f680370b26017c0208395005601ac00096bd001e245c0668047000a111c065812d01ae506400f81d1012a24f4119400580560334023806b026e022c06280c31d5207440fc8095000a0a9a020c02b019a1de40b6804700d601040458d792caa182c03c4041805603343bc816d0eca026c02082990f61010601580cd008e102c03480cb025a50640de81d104ca017411588170fb62024052804080d301ac025809b04be023202fc02b019a00548b78001003a1de40b6804b090a11742f6806b2d7a245c37491ef012d00de242806b2d7a245c04d855511b601d402f96e30cf60c34122809723de01e200ec033005600048b7800f019a011c04d85bf003a05b418f8be30bda11448f5825505b221141b486490509007601580cd008e003c01985bf000245bc00a8917009601ac04d96bd0aaa5b8c03484850c9211741278b7700ea00dc01a84ed04ae007403c914d0ce2236a03cc1c704ca0ada01bc02b019a011c06b80dd038e099401b40758c8e123433681d3025a1622034c02b019a011c00780330b7e00042aa8917002a01acb5e96e30096026c034807504b238aa03ac04b0056026c48b8001006601a422e8483019a011c00785bf0aaa005403596bd2dc645bc03a869f26a606f403c81d305262daa03cc69f09ee0d7406f4075a2de1c045b584cd03a501a62f685e508a20a32032c779066a05b2019c04b08ae121422d802b000245bc00a8917019a011c03580330d1e01940338069019219dc33e8501076a1d841088271263d01a6000802b019a011c00a806700d6245c007944925ee008400982fa80cf00ac066804703f20254327919f2c09019601580cd22de1a3c025845b0bca115c24284830002011c48b806b01361bb414b822324a619a43338093019604b41ba8d79019204dc76e80d51086074498f85890b261e8c39583af00ba00141538227017e083a02ec213127a40a2019c06b0066179448b804b0136556c84982492dc6024c5ee81432322088c6bc80c901ae210c3b5931e802706ac04240018002004a020d5c5041d00ce02586330d9a47bc04940158002004c00a802fa91600aa00fc4510a224c7a00ac02b024e007c01580cd008e005424b848522de0dec1b5800f009601ac4748707238e572434f869b0d3a17b43bc845b02da2304384879b09f619f4017813503fe071c3ab8261161100be035812b0185007e00a8497001e00ac02580cd008e01ac04d85b9005e00d4281801f01a6087402081c7004e04f42e58288805f003c01580cd008e00542dc8033092e45bc1bd804b005e096402e845b1182049c0338065004e04f412d8a7680cf0ddc015806b019a04c427d80c90d5a19ac079877280cb00ac066804700d604d4013802d023207fc002875f088e))) (q (ReplayFast.packedGroup 6 0x104013800b0072028c3f087c3000606ec46a8053042a07f401681191a2217ac0a682a9002a19fc0179393012e0b9403f82cb08260b6a020c05f000601040638011000206ec02e80151836046446a802080bf0274008843d005a0a2402f84a508c1027e0209321018d027603380410321019e00181ba8097019c025409b80ce0aca037c0670531005600a806e805704cc0154099802a05b204bc4870055024e0338c02811b019c3ef408b84da00aa044c0150c61021e288802a810b019c1114083917600aa03fd4490055000e0158015000501f69e0802a80f3594c0154075962200aa039d537005501c6033848880d7019c8f94069818a00aa032c06704bd018e00a868e80bb00540a04059802a1a2202bc0150865013600a82d6808f01ac015403580ce00d2021c0c3005500f68f6802a806307bc015402983ea00aa00ec50d0039008e35586492125006e015926f03a24c94061909d018e0164172807c802b008c00a80110511005600d821d0056005406081bb0632124406680c70072000401381fd031602843f087d90f86469417c80430059008e000802b0046144c00a91d303a24bd2011c01b0439007e02b8064802b00849d981871156006c00a802b2c5a0c6424880cd003e000200ac233002a08c200ec73f0766104446e88b10ca614e42a2401b80560334063801d003600a4031803d0046029c03a820d0bb60aba014c087003700ac041802b003a01d418c8491019a00c40c8801b008e02540148206808f0be40154029805600c4066819100520e1c0bc402980560334018849500ae011c032401b8056007400d8028808f00ac066802300620644389807508a601c42de8157048e01345774031806200ac03a8593008e0c7a018c0750b7e01d40e69044803b0b8401593b3036e033406391f9037600f403a801d0e96008c0e680310bb601745ab81e100d20abc0cb406989a22e42018c02b00ea008c588801d23f24ecc0db81870376040c0f2810704161344018405d839a2e7a026c59f0511006e015828f013e033406380692992006a011c02b00460c6424882e70001008e000802b004617f406680c7009a50dc01380e902e65324010404d805601cc340830b00ea008c2908071009a017440085bd07120532039c02b0d020c2c03a80230a4201c4026805d0cf21924365874680bb217c1898072809b00ac038830b0d02008c2fe8075019a0174026807f00f2121424a86791e1a06ec42f8629286e0ccc1238af080f300ac185868100ba013403f8071068e008c03a80850c42186c1b393eb023e022202ec07502990136038802300ba013408e864915f600ac340830b00ea01c402e8023009a047432482850cf61814290831909220d1c03c807304062bd405b83a30b7a02260158067286e17f429083190922033496781bb0666091c23781ad15d1013601580230bfa1254026408580ea16f202ec68100ea16f402e4073ad2200aa02ec84500ba1e2c3c38bce80bb2f443c68bfa804701c4000802b004601cc03a831f0b760c64248830b0d020d1c03c829d00ba19ec33c8605090a02141b383990e96047c5384085805601d418c849115ea0e041fa969503010176033807507f605dc24d82a30055008e015806700e601d418c849100020c2c3408347254e0af4062807911760a74011874b016e017442f81770152060a02ec31f0b7619e4242805d14e101ce044802b00e60c642488001061601e404240898d020002042d1d30406048a03fc02b019a0eac0398319092201e40ae407580560c64248808900021a0c185834700f2021403885b9019a4a9c8e980c51ca601fc1018075057e2f6c1d484750ec21ee4587939b0232182c1ab40898112000200dc01b005502260158089019a0c64248868306160d1c17c4089805617f40264087818206ea042c02b010707bc8e9800080ff239c015407980560dac1bb81ff110901d60158af5110901ce01580e7024215f41004047840a42741858046802f00ac0388003037601cc24a8017128901ce01580110a4e06f4102909d061e522c4a293530d5a3c22038c02b000208148e94069805605e41d881b880cf026c0154025a906194200bc11f04060ff484e4011805600049fd81fb29ba005c03880670022125c0328ffb00fe0854008807900ce306c9fd94dd002e125c03282771d0638bc0388ffb2c9207ec04d802509e22e4c952828d0db21b74a0d40258022019c9b3823f0482537403893fb002e125c0328ffb00f2306c13b95272c9202bc012802303f63a0c034932908e617ac16a83ad0ce60d6c0a94069892e0b4c23a845904ea09ac1d64065a9b22072008c079002201940349527037d0196a6e807103f64e7c9aa807e80234fec03c80670022031c241968f225e2234a6e807100ca549c2f58425059608a401c808480cb019c00894b527f6031c241968f225e1214a6e807100e6009400b80230d1e121c03a8381028e0d6408682e308aa0192008c09b00221034323968f27f6144403394dd002e020c0448229010d02269fd94dd002e01e4033851100225a3c04d840d0c8e020c89780c7111a00e404280878bd60aa2042c13903da085c0cc917e8107031c23a845729ea01d624882290436235411a40118a46144403394dd004a005ca5a93fb002212440f9807480234fec291851100ce537401280170022) (q (ReplayFast.packedGroup 5 0x154937821c8017046404780e88013000c0104007800a00b40018735000e01bc688809f00bd001e001802f000e0024109803f002645fa004c73500ba06842d2800b083604fc012822e800f1cd400180070b2e141c6ff865111a6513c07a40078022016c0ed803b25c100160338005000208540fe808d00ee022a002c04700ce003400f80710072002424a805d00b6001422e84df001e018c02c85b5005601a4021803d011200a4332806b0a9a152c00b806d000e57fa00bc09500a6006c119400f80721254002845d09be1364008800d00b600bc00f8071001202643bc800100f2010c01e804b03a200a401180df010a00d433a85cf1e22025c04a80e7046606a421e84a527790016007849508a60012007c00d092a115c22c807b00fe1364007826b1719003e01c8049005e007c031802b01be0192006c06700e60bda004c0451b59001e041842900f9000e00181bb000e00245b480268013001c0138075092e1fdc0c3802d003a0872003c00b000606ec02b800100aa00ec0488779092e01440048099002a001c00680170082042c007845d0bda017420a96ad0662079404d8162801f002c26481e902c6003cb5681e4802f002c02e8415064a20f49288080801b002c02e810101ce010403080328013000c10c81bb001600bc0278611008200241bf836d06fa02740268a1a801300bc10c800b0c2201040508497010e1d9400b80090d62148c00c807724c63454143800c8033148c0058adf01261304006c081001a16242c880190fa5002601782190016184402e80410142021c01d8b770992024c00680d1001200ca050c37306ca0dc4003809d009a2b9a027c119002e000c10c81bb092e002c01794d90cfe013c204800d03922b92048c0910015015e02e84150432015c0058219005e013c0488a2080ef01dc23a409d80ee0552026c077009901fe03f80c680f701ec063407388d6031a024c14b018d011602280c6808f0124063401f808e031a002c005003d004e2968012805701cc0154097805e08f2006c02f001902460178236811f235402e407f808e023a03dc0470121016e008805a80df00bc0d8405f805e05e202ac02f02e5014e017817c80830ab402e402f805e03a201cc00b004d00be02e80010082009c033802f092e015402f800b00ee11d422b84dd1f5600e42f28053005a04f42c3405f8072019c0178001092e010401394d915ba01bc26e841500a600542dc831f00ae07345e4405380ce00bc24b807b04a600e4020843f010e08ec02986b704620074119405383da0e4c09c402f805e008201cc03900cd00be033802f00730104013800b00ee0642017c00100ba) (ReplayFast.packedGroup 1 0x18005006e002400380270022002c00080150299002e013800b003e016c02181d10062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37581 : (runProg 6 (evenMask 217) (s37581,get4 s37581 0) p37581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h54 h56 h72 h82 h85 h94 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u54 (R u30 (R u21 Z1104 21) 30) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7266 u104 104),(R u1 Z3 1)⟩,⟨Z763,Z4684,Z763,Z763⟩,⟨(R u91 Z1592 91),Z5874,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2619,(R (R Z6724 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3666,Z7428,(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z934 82),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1890 101),Z6106,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2892,(R Z6858 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z499,Z3862,(R (R (R Z7734 u44 44) u99 99) u108 108),Z499⟩,⟨Z1173,Z5082,Z1173,Z1173⟩,⟨(R (R Z2221 u99 99) u108 108),Z6276,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R Z3099 u108 108),Z6997,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z668,Z4154,Z7835,Z668⟩,⟨(R u91 Z1393 91),(R Z5455 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R Z6582 u99 99),Z2414,Z2414⟩,⟨Z3270,(R (R Z7137 u99 99) u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3509,Z7295,(R u65 Z24 65)⟩,⟨Z793,(R (R Z4740 u8 8) u72 72),Z793,Z793⟩,⟨Z1641,Z5990,Z1641,Z1641⟩,⟨Z2676,Z6746,Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3722,(R Z7457 u99 99),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z982 91),(R (R Z4848 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z6145,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z6885,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z534,(R (R Z3978 u8 8) u72 72),Z7755,Z534⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5146,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2311 101),(R Z6320 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3142 121),(R (R Z7017 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z684,Z4304,Z684,Z684⟩,⟨(R u91 Z1425 91),(R Z5501 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R Z6609 u104 104),Z2449,Z2449⟩,⟨Z3303,(R (R Z7156 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R (R Z7355 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z819,(R (R (R Z4764 u8 8) u56 56) u72 72),Z819,Z819⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6034,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2697,Z6774,Z2697,Z2697⟩⟩,⟨⟨(R Z347 u72 72),Z3780,Z7477,(R Z347 u72 72)⟩,⟨Z1025,(R (R Z4876 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u121 Z2093 121),(R Z6200 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z6913,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z577,(R (R (R Z4011 u8 8) u36 36) u72 72),(R Z7783 u99 99),Z577⟩,⟨Z1254,Z5184,Z1254,Z1254⟩,⟨(R Z2351 u38 38),(R Z6464 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3187,(R (R Z7046 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z712,Z4508,Z712,Z712⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5712 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u57 Z2490 57),(R (R Z6633 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3322,Z7184,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7375 u104 104),(R u1 Z92 1)⟩,⟨(R u82 Z914 82),(R (R Z4786 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1786 u36 36),(R (R Z6074 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2833,Z6825,Z2833,Z2833⟩⟩,⟨⟨Z459,Z3820,(R Z7658 u99 99),Z459⟩,⟨(R u82 Z1133 82),(R Z4906 u22 22),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2161,Z6254,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6939 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,(R (R Z4042 u8 8) u72 72),(R Z7806 u104 104),Z618⟩,⟨(R u27 Z1368 27),(R Z5376 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2378,Z6545,Z2378,Z2378⟩,⟨Z3239,Z7077,Z3239,Z3239⟩⟩,⟨⟨Z733,(R Z4584 u36 36),Z733,Z733⟩,⟨(R u27 Z1554 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2570,Z6658,Z2570,Z2570⟩,⟨Z3378,Z7233,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R Z7271 u104 104),(R u1 Z9 1)⟩,⟨Z768,(R Z4710 u56 56),Z768,Z768⟩,⟨Z1603,Z5954,Z1603,Z1603⟩,⟨Z2642,Z6729,Z2642,Z2642⟩⟩,⟨⟨Z182,Z3690,(R Z7444 u99 99),Z182⟩,⟨(R u27 Z945 27),(R (R Z4827 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6123,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2908 u104 104) u118 118),(R (R Z6863 u44 44) u108 108),(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨Z507,Z3868,(R Z7739 u99 99),Z507⟩,⟨Z1183,(R Z5089 u22 22),Z1183,Z1183⟩,⟨(R u37 Z2281 37),Z6288,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3103 u108 108),(R Z7003 u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z672,Z4172,Z7845,Z672⟩,⟨(R u27 Z1397 27),(R Z5463 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),(R Z6594 u99 99),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3277,(R Z7141 u99 99),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3515,(R (R Z7300 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z800,(R (R (R Z4747 u8 8) u56 56) u72 72),Z800,Z800⟩,⟨Z1651,(R (R Z6002 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2681,Z6754,Z2681,Z2681⟩⟩,⟨⟨Z293,Z3742,(R Z7462 u104 104),Z293⟩,⟨Z1006,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1971 37),Z6150,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),(R Z6893 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3986 u8 8) u72 72),Z7762,(R u91 Z548 91)⟩,⟨Z1231,(R (R Z5153 u36 36) u56 56),Z1231,Z1231⟩,⟨(R u101 Z2320 101),Z6325,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),Z7022,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4416,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1429 91),Z5601,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2456 u44 44),(R Z6614 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3308,Z7161,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3572,Z7360,(R u82 (R u65 Z64 65) 82)⟩,⟨Z826,(R (R (R Z4769 u8 8) u22 22) u72 72),Z826,Z826⟩,⟨(R (R Z1733 u36 36) u38 38),Z6044,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),(R Z6784 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z352 u103 103),Z3789,Z7482,(R Z352 u103 103)⟩,⟨(R u82 Z1029 82),(R (R Z4887 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2117,(R (R Z6206 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2956 57),Z6920,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z593,(R (R Z4018 u8 8) u72 72),(R Z7789 u99 99),Z593⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5190,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2356,Z6470,Z2356,Z2356⟩,⟨(R Z3207 u94 94),Z7051,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4528,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1506 30),Z5736,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2523 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3339,(R Z7193 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R (R Z7379 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u82 Z921 82),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨Z2839,(R (R Z6841 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z478,Z3830,(R Z7665 u104 104),Z478⟩,⟨(R u21 Z1150 21),(R Z4981 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2165 u108 108),(R Z6262 u104 104),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6944,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z634,Z4054,(R Z7811 u104 104),Z634⟩,⟨(R u91 Z1380 91),Z5401,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3247,(R Z7109 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z749,Z4614,Z749,Z749⟩,⟨(R u27 Z1564 27),(R Z5848 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2582 82),Z6674,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3385,(R Z7249 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,(R (R Z7277 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z773,(R Z4720 u56 56),Z773,Z773⟩,⟨(R u30 Z1617 30),Z5962,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2647,Z6733,Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3696,Z7448,(R Z190 u72 72)⟩,⟨(R u91 Z964 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R Z6135 u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2914 57),Z6869,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z511,Z3883,(R Z7743 u104 104),Z511⟩,⟨(R Z1195 u85 85),(R (R Z5098 u22 22) u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2290 37),Z6310,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),(R Z7008 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z676,Z4184,Z676,Z676⟩,⟨(R u27 Z1401 27),(R Z5479 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2434 u103 103),(R Z6599 u99 99),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3288 u56 56),(R Z7146 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7306,(R u65 Z32 65)⟩,⟨Z804,(R (R Z4754 u8 8) u72 72),Z804,Z804⟩,⟨(R Z1655 u94 94),Z6008,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2687,Z6758,Z2687,Z2687⟩⟩,⟨⟨(R Z297 u72 72),Z3749,(R Z7467 u104 104),(R Z297 u72 72)⟩,⟨(R Z1012 u18 18),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6169,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z6897,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7772 u99 99) u104 104),(R u91 Z557 91)⟩,⟨Z1240,Z5165,Z1240,Z1240⟩,⟨Z2332,Z6334,Z2332,Z2332⟩,⟨(R u54 (R u30 Z3167 30) 54),Z7027,(R u54 (R u30 Z3167 30) 54),(R u54 (R u30 Z3167 30) 54)⟩⟩,⟨⟨Z698,(R Z4456 u56 56),Z698,Z698⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5636,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2465,(R Z6623 u104 104),Z2465,Z2465⟩,⟨Z3312,Z7169,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7365 u99 99),(R u65 Z68 65)⟩,⟨Z830,(R (R Z4775 u8 8) u72 72),Z830,Z830⟩,⟨Z1750,Z6064,Z1750,Z1750⟩,⟨(R (R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54) u56 56),Z6788,(R (R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54) u56 56),(R (R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨Z429,Z3795,(R (R Z7645 u44 44) u108 108),Z429⟩,⟨Z1033,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1033,Z1033⟩,⟨Z2135,Z6211,Z2135,Z2135⟩,⟨(R u121 Z2976 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z605,(R (R Z4026 u8 8) u72 72),(R Z7796 u99 99),Z605⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5211 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,Z6476,Z2367,Z2367⟩,⟨Z3211,(R (R Z7061 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨(R u30 Z1513 30),(R Z5748 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2537,(R (R Z6649 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3353,Z7197,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7384,(R u65 Z125 65)⟩,⟨(R u82 Z925 82),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6086,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2847,(R (R Z6848 u99 99) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z486,Z3839,(R (R Z7671 u44 44) u108 108),Z486⟩,⟨Z1156,(R (R Z5017 u36 36) u56 56),Z1156,Z1156⟩,⟨(R Z2169 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z3052,Z6976,Z3052,Z3052⟩⟩,⟨⟨(R Z643 u5 5),Z4116,(R (R Z7818 u44 44) u108 108),(R Z643 u5 5)⟩,⟨(R u91 Z1384 91),Z5415,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R (R Z6571 u99 99) u104 104),Z2388,Z2388⟩,⟨Z3259,Z7114,Z3259,Z3259⟩⟩,⟨⟨Z753,Z4652,Z753,Z753⟩,⟨(R u27 Z1571 27),Z5852,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z6700,Z2594,Z2594⟩,⟨Z3410,(R (R Z7257 u99 99) u104 104),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z7282,(R u65 Z20 65)⟩,⟨Z777,(R (R Z4734 u8 8) u72 72),Z777,Z777⟩,⟨(R u30 Z1622 30),Z5971,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2662,(R (R Z6741 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3716,(R (R Z7453 u99 99) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z973 91),(R (R Z4844 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1940 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2930 121),Z6876,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z524 27),Z3890,(R (R Z7748 u44 44) u108 108),(R u27 Z524 27)⟩,⟨Z1201,Z5136,Z1201,Z1201⟩,⟨Z2299,(R Z6316 u99 99),Z2299,Z2299⟩,⟨(R u121 Z3132 121),(R Z7012 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z680,Z4248,Z680,Z680⟩,⟨(R u91 Z1421 91),(R Z5493 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2439,Z2439⟩,⟨Z3294,(R Z7151 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7337,(R u1 Z36 1)⟩,⟨Z810,(R (R Z4759 u8 8) u72 72),Z810,Z810⟩,⟨Z1659,Z6022,Z1659,Z1659⟩,⟨Z2692,(R Z6770 u99 99),Z2692,Z2692⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3762,(R (R Z7472 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1018 82),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6186,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2946,(R Z6908 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z566,(R (R Z4002 u8 8) u72 72),(R (R (R Z7777 u44 44) u99 99) u108 108),Z566⟩,⟨(R Z1250 u72 72),Z5177,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2341,Z6454,Z2341,Z2341⟩,⟨(R u30 Z3174 30),Z7041,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z704,Z4472,Z704,Z704⟩,⟨(R u21 Z1467 21),(R Z5667 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6627 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3316,(R Z7179 u99 99),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3604,(R (R (R Z7370 u44 44) u104 104) u108 108),Z88⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4781 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1761,(R Z6068 u99 99),Z1761,Z1761⟩,⟨Z2824,Z6819,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R (R Z7652 u99 99) u104 104),(R u65 Z443 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2148,Z6218,Z2148,Z2148⟩,⟨(R u121 Z2980 121),Z6930,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1347 82),(R (R Z5273 u36 36) u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2373,(R Z6538 u104 104),Z2373,Z2373⟩,⟨Z3233,Z7070,Z3233,Z3233⟩⟩,⟨⟨Z728,(R Z4568 u36 36),Z728,Z728⟩,⟨(R u30 (R Z1522 u22 22) 30),(R (R Z5775 u36 36) u56 56),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u54 Z2547 54),Z6654,(R u54 Z2547 54),(R u54 Z2547 54)⟩,⟨Z3372,Z7228,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z155,Z3651,Z7390,Z155⟩,⟨(R u82 Z930 82),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1878 37),Z6101,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2856 u103 103),(R Z6854 u99 99),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z495,Z3858,Z7676,Z495⟩,⟨(R u21 Z1162 21),Z5065,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨(R Z3076 u44 44),(R Z6993 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z648,Z4136,(R (R Z7825 u44 44) u108 108),Z648⟩,⟨(R u91 Z1389 91),(R Z5432 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,(R Z6577 u99 99),Z2395,Z2395⟩,⟨Z3264,(R (R Z7130 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z758,Z4664,Z758,Z758⟩,⟨(R u91 Z1585 91),(R Z5865 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,Z6719,Z2606,Z2606⟩,⟨Z3417,(R Z7261 u99 99),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7267 u104 104),(R u1 Z5 1)⟩,⟨Z764,Z4688,Z764,Z764⟩,⟨(R u91 Z1596 91),Z5883,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,Z6725,Z2621,Z2621⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3668,Z7429,(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z935 82),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1891 101),Z6110,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2894,(R Z6859 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z501,Z3863,(R Z7735 u99 99),Z501⟩,⟨Z1180,Z5083,Z1180,Z1180⟩,⟨(R Z2222 u99 99),Z6278,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3100,Z7000,Z3100,Z3100⟩⟩,⟨⟨Z669,Z4156,Z7836,Z669⟩,⟨Z1394,(R Z5456 u22 22),Z1394,Z1394⟩,⟨Z2415,(R Z6584 u99 99),Z2415,Z2415⟩,⟨Z3271,(R (R (R Z7138 u44 44) u99 99) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3510,Z7297,(R u65 Z25 65)⟩,⟨Z796,(R (R (R Z4741 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1642,(R Z5994 u99 99),Z1642,Z1642⟩,⟨Z2677,Z6747,Z2677,Z2677⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3724,(R Z7459 u99 99),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z985,(R (R (R Z4849 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R u37 Z1962 37),Z6146,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z6889,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3980 u8 8) u72 72),Z7757,(R u91 Z541 91)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5148 u36 36),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2313 101),(R (R Z6321 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R (R Z7018 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4308,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1426 91),Z5521,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R Z6610 u104 104),Z2450,Z2450⟩,⟨Z3304,(R (R Z7157 u44 44) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,Z7356,(R u1 Z44 1)⟩,⟨Z822,(R (R Z4765 u8 8) u72 72),Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6037,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2698,Z6775,Z2698,Z2698⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3784,Z7478,(R (R Z348 u72 72) u103 103)⟩,⟨(R u82 Z1026 82),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u121 Z2096 121),(R Z6202 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),Z6915,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z582,(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z7785 u99 99),Z582⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5187 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2353 u38 38),(R (R Z6466 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,Z7047,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4512,Z715,Z715⟩,⟨(R u30 Z1501 30),Z5730,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u57 Z2497 57),(R (R Z6634 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3326,Z7186,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R Z7376 u104 104),(R u1 Z99 1)⟩,⟨(R u82 Z916 82),(R (R Z4787 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1787 u36 36),(R (R Z6075 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2834,Z6827,Z2834,Z2834⟩⟩,⟨⟨Z463,Z3821,(R (R (R Z7660 u44 44) u104 104) u108 108),Z463⟩,⟨(R (R (R Z1145 u85 85) u94 94) u118 118),Z4910,(R (R (R Z1145 u85 85) u94 94) u118 118),(R (R (R Z1145 u85 85) u94 94) u118 118)⟩,⟨Z2162,Z6256,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6940,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,(R (R Z4044 u8 8) u72 72),(R Z7807 u104 104),Z621⟩,⟨(R u27 Z1377 27),(R Z5377 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z6546,Z2379,Z2379⟩,⟨Z3240,Z7078,Z3240,Z3240⟩⟩,⟨⟨Z739,Z4594,Z739,Z739⟩,⟨(R u27 Z1558 27),(R Z5839 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2571 82),Z6659,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3380,Z7234,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R (R Z7272 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z770,(R Z4712 u56 56),Z770,Z770⟩,⟨Z1606,Z5955,Z1606,Z1606⟩,⟨(R Z2644 u99 99),Z6730,(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨Z187,Z3691,(R Z7445 u104 104),Z187⟩,⟨(R u27 Z947 27),(R (R Z4831 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1899 101),Z6130,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2909 u104 104) u118 118),(R (R Z6864 u44 44) u108 108),(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩⟩,⟨⟨Z508,Z3875,(R Z7740 u99 99),Z508⟩,⟨Z1184,(R Z5090 u22 22),Z1184,Z1184⟩,⟨(R u37 Z2284 37),Z6290,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3105,(R Z7004 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z673,Z4178,Z7851,Z673⟩,⟨(R u27 Z1398 27),(R (R Z5468 u22 22) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u103 103),(R Z6595 u99 99),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3280,(R Z7143 u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z7301,(R u65 Z29 65)⟩,⟨(R Z801 u8 8),(R (R Z4751 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1652,Z6005,Z1652,Z1652⟩,⟨Z2684,(R Z6755 u99 99),Z2684,Z2684⟩⟩,⟨⟨(R Z294 u72 72),Z3743,(R Z7463 u104 104),(R Z294 u72 72)⟩,⟨Z1007,(R (R Z4857 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u37 Z1972 37),Z6154,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3988 u8 8) u72 72),(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R u91 Z550 91)⟩,⟨Z1232,(R Z5154 u36 36),Z1232,Z1232⟩,⟨(R u101 Z2322 101),Z6327,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,Z7023,Z3155,Z3155⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u91 Z1430 91),(R Z5604 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2458 u44 44),(R Z6616 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3309,Z7162,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7362 u99 99) u104 104),(R u65 Z65 65)⟩,⟨(R Z827 u72 72),(R (R Z4772 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6054,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2748 u85 85) u118 118),(R Z6785 u104 104),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z406,Z3791,Z7484,Z406⟩,⟨(R u82 Z1030 82),(R (R Z4888 u8 8) u72 72),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2122,(R (R Z6207 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2973 121),Z6922,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z596,(R (R Z4020 u8 8) u72 72),(R Z7790 u99 99),Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5191,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2361,Z6471,Z2361,Z2361⟩,⟨(R (R Z3208 u94 94) u118 118),Z7058,(R (R Z3208 u94 94) u118 118),(R (R Z3208 u94 94) u118 118)⟩⟩,⟨⟨(R Z721 u94 94),Z4536,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1507 30),Z5737,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2525 121),(R (R Z6645 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3341,(R Z7194 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R (R Z7381 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u82 Z922 82),(R (R Z4797 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨Z2841,Z6842,Z2841,Z2841⟩⟩,⟨⟨Z480,Z3833,(R (R Z7667 u44 44) u108 108),Z480⟩,⟨(R u21 Z1151 21),(R Z4992 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2166 u108 108),(R Z6263 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6972,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4078,(R Z7813 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1381 91),(R Z5404 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2383,Z6562,Z2383,Z2383⟩,⟨Z3251,(R (R Z7111 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨Z750,Z4616,Z750,Z750⟩,⟨(R u27 Z1565 27),(R Z5849 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2583 82),Z6682,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3386,(R (R Z7250 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,Z7278,(R u1 Z17 1)⟩,⟨Z774,Z4724,Z774,Z774⟩,⟨(R u30 Z1618 30),Z5963,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2649,Z6736,Z2649,Z2649⟩⟩,⟨⟨Z191,Z3707,Z7449,Z191⟩,⟨(R u91 Z967 91),(R (R Z4840 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6136 u99 99),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2917 57),Z6870,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,Z3884,(R Z7744 u104 104),Z512⟩,⟨(R Z1196 u85 85),(R Z5099 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2291 37),Z6311,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4188,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1402 27),(R Z5481 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R Z6600 u99 99),Z2435,Z2435⟩,⟨Z3291,(R Z7147 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,Z7333,(R u65 Z33 65)⟩,⟨Z806,(R (R Z4756 u8 8) u72 72),Z806,Z806⟩,⟨(R Z1656 u94 94),Z6010,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2688,Z6759,Z2688,Z2688⟩⟩,⟨⟨Z298,Z3756,(R (R Z7468 u44 44) u108 108),Z298⟩,⟨(R Z1013 u18 18),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6170,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3994 u8 8) u72 72),(R (R Z7774 u99 99) u104 104),(R u91 Z558 91)⟩,⟨Z1242,(R Z5168 u56 56),Z1242,Z1242⟩,⟨Z2335,Z6341,Z2335,Z2335⟩,⟨(R u54 Z3169 54),Z7030,(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨Z699,Z4460,Z699,Z699⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5648 u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2471,(R Z6624 u104 104),Z2471,Z2471⟩,⟨Z3313,Z7173,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3599,(R Z7366 u99 99),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4776 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1752,(R Z6065 u99 99),Z1752,Z1752⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z6789,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,Z7646,(R u65 Z434 65)⟩,⟨Z1034,(R (R Z4896 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2137,Z6212,Z2137,Z2137⟩,⟨(R u121 Z2977 121),Z6926,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z608,(R (R Z4028 u8 8) u72 72),(R (R (R Z7797 u44 44) u104 104) u108 108),Z608⟩,⟨Z1307,(R Z5214 u22 22),Z1307,Z1307⟩,⟨Z2368,Z6478,Z2368,Z2368⟩,⟨Z3219,Z7062,Z3219,Z3219⟩⟩,⟨⟨Z725,Z4548,Z725,Z725⟩,⟨(R u30 Z1516 30),(R Z5749 u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2541,(R (R Z6650 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3355,Z7198,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z7386,(R u65 Z126 65)⟩,⟨(R u82 Z926 82),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6088,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2850,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z488,Z3840,(R (R Z7672 u44 44) u108 108),Z488⟩,⟨Z1158,(R Z5019 u36 36),Z1158,Z1158⟩,⟨Z2170,(R (R Z6267 u44 44) u108 108),Z2170,Z2170⟩,⟨(R Z3073 u44 44),Z6977,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z644 u5 5),Z4124,(R (R Z7819 u44 44) u108 108),(R Z644 u5 5)⟩,⟨(R u91 Z1385 91),Z5417,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R (R Z6572 u99 99) u104 104),Z2389,Z2389⟩,⟨Z3260,Z7116,Z3260,Z3260⟩⟩,⟨⟨Z754,Z4656,Z754,Z754⟩,⟨(R u27 Z1572 27),(R Z5853 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2597,Z6713,Z2597,Z2597⟩,⟨Z3412,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3473,Z7285,(R u65 Z21 65)⟩,⟨Z783,(R (R Z4735 u8 8) u72 72),Z783,Z783⟩,⟨Z1626,Z5972,Z1626,Z1626⟩,⟨(R (R Z2670 u36 36) u56 56),Z6742,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3718,(R (R (R Z7454 u44 44) u99 99) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z977 91),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z6142 u44 44) u108 108),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u121 Z2931 121),Z6879,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z528 27),Z3891,(R (R Z7752 u44 44) u108 108),(R u27 Z528 27)⟩,⟨Z1206,Z5140,Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R Z6317 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3136 121),(R Z7014 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4272,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1422 91),(R Z5494 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2443,Z2443⟩,⟨Z3295,(R (R Z7152 u44 44) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7338,(R u1 Z37 1)⟩,⟨Z813,(R (R Z4761 u8 8) u72 72),Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6030,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2693,(R Z6771 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3763,(R (R Z7473 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u82 Z1019 82),(R (R Z4869 u8 8) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u57 Z2067 57),Z6188,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R Z6909 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z567,(R (R Z4004 u8 8) u72 72),(R (R (R Z7780 u44 44) u99 99) u108 108),Z567⟩,⟨(R Z1251 u72 72),Z5178,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2342,(R Z6458 u99 99),Z2342,Z2342⟩,⟨(R u54 Z3175 54),Z7043,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5668 u36 36) u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2485 u104 104),(R Z6628 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3317,(R Z7180 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7371 u104 104),(R u1 Z89 1)⟩,⟨(R u82 Z910 82),(R (R Z4782 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1762,(R Z6070 u104 104),Z1762,Z1762⟩,⟨(R (R Z2827 u53 53) u56 56),(R (R Z6822 u44 44) u108 108),(R (R Z2827 u53 53) u56 56),(R (R Z2827 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R (R (R Z7653 u44 44) u99 99) u108 108),(R u65 Z447 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R Z4901 u8 8) u72 72),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z2150,Z6226,Z2150,Z2150⟩,⟨(R u121 Z2981 121),Z6934,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z615 u108 108)⟩,⟨(R u82 Z1348 82),(R Z5303 u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2374,(R Z6540 u104 104),Z2374,Z2374⟩,⟨Z3234,(R Z7073 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z729,(R Z4572 u36 36),Z729,Z729⟩,⟨(R u30 (R Z1524 u22 22) 30),(R Z5776 u36 36),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R u54 Z2553 54),Z6655,(R u54 Z2553 54),(R u54 Z2553 54)⟩,⟨Z3373,(R Z7229 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,Z7424,(R Z162 u8 8)⟩,⟨(R u82 Z931 82),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1879 37),Z6102,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2857 u103 103),(R Z6855 u99 99),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z496,Z3859,Z7678,Z496⟩,⟨(R u21 Z1163 21),Z5066,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6271,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z3089,(R (R Z6994 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z660,Z4144,(R (R Z7826 u44 44) u108 108),Z660⟩,⟨(R u91 Z1390 91),(R Z5441 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,(R Z6578 u99 99),Z2398,Z2398⟩,⟨Z3265,Z7131,Z3265,Z3265⟩⟩,⟨⟨Z759,Z4666,Z759,Z759⟩,⟨(R u91 Z1586 91),(R Z5869 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,Z6721,Z2613,Z2613⟩,⟨Z3420,(R Z7263 u99 99),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R Z7268 u104 104),(R u1 Z6 1)⟩,⟨Z765,Z4700,Z765,Z765⟩,⟨(R u91 Z1597 91),Z5891,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,Z6726,Z2627,Z2627⟩⟩,⟨⟨Z176,Z3670,Z7430,Z176⟩,⟨Z936,(R (R Z4824 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1892 101),Z6121,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2903,(R Z6861 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z504,Z3864,(R Z7736 u99 99),Z504⟩,⟨Z1181,(R Z5084 u56 56),Z1181,Z1181⟩,⟨Z2276,Z6280,Z2276,Z2276⟩,⟨(R Z3101 u108 108),(R (R Z7001 u99 99) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z670,Z4160,Z7839,Z670⟩,⟨(R u27 Z1395 27),(R (R Z5460 u22 22) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R Z6586 u99 99),Z2418,Z2418⟩,⟨Z3274,(R Z7139 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3512,(R Z7298 u99 99),(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R (R Z4742 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1649,(R Z5996 u99 99),Z1649,Z1649⟩,⟨Z2679,Z6748,Z2679,Z2679⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3735,(R Z7460 u99 99),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z989,(R (R Z4850 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1969 37),Z6147,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2936 121),Z6891,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3982 u8 8) u72 72),Z7758,(R u91 Z544 91)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z5150 u36 36),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2316 101),(R (R Z6322 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R (R Z7020 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z686,(R Z4328 u22 22),Z686,Z686⟩,⟨(R u91 Z1427 91),Z5591,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R Z6611 u104 104),Z2451,Z2451⟩,⟨Z3305,Z7158,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,Z7357,(R u65 Z62 65)⟩,⟨(R Z824 u72 72),(R (R Z4766 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨Z2699,Z6778,Z2699,Z2699⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3786,Z7479,(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z1027 82),(R (R Z4882 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u121 Z2106 121),(R Z6204 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),Z6916,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4014 u8 8) u72 72),(R Z7786 u99 99),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5188 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z6468 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3205 u118 118),Z7048,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4516 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1503 30),(R Z5734 u56 56),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u121 Z2516 121),(R (R Z6636 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3327,Z7190,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R Z7377 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u82 Z918 82),(R (R Z4788 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R Z1788 u36 36),(R (R Z6076 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2836,(R Z6839 u99 99),Z2836,Z2836⟩⟩,⟨⟨Z472,Z3823,(R Z7661 u104 104),Z472⟩,⟨Z1148,(R Z4917 u56 56),Z1148,Z1148⟩,⟨Z2163,(R Z6258 u99 99),Z2163,Z2163⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6941,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z628,(R (R Z4046 u8 8) u72 72),(R Z7808 u104 104),Z628⟩,⟨(R u91 Z1378 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,Z6547,Z2380,Z2380⟩,⟨Z3245,Z7080,Z3245,Z3245⟩⟩,⟨⟨Z742,Z4596,Z742,Z742⟩,⟨(R u27 Z1559 27),(R Z5843 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2577 82),Z6660,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3382,Z7236,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3447,(R (R Z7274 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z771,(R Z4716 u56 56),Z771,Z771⟩,⟨(R u30 Z1608 30),Z5958,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2645 u99 99),Z6731,(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R Z188 u72 72),Z3692,(R (R Z7446 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u27 Z953 27),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 Z1901 101),(R Z6133 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2910 u104 104),(R (R Z6865 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z509,Z3880,(R (R (R Z7741 u44 44) u104 104) u108 108),Z509⟩,⟨Z1193,(R Z5091 u22 22),Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6304,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3106 57),(R Z7005 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z674 30),Z4180,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1399 27),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2432 u103 103),(R Z6596 u99 99),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3283,(R Z7144 u99 99),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7303,(R u65 Z30 65)⟩,⟨(R Z802 u8 8),(R (R Z4752 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1653 u94 94),Z6006,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2685,(R Z6756 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R Z295 u72 72),Z3746,(R Z7464 u104 104),(R Z295 u72 72)⟩,⟨Z1008,(R (R Z4858 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1973 37),Z6162,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z6895,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z7770 u99 99) u104 104),(R u91 Z554 91)⟩,⟨Z1236,(R Z5155 u36 36),Z1236,Z1236⟩,⟨Z2329,Z6328,Z2329,Z2329⟩,⟨Z3158,Z7025,Z3158,Z3158⟩⟩,⟨⟨(R u30 Z690 30),Z4426,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1446,(R Z5612 u36 36),Z1446,Z1446⟩,⟨(R Z2460 u44 44),(R Z6621 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3310,Z7163,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R (R (R Z7363 u44 44) u99 99) u108 108),(R u65 Z66 65)⟩,⟨(R Z828 u72 72),(R (R Z4773 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6056,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R Z6786 u44 44) u108 108),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3792,Z7485,(R u1 Z408 1)⟩,⟨(R u82 Z1031 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2126,Z6209,Z2126,Z2126⟩,⟨(R u121 Z2974 121),(R Z6923 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,(R (R Z4022 u8 8) u72 72),(R Z7792 u99 99),Z602⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5192,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2362,Z6472,Z2362,Z2362⟩,⟨(R (R Z3209 u94 94) u118 118),(R Z7059 u99 99),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4540 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1510 30),Z5745,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2529 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3351,(R (R Z7195 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R Z7382 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u82 Z923 82),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6084,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2843,Z6843,Z2843,Z2843⟩⟩,⟨⟨Z481,Z3835,(R (R Z7668 u44 44) u108 108),Z481⟩,⟨(R u21 Z1152 21),Z5011,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2167 u108 108),(R Z6264 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6973 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4094,(R Z7814 u104 104),(R Z640 u5 5)⟩,⟨(R u91 Z1382 91),(R Z5408 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2385,(R (R Z6569 u99 99) u104 104),Z2385,Z2385⟩,⟨Z3257,Z7112,Z3257,Z3257⟩⟩,⟨⟨Z751,Z4620,Z751,Z751⟩,⟨(R u27 Z1566 27),Z5850,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2587 82),Z6686,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3388,Z7251,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,Z7279,(R (R u1 Z18 1) u5 5)⟩,⟨Z775,Z4728,Z775,Z775⟩,⟨(R u30 Z1620 30),Z5966,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2651,Z6738,Z2651,Z2651⟩⟩,⟨⟨(R Z192 u72 72),Z3708,Z7451,(R Z192 u72 72)⟩,⟨(R u91 Z970 91),(R (R Z4842 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1936 101),(R Z6138 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2926 57),Z6872,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3885,(R Z7746 u104 104),(R u27 Z518 27)⟩,⟨Z1199,(R Z5100 u22 22),Z1199,Z1199⟩,⟨(R u37 Z2294 37),Z6312,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),(R Z7010 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z678,Z4210,Z678,Z678⟩,⟨(R u27 Z1403 27),(R Z5487 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2437,Z2437⟩,⟨Z3292,(R Z7148 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R Z7334 u99 99),(R u65 Z34 65)⟩,⟨Z807,(R (R Z4757 u8 8) u72 72),Z807,Z807⟩,⟨Z1657,Z6014,Z1657,Z1657⟩,⟨Z2690,Z6764,Z2690,Z2690⟩⟩,⟨⟨Z300,Z3758,(R (R Z7469 u44 44) u108 108),Z300⟩,⟨Z1014,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1014,Z1014⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6171,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,(R (R Z3996 u8 8) u72 72),(R (R Z7775 u99 99) u104 104),Z560⟩,⟨Z1245,Z5171,Z1245,Z1245⟩,⟨Z2336,Z6343,Z2336,Z2336⟩,⟨(R u54 Z3172 54),Z7037,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z701,Z4464,Z701,Z701⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5656,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2477,(R Z6625 u104 104),Z2477,Z2477⟩,⟨Z3314,Z7176,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R Z7368 u99 99),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4777 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1755,(R Z6066 u99 99),Z1755,Z1755⟩,⟨(R (R u54 (R (R Z2779 u22 22) u38 38) 54) u56 56),Z6791,(R (R u54 (R (R Z2779 u22 22) u38 38) 54) u56 56),(R (R u54 (R (R Z2779 u22 22) u38 38) 54) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3811,Z7647,(R u65 Z437 65)⟩,⟨Z1035,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1035,Z1035⟩,⟨(R Z2138 u44 44),Z6214,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2978 121),Z6927,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z612,(R (R Z4032 u8 8) u72 72),(R (R (R Z7798 u44 44) u104 104) u108 108),Z612⟩,⟨(R u30 Z1319 30),(R Z5215 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2370,(R Z6534 u99 99),Z2370,Z2370⟩,⟨Z3231,Z7063,Z3231,Z3231⟩⟩,⟨⟨Z726,Z4550,Z726,Z726⟩,⟨(R u30 Z1519 30),(R Z5755 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u54 Z2542 54),(R (R Z6652 u44 44) u108 108),(R u54 Z2542 54),(R u54 Z2542 54)⟩,⟨Z3357,Z7200,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3645,Z7387,(R Z139 u99 99)⟩,⟨(R u82 Z927 82),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6094,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2853 u103 103),(R Z6850 u99 99),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z491,Z3841,Z7673,Z491⟩,⟨(R u21 Z1160 21),(R Z5058 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2188,(R (R Z6268 u44 44) u108 108),Z2188,Z2188⟩,⟨Z3074,Z6978,Z3074,Z3074⟩⟩,⟨⟨Z645,Z4126,(R (R Z7821 u44 44) u108 108),Z645⟩,⟨(R u91 Z1387 91),(R (R Z5427 u22 22) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R (R (R Z6574 u44 44) u99 99) u108 108),Z2392,Z2392⟩,⟨Z3262,(R Z7128 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z755,(R Z4658 u56 56),Z755,Z755⟩,⟨(R u91 Z1580 91),(R Z5857 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z6714,Z2600,Z2600⟩,⟨Z3413,(R Z7259 u99 99),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,Z7286,(R u65 Z22 65)⟩,⟨Z784,(R (R (R Z4736 u8 8) u22 22) u72 72),Z784,Z784⟩,⟨Z1631,Z5982,Z1631,Z1631⟩,⟨(R (R Z2673 u36 36) u56 56),Z6743,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3719,(R Z7455 u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z979 91),(R (R Z4846 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),Z6883,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3974 u8 8) u72 72),(R (R Z7753 u44 44) u108 108),(R u27 Z531 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5143,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),(R Z6318 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),(R Z7015 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z682,Z4280,Z682,Z682⟩,⟨(R u91 Z1423 91),(R Z5496 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,(R Z6606 u104 104),Z2444,Z2444⟩,⟨Z3299,(R (R Z7153 u44 44) u108 108),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7353 u99 99),(R u1 Z39 1)⟩,⟨Z815,(R (R Z4762 u8 8) u72 72),Z815,Z815⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6032,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2695,(R (R Z6772 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3775,Z7474,(R (R Z324 u5 5) u8 8)⟩,⟨Z1021,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1021,Z1021⟩,⟨(R u57 Z2070 57),Z6194,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2948 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z570,(R (R Z4006 u8 8) u72 72),(R (R (R Z7781 u44 44) u99 99) u108 108),Z570⟩,⟨(R Z1252 u72 72),Z5180,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2345,(R Z6460 u99 99),Z2345,Z2345⟩,⟨(R u54 (R u30 Z3176 30) 54),(R Z7044 u99 99),(R u54 (R u30 Z3176 30) 54),(R u54 (R u30 Z3176 30) 54)⟩⟩,⟨⟨Z708,Z4480,Z708,Z708⟩,⟨(R (R Z1495 u85 85) u94 94),Z5691,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6630 u44 44) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3319,(R (R Z7181 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z7372 u104 104),(R u1 Z90 1)⟩,⟨(R u82 Z911 82),(R (R Z4783 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1763,(R Z6072 u104 104),Z1763,Z1763⟩,⟨(R (R Z2829 u53 53) u56 56),Z6823,(R (R Z2829 u53 53) u56 56),(R (R Z2829 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R Z7654 u99 99),(R u65 Z450 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R Z4902 u8 8) u72 72),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨Z2152,Z6246,Z2152,Z2152⟩,⟨(R u121 Z2982 121),(R Z6937 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4038 u8 8) u72 72),(R Z7803 u104 104),(R Z616 u108 108)⟩,⟨(R u82 Z1353 82),(R (R Z5317 u22 22) u36 36),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2376,(R (R Z6542 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3235,(R Z7074 u104 104),Z3235,Z3235⟩⟩,⟨⟨Z731,(R (R Z4576 u36 36) u56 56),Z731,Z731⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R Z5779 u36 36) u56 56),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u54 Z2558 54),Z6656,(R u54 Z2558 54),(R u54 Z2558 54)⟩,⟨Z3375,(R (R Z7231 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3663,(R Z7426 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z932 82),(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1882 37),Z6103,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2858 u103 103),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z497,Z3860,Z7680,Z497⟩,⟨(R u21 Z1164 21),Z5072,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2219 u108 108),Z6272,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3091,Z6995,Z3091,Z3091⟩⟩,⟨⟨Z665,Z4148,(R (R Z7828 u44 44) u108 108),Z665⟩,⟨(R u91 Z1391 91),(R Z5443 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R Z6579 u99 99),Z2401,Z2401⟩,⟨Z3267,Z7132,Z3267,Z3267⟩⟩,⟨⟨Z760,Z4668,Z760,Z760⟩,⟨(R u91 Z1590 91),(R Z5870 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,(R Z6722 u99 99),Z2616,Z2616⟩,⟨Z3430,(R Z7264 u99 99),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R Z7270 u104 104),(R u1 Z7 1)⟩,⟨Z766,Z4704,Z766,Z766⟩,⟨(R u91 Z1598 91),Z5953,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2641 u99 99),Z6727,(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨Z177,Z3689,Z7432,Z177⟩,⟨(R u27 Z941 27),(R (R Z4826 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1893 101),Z6122,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6862 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z506,Z3866,(R Z7737 u99 99),Z506⟩,⟨Z1182,Z5085,Z1182,Z1182⟩,⟨(R u37 Z2278 37),Z6286,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3102 u108 108),(R (R (R Z7002 u44 44) u99 99) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z671,Z4164,Z7844,Z671⟩,⟨(R u27 Z1396 27),(R Z5462 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2424,(R Z6593 u99 99),Z2424,Z2424⟩,⟨Z3276,(R Z7140 u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3514,(R Z7299 u104 104),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R (R Z4744 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1650,(R Z5998 u104 104),Z1650,Z1650⟩,⟨Z2680,Z6749,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3737,(R (R (R Z7461 u44 44) u104 104) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z995,(R (R Z4852 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 Z1970 37),Z6148,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2937 121),(R Z6892 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3984 u8 8) u72 72),Z7761,(R u91 Z546 91)⟩,⟨Z1229,(R Z5152 u36 36),Z1229,Z1229⟩,⟨(R u101 Z2317 101),(R (R Z6324 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),(R (R Z7021 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4372,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1428 91),(R Z5594 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R Z6612 u104 104),Z2455,Z2455⟩,⟨Z3306,Z7159,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7358,(R u65 Z63 65)⟩,⟨(R Z825 u72 72),(R (R Z4767 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1732,Z6040,Z1732,Z1732⟩,⟨(R u101 Z2738 101),Z6783,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3787,Z7481,(R (R Z350 u72 72) u103 103)⟩,⟨(R u82 Z1028 82),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2112,(R (R Z6205 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2954 57),Z6917,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z592,(R (R Z4016 u8 8) u72 72),(R Z7787 u99 99),Z592⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5189 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2355 u38 38),Z6469,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3206 u94 94) u118 118),Z7049,(R (R Z3206 u94 94) u118 118),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨Z719,Z4526,Z719,Z719⟩,⟨(R u30 Z1504 30),Z5735,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u121 Z2519 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3337,Z7192,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R Z7378 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u82 Z920 82),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1789 u36 36),Z6078,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2837,(R Z6840 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z475,Z3824,(R Z7662 u104 104),Z475⟩,⟨(R u21 Z1149 21),(R Z4948 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2164 u108 108),(R Z6260 u99 99),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6942,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z630,(R (R Z4048 u8 8) u72 72),(R Z7810 u104 104),Z630⟩,⟨(R u91 Z1379 91),(R Z5379 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,Z6548,Z2381,Z2381⟩,⟨Z3246,Z7108,Z3246,Z3246⟩⟩,⟨⟨Z747,Z4600,Z747,Z747⟩,⟨(R u27 Z1560 27),(R Z5847 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2581,Z6666,Z2581,Z2581⟩,⟨Z3384,(R Z7248 u99 99),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R (R Z7276 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z772,(R Z4718 u56 56),Z772,Z772⟩,⟨(R u30 Z1609 30),Z5961,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2646 u99 99),Z6732,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z189 u72 72),Z3694,Z7447,(R Z189 u72 72)⟩,⟨(R u27 Z954 27),(R (R Z4838 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R Z6134 u99 99),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2911 u104 104) u118 118),(R (R Z6867 u44 44) u108 108),(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨Z510,Z3881,(R Z7742 u104 104),Z510⟩,⟨Z1194,(R Z5095 u22 22),Z1194,Z1194⟩,⟨(R u37 Z2287 37),Z6309,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3111 57),(R Z7007 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z675,Z4182,Z675,Z675⟩,⟨(R u27 Z1400 27),(R (R Z5471 u22 22) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),(R Z6598 u99 99),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3286 u56 56),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z7305,(R u65 Z31 65)⟩,⟨(R Z803 u8 8),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1654 u94 94),Z6007,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2686,(R (R Z6757 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨(R Z296 u72 72),Z3747,(R Z7466 u104 104),(R Z296 u72 72)⟩,⟨(R Z1011 u18 18),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1974 37),Z6166,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z6896,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z3991 u8 8) u22 22) u72 72),(R (R Z7771 u99 99) u104 104),(R u91 Z555 91)⟩,⟨Z1238,Z5163,Z1238,Z1238⟩,⟨Z2330,Z6332,Z2330,Z2330⟩,⟨(R u54 Z3160 54),Z7026,(R u54 Z3160 54),(R u54 Z3160 54)⟩⟩,⟨⟨(R u30 Z691 30),Z4428,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1447,(R Z5616 u36 36),Z1447,Z1447⟩,⟨Z2464,(R Z6622 u104 104),Z2464,Z2464⟩,⟨Z3311,Z7165,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3577,(R Z7364 u99 99),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z829 u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1737 u38 38),Z6062,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54) u56 56),Z6787,(R (R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54) u56 56),(R (R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R Z7643 u99 99),(R u1 Z411 1)⟩,⟨Z1032,(R (R Z4892 u8 8) u72 72),Z1032,Z1032⟩,⟨Z2134,Z6210,Z2134,Z2134⟩,⟨(R u121 Z2975 121),(R Z6924 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z603,(R (R Z4024 u8 8) u72 72),(R Z7793 u99 99),Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5204 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2366,Z6474,Z2366,Z2366⟩,⟨(R (R Z3210 u94 94) u118 118),(R Z7060 u104 104),(R (R Z3210 u94 94) u118 118),(R (R Z3210 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),Z4544,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1512 30),(R Z5747 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2532 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7383,(R u65 Z117 65)⟩,⟨(R u82 Z924 82),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6085,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2845,Z6844,Z2845,Z2845⟩⟩,⟨⟨Z484,Z3837,(R (R Z7669 u44 44) u108 108),Z484⟩,⟨Z1154,(R Z5014 u36 36),Z1154,Z1154⟩,⟨Z2168,(R (R Z6265 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6975 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4115,(R Z7817 u104 104),(R Z642 u5 5)⟩,⟨(R u91 Z1383 91),(R Z5412 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2386,(R (R Z6570 u99 99) u104 104),Z2386,Z2386⟩,⟨Z3258,Z7113,Z3258,Z3258⟩⟩,⟨⟨Z752,Z4644,Z752,Z752⟩,⟨(R u27 Z1570 27),Z5851,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u118 118),Z6696,(R Z2588 u118 118),(R Z2588 u118 118)⟩,⟨Z3390,Z7252,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,Z7281,(R u65 Z19 65)⟩,⟨Z776,Z4732,Z776,Z776⟩,⟨(R u30 Z1621 30),Z5969,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2656,(R Z6740 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R Z193 u72 72),Z3713,Z7452,(R Z193 u72 72)⟩,⟨(R u91 Z971 91),(R (R Z4843 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1938 101),(R Z6140 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2929 57),Z6873,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3888,(R Z7747 u104 104),(R u27 Z522 27)⟩,⟨(R Z1200 u85 85),(R Z5134 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2296 37),(R Z6314 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3124 57),(R Z7011 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4226,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1404 27),(R Z5492 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2438,Z2438⟩,⟨Z3293,(R Z7150 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R (R Z7336 u44 44) u108 108),Z35⟩,⟨Z809,(R (R (R Z4758 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨(R Z1658 u94 94),Z6016,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2691,Z6769,Z2691,Z2691⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3760,(R (R Z7470 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1016 82),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6176,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z6907,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R (R Z4000 u8 8) u72 72),(R (R (R Z7776 u44 44) u99 99) u108 108),Z565⟩,⟨(R Z1248 u72 72),(R Z5174 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2339,Z6344,Z2339,Z2339⟩,⟨(R u54 (R u30 Z3173 30) 54),Z7038,(R u54 (R u30 Z3173 30) 54),(R u54 (R u30 Z3173 30) 54)⟩⟩,⟨⟨Z702,Z4468,Z702,Z702⟩,⟨(R u21 Z1461 21),(R Z5659 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6626 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3315,Z7178,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3603,(R Z7369 u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1760,(R Z6067 u99 99),Z1760,Z1760⟩,⟨Z2806,Z6792,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3813,Z7648,(R u65 Z441 65)⟩,⟨Z1040,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1040,Z1040⟩,⟨(R Z2140 u44 44),Z6216,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2979 121),Z6928,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z613 u108 108)⟩,⟨(R Z1331 u18 18),(R Z5221 u22 22),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2371,(R Z6536 u99 99),Z2371,Z2371⟩,⟨Z3232,Z7067,Z3232,Z3232⟩⟩,⟨⟨Z727,Z4552,Z727,Z727⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5774 u36 36),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2544,Z6653,Z2544,Z2544⟩,⟨Z3359,Z7201,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7388,Z141⟩,⟨(R u82 Z929 82),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6098,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2855 u103 103),(R Z6851 u99 99),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z492,Z3854,Z7674,Z492⟩,⟨(R u21 Z1161 21),(R Z5063 u36 36),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2193 u44 44),Z6269,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3075 u44 44),(R Z6992 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z647,Z4128,(R (R Z7822 u44 44) u108 108),Z647⟩,⟨(R u91 Z1388 91),(R Z5431 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2394,Z2394⟩,⟨Z3263,(R Z7129 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z757,(R Z4660 u56 56),Z757,Z757⟩,⟨(R u91 Z1584 91),(R Z5863 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2604,Z6715,Z2604,Z2604⟩,⟨Z3415,(R Z7260 u99 99),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,Z7289,(R u65 Z23 65)⟩,⟨Z787,(R (R Z4739 u8 8) u72 72),Z787,Z787⟩,⟨Z1640,Z5984,Z1640,Z1640⟩,⟨Z2674,Z6744,Z2674,Z2674⟩⟩,⟨⟨Z247,Z3721,(R Z7456 u99 99),Z247⟩,⟨(R u91 Z980 91),(R (R Z4847 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z6884,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z532 27),(R (R Z3976 u8 8) u72 72),Z7754,(R u27 Z532 27)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5144 u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z2310 101),(R Z6319 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),(R (R Z7016 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4300 u56 56),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1424 91),(R Z5497 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,(R Z6608 u104 104),Z2445,Z2445⟩,⟨Z3301,(R (R Z7154 u44 44) u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3548,(R Z7354 u104 104),(R u1 Z40 1)⟩,⟨Z816,(R (R Z4763 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6033,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2696,Z6773,Z2696,Z2696⟩⟩,⟨⟨(R Z326 u5 5),Z3776,Z7475,(R Z326 u5 5)⟩,⟨Z1022,(R (R Z4874 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u57 Z2076 57),(R Z6198 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2949 57),Z6911,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z576,(R (R Z4008 u8 8) u72 72),(R Z7782 u99 99),Z576⟩,⟨(R Z1253 u72 72),(R Z5183 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2348,(R Z6462 u104 104),Z2348,Z2348⟩,⟨(R u54 (R u30 Z3178 30) 54),(R Z7045 u104 104),(R u54 (R u30 Z3178 30) 54),(R u54 (R u30 Z3178 30) 54)⟩⟩,⟨⟨Z710,Z4504,Z710,Z710⟩,⟨(R Z1496 u94 94),(R Z5703 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6632 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3321,Z7182,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7373 u104 104),(R u1 Z91 1)⟩,⟨(R u82 Z913 82),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1782,(R (R Z6073 u44 44) u108 108),Z1782,Z1782⟩,⟨(R (R Z2830 u53 53) u56 56),Z6824,(R (R Z2830 u53 53) u56 56),(R (R Z2830 u53 53) u56 56)⟩⟩,⟨⟨Z455,Z3818,(R Z7655 u99 99),Z455⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R Z4903 u8 8) u72 72),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨Z2160,Z6248,Z2160,Z2160⟩,⟨Z2999,(R Z6938 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4040 u8 8) u72 72),(R Z7804 u104 104),(R Z617 u108 108)⟩,⟨(R Z1356 u94 94),(R Z5321 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2377,(R (R Z6544 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3236,(R (R Z7075 u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z732,(R Z4580 u36 36),Z732,Z732⟩,⟨(R u30 (R Z1526 u22 22) 30),(R Z5780 u36 36),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R Z2565 u18 18),Z6657,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3376,Z7232,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3665,(R (R Z7427 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z933 82),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6105,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2890,(R Z6857 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z498,Z3861,(R (R Z7733 u99 99) u104 104),Z498⟩,⟨Z1167,(R Z5078 u36 36),Z1167,Z1167⟩,⟨(R (R Z2220 u99 99) u108 108),Z6274,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3096,Z6996,Z3096,Z3096⟩⟩,⟨⟨Z666,(R Z4152 u36 36),Z7833,Z666⟩,⟨(R u91 Z1392 91),(R Z5452 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2402,(R Z6580 u99 99),Z2402,Z2402⟩,⟨Z3268,Z7133,Z3268,Z3268⟩⟩,⟨⟨Z761,Z4672,Z761,Z761⟩,⟨(R u91 Z1591 91),(R Z5871 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2618,(R Z6723 u104 104),Z2618,Z2618⟩,⟨Z3432,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37581 ok37581)
