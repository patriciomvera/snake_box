import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8781713106670514438158) (lf 57349) (lf 57349)) (lf 1044936279962468488) (lf 6510321745) (lf 3252619)) (node (node (lf 17985282052) (lf 8781641061171104284708) (lf 17985282052) (lf 17985282052)) (lf 499771) (lf 139104396091627) (lf 131951865233436)) (node (lf 828750302635278472) (lf 7047012361) (lf 16443416757) (lf 1026915283644481566)) (node (lf 53330676293661) (lf 712789) (lf 3178785) (lf 120955406614536))) (node (node (node (lf 1335431) (lf 127553281785876) (lf 1335431) (lf 1335431)) (lf 909359) (lf 13134604255219359170596) (lf 10470121500)) (node (node (lf 95667109314694) (lf 122059079008326) (lf 95667109314694) (lf 95667109314694)) (lf 106115557138605) (lf 132507192090855) (lf 16107536496)) (node (lf 4093878285) (lf 1053962173263921290) (lf 2072701) (lf 1080969475228827712)) (node (lf 1008894837821505688) (lf 6376104027) (lf 3211569) (lf 8560009903114404757516))) (node (node (node (lf 11074117765) (lf 108862389141536) (lf 11074117765) (lf 11074117765)) (lf 167133284139054) (lf 128108608413863) (lf 95669055479854)) (node (node (lf 117108525703317) (lf 127558247841886) (lf 117108525703317) (lf 117108525703317)) (lf 12819325087) (lf 7584211025) (lf 136352327729216)) (node (lf 103914654638221) (lf 6375989263) (lf 140204511707326) (lf 9150548947436481200212)) (node (lf 95119098552453) (lf 123709890978005) (lf 3260747) (lf 8781641047976964751372))) (node (node (node (lf 13356032135) (lf 8560289137286418513952) (lf 13356032135) (lf 13356032135)) (lf 1564839) (lf 9150666052579048063144) (lf 95667712540696)) (node (node (lf 14429642887) (lf 130855172161606) (lf 14429642887) (lf 14429642887)) (lf 1630403) (lf 2007251) (lf 8855401009271242670104)) (node (lf 88521357582479) (lf 6241820693) (lf 3162383) (lf 8117288043145546956808)) (node (lf 8486285992611741450374) (lf 140202833862871) (lf 3391845) (lf 103363622961166)))) (node (node (node (node (lf 155655) (lf 8117288049742616723476) (lf 155655) (lf 155655)) (lf 163834346553390) (lf 123710025212113) (lf 3187075)) (node (node (lf 918820095354028164) (lf 114361826410556) (lf 918820095354028164) (lf 918820095354028164)) (lf 16778772667) (lf 139104127639725) (lf 116558836432926)) (node (lf 1270064574955225106) (lf 745551) (lf 16712106168) (lf 8265096195010743402526)) (node (lf 10625756967207516225564) (lf 991319) (lf 3326241) (lf 5903597691702104670220))) (node (node (node (lf 7158066364012550996100) (lf 8560280123490093989908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 131404458745999) (lf 134706081112293) (lf 13087801408)) (node (node (lf 172051) (lf 1622086) (lf 172051) (lf 172051)) (lf 139100905971885) (lf 132507192058031) (lf 123156980039726)) (node (lf 33537319477269) (lf 15906611405) (lf 139105067049149) (lf 1008922876307046484)) (node (lf 1335331) (lf 778331) (lf 3391797) (lf 8560136003903971360780))) (node (node (node (lf 4764803079) (lf 127554087092256) (lf 4764803079) (lf 4764803079)) (lf 11363716799950966136852) (lf 1071984270166769830) (lf 963877534721294388)) (node (node (lf 7822230220957885309074) (lf 129757942218856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1581121) (lf 7584161873) (lf 136353804124246)) (node (lf 121508719730837) (lf 132506252353741) (lf 3260675) (lf 9150593983432754987092)) (node (lf 8412526037914533249156) (lf 123709890928797) (lf 3211601) (lf 127552744914956))) (node (node (node (lf 92919001325703) (lf 129753110380576) (lf 92919001325703) (lf 92919001325703)) (lf 8120639541) (lf 893035) (lf 117657945423896)) (node (node (lf 1677893641) (lf 122060555403356) (lf 1677893641) (lf 1677893641)) (lf 6912860231) (lf 137455329886418) (lf 774706007795548188)) (node (lf 122606218043535) (lf 120960574963860) (lf 3326223) (lf 103363220307976)) (node (lf 57727112224777) (lf 140202699579551) (lf 3195245) (lf 122055320911886)))) (node (node (node (node (lf 548883) (lf 7305649324896429572116) (lf 548883) (lf 548883)) (lf 130303739076749) (lf 1013431976714698912) (lf 3416479)) (node (node (lf 1171471) (lf 129754989428796) (lf 1171471) (lf 1171471)) (lf 68723839311931) (lf 139104127590605) (lf 105564391079976)) (node (lf 1286173) (lf 876635) (lf 8523833435) (lf 8855464068462118993960)) (node (lf 106113677910173) (lf 6510256153) (lf 3326245) (lf 5903624713299868942348))) (node (node (node (lf 2483101701) (lf 130851816718356) (lf 2483101701) (lf 2483101701)) (lf 130854635823246) (lf 1099008066820260004) (lf 711652313336627224)) (node (node (lf 1220629) (lf 129756331606096) (lf 1220629) (lf 1220629)) (lf 9298023808194401632412) (lf 1080995317913796782) (lf 138550545711156)) (node (lf 51131384602653) (lf 5436465223) (lf 1139548161054703804) (lf 1117018063457157220)) (node (lf 11208532131) (lf 14967070931) (lf 3178813) (lf 122055186694156))) (node (node (node (lf 9597689991) (lf 8117459193125526880288) (lf 9597689991) (lf 9597689991)) (lf 846777897163456660) (lf 7047274537) (lf 963886881576763476)) (node (node (lf 10268893331) (lf 1933420) (lf 10268893331) (lf 10268893331)) (lf 11806208975238779568160) (lf 132507057856721) (lf 7822122132363240767512)) (node (lf 990895282853224596) (lf 131956429430988) (lf 3178761) (lf 9150593984532266614870)) (node (lf 11342766243) (lf 9298154428528259072156) (lf 3195229) (lf 8117234003248553295886))) (node (node (node (lf 92368171745412) (lf 122056797306916) (lf 92368171745412) (lf 92368171745412)) (lf 12416622745) (lf 16846266603) (lf 139648178307096)) (node (node (lf 88520954929289) (lf 130856648556636) (lf 88520954929289) (lf 88520954929289)) (lf 127008023044231) (lf 8389566517) (lf 837764099160358940)) (node (lf 999903581619609750) (lf 6376054855) (lf 3277077) (lf 122054918258696)) (node (lf 128104447402121) (lf 1144037465621446814) (lf 3162479) (lf 1163278)))) (node (node (node (node (lf 1204357) (lf 108861583835156) (lf 1204357) (lf 1204357)) (lf 129754989961356) (lf 15504007331) (lf 3383707)) (node (node (lf 1216014783430770703) (lf 8560280145480326545468) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 68723839311925) (lf 9298240007367613317292) (lf 12886310976)) (node (lf 6241394717) (lf 1925325) (lf 17114816747) (lf 864793394579767354)) (node (lf 106113677893785) (lf 991329) (lf 3260715) (lf 81373255860236))) (node (node (node (lf 9463472261) (lf 103364830920736) (lf 9463472261) (lf 9463472261)) (lf 7583686697) (lf 13208337187768711561254) (lf 864777999202385950)) (node (node (lf 99516071190675) (lf 127558113624156) (lf 99516071190675) (lf 99516071190675)) (lf 12953575599) (lf 62129856946281) (lf 116561118134336)) (node (lf 51131384569869) (lf 6375989319) (lf 1720444884832075838) (lf 8265096207105371308084)) (node (lf 10773348921001831055364) (lf 12839492374438441861204) (lf 3260743) (lf 1146892))) (node (node (node (lf 10134610055) (lf 8191345248612301635616) (lf 10134610055) (lf 10134610055)) (lf 1396149973103722518) (lf 136905372803303) (lf 85772107743256)) (node (node (lf 10671546515) (lf 8560280150977884684358) (lf 10671546515) (lf 10671546515)) (lf 106115624304800) (lf 132506990739664) (lf 1116987275789402136)) (node (lf 2214846479) (lf 14698602707) (lf 3244301) (lf 78074452492296)) (node (lf 11745419427) (lf 69825364418591) (lf 3162463) (lf 8560009904213916385294))) (node (node (node (lf 1155211) (lf 1343524) (lf 1155211) (lf 1155211)) (lf 16711688377) (lf 1941613) (lf 95667980976156)) (node (node (lf 101715631349897) (lf 130857722298476) (lf 101715631349897) (lf 101715631349897)) (lf 1035945575395639430) (lf 16980549861) (lf 9298023790048298139676)) (node (lf 53328528793629) (lf 122060220809366) (lf 3244315) (lf 1114120)) (node (lf 128105521160329) (lf 53332690051105) (lf 3309935) (lf 8781641049076476379150))))) (node (node (node (node (node (lf 155653) (lf 129751902421006) (lf 155653) (lf 155653)) (lf 1044936279962452104) (lf 6510321697) (lf 3408249)) (node (node (lf 17985404941) (lf 120957285662756) (lf 17985404941) (lf 17985404941)) (lf 12752224443) (lf 132507057873069) (lf 136349911810076)) (node (lf 828750302635262088) (lf 860241) (lf 1693419988130267192) (lf 1080958479173025822)) (node (lf 53330676293657) (lf 5839167513) (lf 3211553) (lf 122054918258696))) (node (node (node (lf 1597575) (lf 129752305074196) (lf 1597575) (lf 1597575)) (lf 7449468943) (lf 130307766132963) (lf 13087506460)) (node (node (lf 95668115988618) (lf 127556637229126) (lf 95668115988618) (lf 95668115988618)) (lf 139101174472885) (lf 140203907735787) (lf 16644407416)) (node (lf 6241361933) (lf 14832771277) (lf 68726792364093) (lf 1116998272247857216)) (node (lf 1008911880453079196) (lf 761947) (lf 3260721) (lf 8781370831999322030092))) (node (node (node (lf 11074183301) (lf 114359947362336) (lf 11074183301) (lf 11074183301)) (lf 167133284139048) (lf 131407143526599) (lf 105564660129856)) (node (node (lf 117110136348821) (lf 129757271130206) (lf 117110136348821) (lf 117110136348821)) (lf 12819226783) (lf 62129722695761) (lf 138551351017536)) (node (lf 121506840682637) (lf 7449731087) (lf 140204511576254) (lf 9371909876321398472788)) (node (lf 6641602578041397330052) (lf 123709890977949) (lf 3293515) (lf 120955675049996))) (node (node (node (lf 1122313) (lf 8781650066171335786528) (lf 1122313) (lf 1122313)) (lf 1564823) (lf 1117020816129425576) (lf 98966247473176)) (node (node (lf 1253401) (lf 8707854109065387671632) (lf 1253401) (lf 1253401)) (lf 1728707) (lf 2056419) (lf 9150548914451132366872)) (node (lf 105014166282383) (lf 121510330785941) (lf 3211535) (lf 8707583853505326350344)) (node (lf 1384489) (lf 123710025162911) (lf 3408231) (lf 108861181181966)))) (node (node (node (node (lf 286727) (lf 8560009907512451268628) (lf 286727) (lf 286727)) (lf 163834346553378) (lf 123710025113761) (lf 3219847)) (node (node (lf 918828891447050372) (lf 120958896275516) (lf 918828891447050372) (lf 918828891447050372)) (lf 1548349) (lf 139104396091621) (lf 131951999451166)) (node (lf 1270064576834289692) (lf 876623) (lf 136905574121656) (lf 7896161319033439420456)) (node (lf 10625756967207516225560) (lf 712729) (lf 3178789) (lf 78074720927756))) (node (node (node (lf 1089541) (lf 120956211920916) (lf 1089541) (lf 1089541)) (lf 104465350049934) (lf 130307766132901) (lf 14228676692)) (node (node (lf 10134659219) (lf 120960238452816) (lf 10134659219) (lf 10134659219)) (lf 7084401006900703232156) (lf 140203907735727) (lf 131953073193006)) (node (lf 51129505521685) (lf 14832738445) (lf 139104664527069) (lf 1117009267364134996)) (node (lf 303139) (lf 14967087323) (lf 3522869) (lf 108861046964236))) (node (node (node (lf 1543626759) (lf 129753110380576) (lf 1543626759) (lf 1543626759)) (lf 103916265447573) (lf 1071983720075411622) (lf 963877535526600768)) (node (node (lf 7822230218758660702340) (lf 130857453863016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362592289) (lf 132507192107241) (lf 131956428636256)) (node (lf 121508719730829) (lf 131956429430988) (lf 3318163) (lf 9371954912317672259668)) (node (lf 8412526040113556504708) (lf 9298167940976811344076) (lf 3293521) (lf 8781713105571002810380))) (node (node (node (lf 92919001325701) (lf 108862657576996) (lf 92919001325701) (lf 92919001325701)) (lf 4362543145) (lf 909419) (lf 123155503644696)) (node (node (lf 2214797321) (lf 8707908158857985982556) (lf 2214797321) (lf 2214797321)) (lf 6912925767) (lf 8389599349) (lf 6862900449926877265948)) (node (lf 122608365592719) (lf 134154714497172) (lf 3178773) (lf 108860778528776)) (node (lf 7046766601) (lf 1144037465621479638) (lf 3260781) (lf 127552879132686)))) (node (node (node (node (lf 548899) (lf 90169885884436) (lf 548899) (lf 548899)) (lf 130304812884109) (lf 123709958095008) (lf 3441021)) (node (node (lf 1215997190170861574) (lf 130854501072956) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 33539064504349) (lf 9298240007368016167116) (lf 126455112319016)) (node (lf 2214830101) (lf 1486246157188972610) (lf 17114833147) (lf 837768498280611892)) (node (lf 123705863954589) (lf 991317) (lf 3162411) (lf 81373255860236))) (node (node (node (lf 1409392645) (lf 90170691190816) (lf 1409392645) (lf 1409392645)) (lf 1071961176664227982) (lf 1099008067021611172) (lf 864774700667502616)) (node (node (lf 46732801187861) (lf 130855843250256) (lf 46732801187861) (lf 46732801187861)) (lf 9298023808193998979228) (lf 1144046262788374702) (lf 105565599039546)) (node (lf 33537050976269) (lf 6376005711) (lf 1139548160517701820) (lf 1117024660526923888)) (node (lf 15235063971) (lf 16846151899) (lf 3277117) (lf 127552744914956))) (node (node (node (lf 10134560903) (lf 8191246169420499304480) (lf 10134560903) (lf 10134560903)) (lf 1098981675520925860) (lf 66528037642341) (lf 1135024766928781398)) (node (node (lf 10671562903) (lf 1949806) (lf 10671562903) (lf 10671562903)) (lf 106115691421857) (lf 132507124990184) (lf 8412471985918548705304)) (node (lf 990895282853224588) (lf 16107962577) (lf 3227913) (lf 9150666042126304673878)) (node (lf 11745435815) (lf 1826911) (lf 3277149) (lf 87970459942926))) (node (node (node (lf 756688309476966532) (lf 127554355527716) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711622837) (lf 16040943843) (lf 86871887822876)) (node (node (lf 88520954912905) (lf 127558247841886) (lf 88520954912905) (lf 88520954912905)) (lf 126458200121538) (lf 16980582645) (lf 864785696924631068)) (node (lf 999903581619609742) (lf 122609976631495) (lf 3326229) (lf 127552476479496)) (node (lf 101716168319113) (lf 1843297) (lf 3211631) (lf 8117504219226196017166)))) (node (node (node (node (lf 1335429) (lf 114359142055956) (lf 1335429) (lf 1335429)) (lf 1062952877763625100) (lf 8634112179769926238370) (lf 3408255)) (node (node (lf 9961593105864873598982) (lf 8781641074365243818044) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11658900736126696767516) (lf 1957999) (lf 14362706006)) (node (lf 1946329101) (lf 1679499) (lf 17114816731) (lf 1135009372222488634)) (node (lf 123705863938201) (lf 794649) (lf 3309867) (lf 87970325725196))) (node (node (node (lf 10000343173) (lf 7305757417884556427296) (lf 10000343173) (lf 10000343173)) (lf 7583834159) (lf 128108608643271) (lf 1008893187278503966)) (node (node (lf 99516339626131) (lf 129757136912476) (lf 99516339626131) (lf 99516339626131)) (lf 12953575583) (lf 62129856946257) (lf 117660629778496)) (node (lf 88521223348365) (lf 7449731143) (lf 1720444884831944766) (lf 9298122889031309770816)) (node (lf 95119098552483) (lf 12839366271999406669852) (lf 3162443) (lf 108861046964236))) (node (node (node (lf 11208351879) (lf 8707854082677108604960) (lf 11208351879) (lf 11208351879)) (lf 1564857) (lf 132506789404841) (lf 86871619387416)) (node (node (lf 14429642899) (lf 8781641079862801956934) (lf 14429642899) (lf 14429642899)) (lf 106115624272032) (lf 1666398940121808978) (lf 7822203197156533583896)) (node (lf 6375612447) (lf 14430134419) (lf 3260685) (lf 81372987424776)) (node (lf 15503515811) (lf 105785658228184424664186958) (lf 3211615) (lf 8781370833098833657870))) (node (node (node (lf 1171595) (lf 8117459195324550135844) (lf 1171595) (lf 1171595)) (lf 12416524441) (lf 1639371844329750628) (lf 105563585773596)) (node (lf 6789122479188201341064) (lf 663623) (lf 16980549845) (lf 7896161312436369653788)) (node (lf 35736342749209) (lf 118211594469526) (lf 3277083) (lf 108860778528776)) (node (lf 828755251310133384) (lf 6510338129) (lf 3342703) (lf 120955809267726))))) (node (node (node (node (node (lf 286725) (lf 87970862596116) (lf 286725) (lf 286725)) (lf 163831125229602) (lf 53332555735073) (lf 3424633)) (node (node (lf 147336437276676) (lf 122056797306916) (lf 147336437276676) (lf 147336437276676)) (lf 137451705696443) (lf 139104127639781) (lf 95668115193886)) (node (lf 6107389981) (lf 663561) (lf 136905641238713) (lf 1116987276192055326)) (node (lf 10625612834976808796184) (lf 794711) (lf 3277089) (lf 129751499767816))) (node (node (node (lf 1335443) (lf 130851816718356) (lf 1335443) (lf 1335443)) (lf 7449468943) (lf 128108474425509) (lf 11678081070)) (node (node (lf 783713206178758790) (lf 129755660517446) (lf 783713206178758790) (lf 783713206178758790)) (lf 106115557073053) (lf 132507192090799) (lf 105564793733166)) (node (lf 6241624093) (lf 15906513101) (lf 14020088513050675216444) (lf 1135012670757371968)) (node (lf 1008911880453079192) (lf 6376087635) (lf 3309873) (lf 90169349013516))) (node (node (node (lf 1105927) (lf 120957017227296) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 131407143297191) (lf 107215270019136)) (node (node (lf 6641530511650192507012) (lf 130856782774366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 17114325167) (lf 7584194665) (lf 117661971955796)) (node (lf 103914386137229) (lf 1712209) (lf 140203706269886) (lf 8412724220483030745172)) (node (lf 8412526040113757855906) (lf 139103053766869) (lf 3342667) (lf 8781650055176219508748))) (node (node (node (lf 2751668233) (lf 122056528871456) (lf 2751668233) (lf 2751668233)) (lf 1368215) (lf 1117024664621449384) (lf 105563317338136)) (node (node (lf 18143619751945) (lf 8560289170271767347292) (lf 18143619751945) (lf 18143619751945)) (lf 1859779) (lf 2056403) (lf 9150593950447406153752)) (node (lf 122606352326799) (lf 134705007206549) (lf 3260687) (lf 87970057289736)) (node (lf 2751766537) (lf 140202699612375) (lf 3457383) (lf 114358739402766)))) (node (node (node (node (lf 548871) (lf 8781370836397368541204) (lf 548871) (lf 548871)) (lf 103915460010125) (lf 123709890896033) (lf 3375485)) (node (node (lf 918828892453707914) (lf 122058407919676) (lf 918828892453707914) (lf 918828892453707914)) (lf 35738222026805) (lf 132507057823917) (lf 11544100904)) (node (lf 1270064576834273298) (lf 745539) (lf 16712007864) (lf 8265096200508301541416)) (node (lf 10625756967207516209176) (lf 794709) (lf 3195173) (lf 8117206980551277395980))) (node (node (node (lf 872488965) (lf 122055723565076) (lf 872488965) (lf 872488965)) (lf 130854635823270) (lf 134706081079461) (lf 15033524320)) (node (node (lf 14161191059) (lf 122059750096976) (lf 14161191059) (lf 14161191059)) (lf 9298023808194401697964) (lf 131407411994799) (lf 102266661453876)) (node (lf 33537319477261) (lf 15906480269) (lf 139104664395965) (lf 1080987067414872160)) (node (lf 319523) (lf 14832853203) (lf 3424567) (lf 114358605185036))) (node (node (node (lf 2617368583) (lf 130852622024736) (lf 2617368583) (lf 2617368583)) (lf 103915996881045) (lf 66527500755045) (lf 1008911878976176192)) (node (node (lf 7822230220957683957892) (lf 1900648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362575905) (lf 132507192107217) (lf 126459138850916)) (node (lf 846764701413179532) (lf 15034097868) (lf 3547567) (lf 8486529211176512684116)) (node (lf 8412526040113757855876) (lf 8265136760400524181660) (lf 3342673) (lf 130851279847436))) (node (node (node (lf 756688309476966532) (lf 114360215797796) (lf 756688309476966532) (lf 756688309476966532)) (lf 12953526453) (lf 16040960235) (lf 136349643374616)) (node (node (lf 88520954929301) (lf 127558113624156) (lf 88520954929301) (lf 88520954929301)) (lf 56630687948871) (lf 8121131061) (lf 7895918118056491204636)) (node (lf 855771900802154638) (lf 134155184283796) (lf 3195157) (lf 114358336749576)) (node (lf 92919941079177) (lf 1008928926708973726) (lf 3309933) (lf 129751902421006)))) (node (node (node (node (lf 9518817198302440767492) (lf 103364025614356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129754989961380) (lf 6913040483) (lf 3539325)) (node (node (lf 1216014782356905990) (lf 1540156) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 68723570860085) (lf 9298240007368016167084) (lf 131952670539816)) (node (lf 2214830093) (lf 1679555) (lf 16980599019) (lf 864790096044884020)) (node (lf 106113677910169) (lf 696345) (lf 3195179) (lf 8117234002149041668108))) (node (node (node (lf 2483134469) (lf 8707601881097975398432) (lf 2483134469) (lf 2483134469)) (lf 1071961176664227982) (lf 1892455) (lf 1008889888743620632)) (node (node (lf 83418980732527781374738436) (lf 1704016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8523358271) (lf 1144046262788341934) (lf 131953878499386)) (node (lf 51129237020685) (lf 7449747535) (lf 1139544861982818492) (lf 8855392014166615818286)) (node (lf 55528894308389) (lf 1126021967399051474) (lf 3350935) (lf 129751768203276))) (node (node (node (lf 11208302727) (lf 8560181050895361425440) (lf 11208302727) (lf 11208302727)) (lf 1098981675520925844) (lf 7584161893) (lf 1080987063388209219)) (node (node (lf 10268893319) (lf 114362497499206) (lf 10268893319) (lf 10268893319)) (lf 869299194305118368) (lf 1085498367919587536) (lf 954857689203769368)) (node (lf 990895282651824268) (lf 14430150867) (lf 3178765) (lf 8855464099248444571744)) (node (lf 11342766215) (lf 69825498701855) (lf 3293533) (lf 7305631307199385174030))) (node (node (node (lf 92369178402950) (lf 129753378816036) (lf 92369178402950) (lf 92369178402950)) (lf 12953526441) (lf 16846282987) (lf 92369446043676)) (node (node (lf 101715631349909) (lf 129757271130206) (lf 101715631349909) (lf 101715631349909)) (lf 117661100425350) (lf 16712114389) (lf 1008900885000749084)) (node (lf 999903581552427150) (lf 122609976533143) (lf 3162395) (lf 129751499767816)) (node (lf 128105521160357) (lf 6510338141) (lf 3260783) (lf 8560280120191559106574)))) (node (node (node (node (lf 1597573) (lf 120956211920916) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1876069) (lf 3441023)) (node (node (lf 96217938911367) (lf 114362497499206) (lf 96217938911367) (lf 96217938911367)) (lf 11658900736126696718364) (lf 110620845065368920025317422) (lf 15033794656)) (node (lf 4093878293) (lf 1794243) (lf 16846250171) (lf 1026926279700283456)) (node (lf 123708011454621) (lf 8120967193) (lf 3326251) (lf 8117288045344570212364))) (node (node (node (lf 11074084997) (lf 8560136014899087638560) (lf 11074084997) (lf 11074084997)) (lf 7583834153) (lf 131407277777095) (lf 94569275416616)) (node (node (lf 86321931657349) (lf 130856648556636) (lf 86321931657349) (lf 86321931657349)) (lf 17114341567) (lf 7584211053) (lf 123158187999296)) (node (lf 103914654638229) (lf 5302181903) (lf 140204578824415) (lf 8265105231896812109908)) (node (lf 99517145063587) (lf 12839492374438441861148) (lf 3195211) (lf 8191345237617185357836))) (node (node (node (lf 13355835527) (lf 8781641058972081029152) (lf 13355835527) (lf 13355835527)) (lf 1515687) (lf 136905372803301) (lf 92369177608216)) (node (node (lf 10671546503) (lf 122059079008326) (lf 10671546503) (lf 10671546503)) (lf 106115490054304) (lf 2056437) (lf 8855392002071987912728)) (node (lf 52229017165839) (lf 14698569875) (lf 3293453) (lf 8781316786604770230280)) (node (lf 11745419399) (lf 105784551419033653416149022) (lf 3277151) (lf 87970459942926))) (node (node (node (lf 1155085) (lf 8191246171619522560036) (lf 1155085) (lf 1155085)) (lf 16711622825) (lf 1639378441600868458) (lf 116558702215196)) (node (lf 720660063086346376) (lf 860231) (lf 16980549813) (lf 8855392004271011168284)) (node (lf 53328528793625) (lf 122060220711062) (lf 3293467) (lf 114358336749576)) (node (lf 1044936279962468516) (lf 6510338081) (lf 3482023) (lf 8781650056275731136526))))) (node (node (node (node (node (lf 548869) (lf 7305631310497920057364) (lf 548869) (lf 548869)) (lf 163834346455074) (lf 6510223393) (lf 3449251)) (node (node (lf 774704907278172292) (lf 108864268189756) (lf 774704907278172292) (lf 774704907278172292)) (lf 16778756283) (lf 130307900350637) (lf 105563719991326)) (node (lf 1270046982769180690) (lf 860169) (lf 136905574121656) (lf 7896161313535881281566)) (node (lf 10625756950164884652056) (lf 8120967255) (lf 3293473) (lf 130851011411976))) (node (node (node (lf 1597587) (lf 1212436) (lf 1597587) (lf 1597587)) (lf 131403384938639) (lf 130307497681061) (lf 11677491246)) (node (node (lf 1204243) (lf 130855172161606) (lf 1204243) (lf 1204243)) (lf 139101174472877) (lf 140203907735783) (lf 116559910174766)) (node (lf 18143888187405) (lf 14027432077) (lf 139105067180253) (lf 963886880033259604)) (node (lf 1008911880453062808) (lf 8255168603) (lf 3326257) (lf 103363488743436))) (node (node (node (lf 1006706695) (lf 122056528871456) (lf 1006706695) (lf 1006706695)) (lf 11363716799950966136868) (lf 1071984270166999206) (lf 954858784151855150)) (node (node (lf 7822122132367603810436) (lf 1818718) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325151) (lf 7584194641) (lf 131955623329876)) (node (lf 121506572181645) (lf 1513271053890756686) (lf 3227907) (lf 8486511196778003169364)) (node (lf 8412490009117514285188) (lf 139103322218709) (lf 3178833) (lf 122055186694156))) (node (node (node (lf 9740061028098481635332) (lf 8781713116566119088160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 104465954029718) (lf 7449976939) (lf 116558433779736)) (node (node (lf 2214797333) (lf 8781650099156684619868) (lf 2214797333) (lf 2214797333)) (lf 5839118407) (lf 1859795) (lf 9150666008041444212760)) (node (lf 122608365609119) (lf 134155184283858) (lf 3293455) (lf 90169080578056)) (node (lf 7046766629) (lf 122610245099679) (lf 3178861) (lf 120955809267726)))) (node (node (node (node (lf 286739) (lf 90169885884436) (lf 286739) (lf 286739)) (lf 130304812884133) (lf 123709958095056) (lf 3391869)) (node (node (lf 7527046286980775231620) (lf 127555966140476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 35738222026781) (lf 139104396091597) (lf 95668786282536)) (node (lf 1270064576834289682) (lf 876611) (lf 8523849851) (lf 8412670153098246389800)) (node (lf 88521357631641) (lf 8120967253) (lf 3227941) (lf 8781289767206029213708))) (node (node (node (lf 1409359877) (lf 129752305074196) (lf 1409359877) (lf 1409359877)) (lf 130853629116558) (lf 1062977070778040484) (lf 16107044931)) (node (node (lf 115458788458643) (lf 127557308317776) (lf 115458788458643) (lf 115458788458643)) (lf 9298023808194401697948) (lf 1144046262788374758) (lf 105565196386356)) (node (lf 51129505521677) (lf 1062970472298815628) (lf 1139548161054703836) (lf 1117015864433901664)) (node (lf 811043) (lf 16846135515) (lf 3473719) (lf 120955675049996))) (node (node (node (lf 4764852231) (lf 1310752) (lf 4764852231) (lf 4764852231)) (lf 134702859460773) (lf 57731273498665) (lf 1035935129564659776)) (node (node (lf 7822230220957885309060) (lf 130857722298476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362543137) (lf 132507192074449) (lf 136354877866086)) (node (lf 990879889489035404) (lf 16107839692) (lf 3383707) (lf 9150666041026793046100)) (node (lf 6912548903) (lf 9298167940976811278492) (lf 3178845) (lf 5903624714399380570126))) (node (node (node (lf 83572078723204) (lf 120957285662756) (lf 83572078723204) (lf 83572078723204)) (lf 12416622761) (lf 15906726115) (lf 138548666662936)) (node (node (lf 84122774184073) (lf 129757136912476) (lf 84122774184073) (lf 84122774184073)) (lf 98531217821735768159698950) (lf 8389566565) (lf 810742501396086812)) (node (lf 999887088878010510) (lf 1761367) (lf 3227925) (lf 120955406614536)) (node (lf 128104447402149) (lf 1144037465621479582) (lf 3342701) (lf 130851414065166)))) (node (node (node (node (lf 1106053) (lf 8117414150532183326740) (lf 1106053) (lf 1106053)) (lf 129753983254668) (lf 15772475619) (lf 3359103)) (node (node (lf 1216014783430647814) (lf 8560181066288524214332) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35738221977629) (lf 8855504637150434525356) (lf 11678351406)) (node (lf 4093911069) (lf 1794253) (lf 16980599003) (lf 1135006073687605300)) (node (lf 123705863954585) (lf 8120868889) (lf 3244331) (lf 8781316788803793485836))) (node (node (node (lf 2483200005) (lf 90170691190816) (lf 2483200005) (lf 2483200005)) (lf 4362461225) (lf 61029942616135) (lf 1116976279800709144)) (node (node (lf 86321931657363) (lf 122060555403356) (lf 86321931657363) (lf 86321931657363)) (lf 8523341855) (lf 1974385) (lf 138550948364346)) (node (lf 51131384569877) (lf 5436465167) (lf 2089087) (lf 7896161325630509187124)) (node (lf 10773132748219717271556) (lf 1810525) (lf 3375425) (lf 130851279847436))) (node (node (node (lf 13355786375) (lf 8707755003485306273824) (lf 13355786375) (lf 13355786375)) (lf 1098979476296204436) (lf 66527500738601) (lf 1080989262411497539)) (node (node (lf 14429659287) (lf 8191345269503022563398) (lf 14429659287) (lf 14429659287)) (lf 106115624304824) (lf 132507124957392) (lf 1008900884732313624)) (node (lf 1302559) (lf 14698586323) (lf 3195149) (lf 76974940848136)) (node (lf 15503532199) (lf 69825364451359) (lf 3342685) (lf 8117288046444081840142))) (node (node (node (lf 92369178402948) (lf 130852890460196) (lf 92369178402948) (lf 92369178402948)) (lf 12953526425) (lf 1126030764565946594) (lf 11544002588)) (node (node (lf 101715094446217) (lf 130856782774366) (lf 101715094446217) (lf 101715094446217)) (lf 126457193447558) (lf 16712114357) (lf 8855301932278463594524)) (node (lf 1318945) (lf 122060220809414) (lf 3195163) (lf 130851011411976)) (node (lf 128104447385737) (lf 53332690051153) (lf 3285391) (lf 8707854072781503954958)))) (node (node (node (node (lf 1204359) (lf 122055723565076) (lf 1204359) (lf 1204359)) (lf 385039) (lf 59930430971941) (lf 10201686040)) (node (node (lf 86871016292486) (lf 120959567364166) (lf 86871016292486) (lf 86871016292486)) (lf 103916399599773) (lf 110621361578709332567638062) (lf 15436447846)) (node (lf 6241361941) (lf 1925339) (lf 16846119099) (lf 1035933478955040832)) (node (lf 864779649745649816) (lf 991257) (lf 3178801) (lf 8191075021639542636556))) (node (node (node (lf 10000375941) (lf 8781496943784004911136) (lf 10000375941) (lf 10000375941)) (lf 167133283991592) (lf 131407277777063) (lf 1080956277062393896)) (node (node (lf 99516339658901) (lf 1802332) (lf 99516339658901) (lf 99516339658901)) (lf 12819325103) (lf 7584211049) (lf 131954281152576)) (node (lf 121506840682645) (lf 7449862223) (lf 140203773386943) (lf 8412679184486756958292)) (node (lf 99517413531813) (lf 12839492372788973043740) (lf 3244363) (lf 8707854071681992327180))) (node (node (node (lf 13355901063) (lf 120957017227296) (lf 13355901063) (lf 13355901063)) (lf 1515671) (lf 136905372803241) (lf 11543969816)) (node (node (lf 14429708439) (lf 129755660517446) (lf 14429708439) (lf 14429708439)) (lf 581699) (lf 2007267) (lf 8265105198911463276568)) (node (lf 6375596047) (lf 1744981) (lf 3326221) (lf 87970057289736)) (node (lf 15503581351) (lf 123710025195679) (lf 3318163) (lf 90169483231246))) (node (node (node (lf 147336437276676) (lf 8707854084876131860516) (lf 147336437276676) (lf 147336437276676)) (lf 16711622809) (lf 132507057873125) (lf 123155772080156)) (node (lf 828750302635278484) (lf 581641) (lf 16443547829) (lf 864785697058848798)) (node (lf 53330676293663) (lf 6510272597) (lf 3326235) (lf 8781641045777941495816)) (node (lf 1044928033423917192) (lf 53332689952801) (lf 3359091) (lf 122055320911886))))))
set_option maxRecDepth 524288 in
private def p17271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec2d3897711f20cec14e85b3059a27b419d83e305b210643c782e70e7516ce0ab830b06122174291847d0bce18242ba898702150a760ab829d10ce26443e5429d82ae2004166830b0612054c440852308fa179c2f485eb0bda182430585f70bbe15d42c185b30ba6157414e83bf010609141af895d02121e5c05389fd019122064c887c09003055c18587a310ba148c4ad847c8ff316140c245a78b6222a419d833d06160c244bb85a7137e1f6c40087f90a4611f444085ea93ab07ac12149bf80f20cec051821d11f20c2c18489ed07e61e3c23e85e90bd6182c2fb85a10ba60ef43bf885c8f1f148c478477f859a09022d3c97711520cec19e830b0b4e1e3c40089790ff1169e45485a70676233a2d3c97711520cec3bf830b061211f42d385eb0f461f04440c5f70ba626fa3bfc99500f60cec185852310ba1f043bf82cd010615742ef85ed0b4a11ec1208243083a08740f181e5014a2754440497793d616c22d3c30b12ed0b5e2da85a68343068c0d0827705ad27ee00b89fa933f267c23e429b86120a6a4fec0e3030927ee01081c293f303ac33249a9843a055c4ec45b1866222a214dc29b021624342d84331866222d24c8c117061226a44c849a3881a0c8c1d589a3079527de193834e93eb034c4b449f3822a056c4f8c3fd01d6061a4f7c5e90c1617224f6c327069915b6305856c93d710244f4c3230699279e267834a93cb0fac06f837a8adf18042b749e383a608b24d1c07b075610240b283ed013e0d544d149e181ca25740c289df8aea18242c046eb85021baa4eec051007201c22c4c5b50b11276e190847388ea11cc27449d980f6028a4ebc2cd0311266e4cd82810b3215ec08549d5802e008410c81c693a700ec03949d184321a624e7c2190de52736255872184321c82301c3ab0c060fba4e5c53f07dd272601e80f903e601da4e3c323081a0d324e2c4a50641270e17284e8938300e404449bf88060ef24dec27705a9256e184895a93370c2c4cd49bb9272179a4aec30912b926a64d485549373086435040f581ea099a4dbc327136b02240468041042926ce4ce80a28abf16d42af49b180a2251a2c2c5f70b0926be2c986090b3d26b62f380510c12164c4ce89469357182c2e849a98c1215d44d3c2810215269614086b48b5b16b412c49a380b20dea4d0c2810d6d1dee182877a933f17ac49a83bc933b0c2c10e899b850208224ccc4fb0a61264e03c8992932f04c41de499580f6264a4c4c02d1311264e028809e932304b4041498f828602224c6c02d0101262e4b685ca93130c2c4b94987850220fa4c2c1f300e5141628284e89307045403f80a912b115ee2fb857a9303101c3cd497f880e21124bec05705ed25ee0f3894292b7179c2f686090bbe15d42ae895a92e725cc04049798a4604e44bbc47d120e020a4bac47d12ca17524b9c90708f92166200840710b125c607c806e92df10f417b496d8bbe1692480c90105ed25ae0fc80f700e501fe019812700fd25a6038806f04f603fa4b3c16102c6099a4b2c5df0bd9193618f83ec8947128c190463781b60de22b0c5610c1215422e2c5c5062518ce2af85b50b9918c616082828c3300cc04045538c02154a13fc60b0bd1060e1cc863682fb09fc493417b82fa19340bd863482fb05f4318863282fb060c0be461784be096c0b645b78b6e186430b49638752057c084496184c60b6a4afc19d05b12576054810892b701fc001810892b304244abc90d0aa9205e1aa837a8c7709940b6463182fe18c20bdc17b030618ea404c805022a1e4a36cc2bb05b518e616284b08a6b13e429a42bd857a0b5a2d5c4fd04ad15362a685aa84db09b416b46058c0e18120bec17d0c71180e28985308a6b122c29841738a6a180a0b7c16f04c605ca2ffc1870bfb155c2f2c60b0b0516a6271852e8ae3048c40b454f8bfa1792283c4f704e6141a26dc54f0bfe136a29ac6110b5108d625482348893077c254844889ff13fc12b453382460454404423188d211f2117c5130a81069e1178261046104fe09f81a6871f1b641c786d483c306c40f044338bee15c2217c35506d5106629a84dd0a650b761aa837883b7076c20c8446820710bc26f843281fb040c12f80fc85b30b7412d82d892ab010448249538276254603c803f0111253e03c8211065a0104045494d865600fc0a3808885ef0b8417b427d84fa14321b6c27504f606921b4c36909c20db24a5c4dd09ca0d9a101c0d7020107fe0ff825d0405142e13e850a929309fc286494780f602824a2c40b07e1250e01a8941810224fe11f893d8aae182c2d0493b80f6027c050807100de037c161827b1201241603c8904927318242c949378ab624d62fb85d28b3713e4274454b8a96166a499c46d064124c6266846d092d16563058594925f088c04b492d812e24264848594920700d448180809257133c1a7492988d60884103492789e61422492c07100de09ec0fe492384ee0b6a490c4bd08f5247e234847a923b03940c3491b809e025a48cc1f700e1245e19284cd069d245604b830b040d244e2aa89118c121582487c0f104cd24363048574921715dc484c60b0ac5241e2f685df0ab92416193808a920706e42ac858f8c02163a05ec41f08f502de05b80bd005124060eb826691ff077c22548fd83ae111a47dc0d706f107060dd81c10051) (ReplayFast.packedGroup 6 0x18223c4c789040d1e362d9806c8f1316742e24787808e24ba3c2c12301051e0e272837a8f030894103476380a217923b0c05d043a0292391c1b100511c8609a803301091c7e23e831107791c761b083ba8df3015c03846f781520432327c02d0109191607989d28c6f10f4258461187520eba307c0470129182e02e80a48c1311a410f82088c0f088c2f6460382be258c300c009012917e62338223093d17de02e896e8be3017404f45e1812e002c10345b580a224ea1d7c033075d14ce08d853285df0b7c17745ad8c0e16b22cec5b50b3916462da85908aff16d42bf45738b6a15ca2b4c5b50ad116ee30585ba8b1b182c2c645d98c22183a2e1c6110bc1151e30085468a9318242a445c18c1217c22dfc6090bb10c4e2e083128b7b16fc18945bb8b7a0c4a2d7c5c3062515262dd831284b316bc12c40158a9200522a3c547002917b619e891a88370d6c31b42f385c20bca052c07b0149023603c808c811f01e4047408780f2021a17cc2e105f10bd617082f485cb0b9420d409f80f6027a045c0790115022603c80888bbb17dc2ee43af823602a44ac808485070ebc14145e980ae179607985df807601ba2e8c5df0bf116ce029805504cd16c603c832b131d01de03c832b0286270203ac075002e01da2d2c5230779164e01d896a8b0f0c244cd41cd83ea099a0e2c1cd00360712050c07b00b6089c05043ad84de0312198c35707690a0e1d684e88147028c19882828aef07e413345758a9615f22abc60b0aed113613a82d485db06342f285d08507237c26388d48487182c2ab41a184f6099a096c40b0699028e051889481eb0eac1e640a39152028c19e87f0814704b42d888a9067203d408880a30506271c09081250f79028e03d840b02ca028c0d182b9034103d62d8812d11520ce407a88f50672271c185824305da11f42f386090aea164c193895300f626740518157089914c628d8542889b2574416426d8a4611f2121c9c706721f1c185897911d1053601681eb010224f412140f58b6204b420589ed0b6204b422682190d42102c03d8165014608a40d0814d013e016402d8017003e12ac4a28155102e03d40d2826d01951136454833b11f216c4096814d02ca2654454833b0f1e1f344c4878687d3102c1a9414d80f60594051840b06460eac4d1835107de0ba4162822e825b04b4454833911ea22a419c812d029a219416c8419059a128c47442ed8a4623a2173c05113a50a6e03c894c829b053408b85b1029a04444548339025a0a0c090879e829b04b42d888a9067a0ce414d87ff06720cec16c88f706460bb414183c307e60ce443282cd07d2133c180815705ce26c40a685df0b0e275a173c07b045212940b8832101be0b9c325430180f61132176c33906760b6447b8865059a1c84267829d85fa23ca0a6c2cd0b4a053214dc9e90b6105363c189d511e504b62d888a906760cf40a68111025a102414d8283864e01e44da412d82220a0c14e812d064e0bb4094813112a21f42176c12d064e04443eb813712a21f3a096c2ed025a04c43c642ed8fae04e43c4429d822201ec4db829b822e0494090879c8507044419183ab079e0f3427d82830c0614c4272853d13c90a0e08b87db00f604843d1894d023a20320a6c14d053622a419e82831006106416c82cd0bd90a0e2d9814d8536053414e88a905b20bb42f4816b05060c022d3c30b0612148c4cf430190d20c2c2d38301135a11f22f4c2d900f22654051822905060c022e9c2ff0f090fa616686be86030c0417f876286030fcc18583090b4e11f42f585f70ba60ef417f876085db16c414e814d06020bb416c816b05070a0c1f444a38a461b0a1f4c2cd05021aca180c32706a201e418042ed829a0a6c176430181460ba404f84ab076201641bd83f085db01e4185830910be21a4291847d0bce18242ba85931366055c4d3429b86020b342d88409075605341938079053a22a416c85350bd20bb41f580df02ae16c4166832705020a6c290881707950bb61f484a3094e192c176864e8bd301e41f7862909450c0618085b391520cf43ee4535864e0d42180c5b108120eac0a6832700f20a744a6835105b20ba40ab853510d20b3418089b10f0a27844174535853a053403c83ab0b621024193835105d205a416c830b109e0b3418080a1002e008401189050642128c23a83eb042a205c1e585210a6214d423e84fd039217a40f1860b0b42090a180c4a50c520c82174c0a309560fba0a6c2e9029a21a41668300889b027c051802313890c0616c8153139d0ba60a688a9067a200c45485b1053a0c0416c82cd07560c8c390807b059a0864322832109420ba438f430190d2053645485b1053a213c0a6830102ae0b340a982d908321be429189910f850c06166833d06020b6420c844d0b6517b6361844d8a461fea180c2cd132a0b6420c81530df21bdc29184cf0f020c04476414d91520cf43f887970b6210241d58323109e0b3414e830b00f605a416c8721099e0534290847d0bda177c2ae8083043219141908475094214c429a871f09e61c74391844d0f9105361d583cf079605341b1880106f60faa400c07b0946086432247978b6210241d58323109e0b3414e88a9067a0fbc16c87f100f62734052802309461c8239dc36509d211cc17283208b67086439245a78a46217a14ec5b11152)) (q (ReplayFast.packedGroup 6 0x255e1a189590f0116b61d18a6512ae020a04ac09502110136025804d0b5902561848094857b10341e640f784f20af206ec2c300de01c406e899f01ee074c1334aa1862e0d3253bca7711912a7e4a4827d00e92a761d1828114d615d450f4a9b854a0b6254cc3fb068d2a5e04c89fd048109ae11f826b04812a560a5891c952706ac494452d8a5a13a2545c3ab15152a4602e8a8f843a251a546c05d05ed2a2e20483ee81cb03940f2806695131e1c1118a868c1f0d043074a8793fa08fa48ec04112392a161938952950710141a34a818082083404549a987460a04535800f13512476106808e825704ac48e4a1f88d6287a53fc0e7030d29f623581ab093a29e41034a7b86c21a9a280c12f0105076e2808367018d008601081db05ed29e62ce85fa94ef0bf44524a75868a1c62539c039120924fe49f808294e30e8c1d74a6f861a00441878a6b050229b62be854b041529ae1408125021929a60a0808694cf04c44eb4a658246042249bc9370105298e10f8096885b10b421384e894c3289c3904a5f832617c252ec3f714b70ccc1a34a59866a0ccc4624a57839e10e620a843894ab0cd425d834694a7134430ec325069d15ae30e853a892f10ac1968211092d093e0e381c50366093c274431388d20a0418985af0af6152c086800f0ad5294619682130119293e028899f132929361d181190211292e09883f9074216924d4c90d1272042c4d482049483131c234834713df27bc23d4a3381be0de224ac42b092925a603782f501ae25a23eec7dd0bad256e0b285f0925b04bc397ca3301051c9619388f280bf017c496471b8e5e0e5c39447198eea0c14458471785c20c8238ac05d05e91c4e06b837a8e23098c12d81008de7005c4ad46ef804a0722307c15f0c1d0a5e22d82f685270cac0a5808e851f0a5c14786ef051a1bca147c297051e0a4c38a46f1887a12c4115805d06f20be214bc6f10e260a5c38c46e58dca1c9438b828d0e351b963728719052a1c52372c29105321c4a371c30505fe227236fc2ff11451a8e06a80d100511a7619b80968d37079c388461b883e1eca301c90d12220d0430145d9948202a441143878d3a1a6c1c386a28a73143c29c85250bb2186a1cdc6e507361b7c1cc86e287370e7c1cd87508dcb0e141c4838b0dc926b619b80988c2b13b44d6454d8a9a1852524c05f05ed291e02180c4948b02ac0624a41904622444618a410fd9290e0548a41823a28fe46f89639216258a51ec361146928ee23383350a9128e62638346946f18040844a35826a1c84519c937077528c602b82f4945f0b0c1164a2d864e0222049c21f048216842cf85951222024c4d94a2b822a020a06ec0dd01a601ba3ebc3a30fad28a61b0879e944f18cc1a34a2581ee243e12580c48ad711a4105449981ca044c05480b50ad62444486890e892b125418c8498944712a40ef84468a2f00a40ec82668a2b145428b83209443005c01081ca943f08841044a1d80ae25ba483c035083e241a50dc323081a0d4250cc05d128d14e6287853885a30ad41684a178a26150a50ac4d114270c941a54a1187560c82507c0350101240e20f8902941b15242f3847c8c9b19341f582c70a81282e01f8147011d282601685bb825e0212082c595048611a42dd808301020414002820a940f0c4c1dcc935077128162738476940715a42e64a0182b202522c8c4c308d2107c23d89ff0b2217ba4ffc1ab0371241e23d8907010127f6488859e93eb087c4888939125e27a600589b293b70b844ed49e18882099a304c33d0c11176e2ed83dc93ab038c065416982d2027a4e9c46908f6273e4b285ae939b013c19e8094927b03ac49e49c588d216ea4e0c993058626c24dfc16b132526de1118098936b087c4d9c469040d16d602b82f70b6a0bd2497c343125d26b61348502934f099411649a3815225da487c047121d267e4fa806e933b0564307493d808e24f24cdc0df06f9248623389208aef07c42bb49918ae60eea4c7c33f0a9115ce2b985d690d30d8c43449898706061a3ffc3f90ffd261e1d583ca92f3096c0b8497782b60ea4084496b8746056408489df030d1f3e1d181590f9e04224adc021039125664848098929b0e341ca8186928b0b84499493d82ba0ff447b893b830e16142b2492d80c2099a47bc34111ed246e07e8658921f05644ae809491f302a405a48f782ba0252401c04f067a056408a8803012923d6194852b06ca0f42479c039011115e619682110082023a27bc56f0af1033e27b80ce91db057c1d748df8682057c04c4501818a140406348d582ca2652440c0a112ce2652434c47108de13a2433c0c5018e1404129478188d606ac3c04283850613a423883208bb716ec2ed463788da132c31b45618f0e158403342738682219a067c2730a11032606780190191219e0af809490cb1554488854e90bf055c4c945e18aba15542a589110bc120be3fd8074905b153c2b182430105200e48980848a9f087c2f642598a9e0962400c03901151e1e1a18786892f11b426584968fff0e841dd47fb81f2243a3cfc3a10f3d1f762af80848127002c04947db80ae01ba3ebc0a9023e04223e8c0d901ba00a23e7c57b0aca02523e4c01f00dd1ef60d582068f4710f4179479f87ea0eea3cbc21f0f1e158c04b478f8b2a11a410f85bb0026081a304c21f125a) (ReplayFast.packedGroup 6 0x139427382670ff601d42bb827504de288c1a9852f14be085c14486e5055e18463d388150c2222325a7c7ab009e1e2a5a6c05104552a1e543809694ff0ff453f490b82be1f5c48589cc96970e8451e4417895a077c20b4b49859a2a5a214c4290b9d268e10f89a2968f084c14946018aae244430043cd88120f32246c48d069d2d160a289508e3f119c25e826c8d9310142638a830b9226ac13f871e8d8b17c41a683e30e291a661ef83508d2b130419a83468b3b0b6434c40a580a20292237c88b110e1e9c3f081231059072e021824d0395035606980d5013d0b9623782e489eb251c161809e86b704ec47940db86b6036c05741f9918622941b8859d05fe1dd407980750cd207e41ca839f0d8a1b2427a85088b3b22941be80e10bca174a2bfc6950d2208ec347410d8afe16740864b438a5e0ab2082c2430102001c0824b418aae042259fc43515792cf60a08578967700144944b398a12118259bc32d12a529460a08a50966b11b41948a10966724a411089af935e08fa598c20f05592cbe08a882c965b13244bd4b2b859a18a2594c03f028a0312361c90915811abe075865c852b1abc35982950d8527f64fe877e94d70c441df4429921a29aa141c429050528ee371876a940b0c1459449f1801a28ea4b9c58513e1061e2c081868a4314844b9444789ca281220bc417088d2ca61818772964f0c1c4574b258b7217741ed4b2386c2199a3d4c2ff0ebd1c8609a87210f52156a590c03501092c7e0ab8610963b1ecc17e87aa9637208417e88189633223c17e8886962f035c1be4b158f5a29b617d87aa8def0ea408e8281035611ac53686f694530bec42045758aea1e4c01b87a48aeb00d4019880e820f15d408347a9926a28a23d0c7a9022e1e82589c161130915c609085709623034c0b8452d8a5214b2474c40511d1137e26f8476961f289c0404b0d84ee03fa526c363015a031a085c1070216003c188820a8c0305643008a4c9617099412e80fe9613145c0ee8266821b0434007820a87a30c7c1e847fd866a1ff2583c21d0f7903d620480f48c2b0c8c30a45fd8bfa02120f0c05b03c116ae21e87a3149212bc219837909ca150a158c2b10b560aaa582c3410a910f861f084ae960710c42314b01926a0efa02fc05f06ea0be257fc40d06460f3a012c05700d9006e012801b01992b8e23384bb08f917862f08080934702042ae85550a9624444d1413f81e604fa4eac97702b627524c4c03b01bb01444d880dd1329261e1918409130d26160288985007a2354571437f86fe262257ec115030d2bee028891895ef017457b4af980a22bde4c2888095eb02ac0b84977822a25da575c33515d52bce3198a0e94d301045344af180ba0bdc577ca1903be28ba05ac0e9023e02d2576c0ad06cd287e1408a1e95d7119c24e4ae98a9626ca534c20d14d12b9e110846b088306ac3c4416385ee17c4220816302c220be2bb882e8a0b099c0e6850508c12b96291812507792b8e03d82e1143217c40b189670a2e077c20d82f8930b00f407c898495c3074c0fe4adf857208b256ec35511f60312567c4bd159d0bb61fc8a4b02620bb256dc46706761522094c0e7025128362918a0c8b4716142d149a9824a26a256cc51d050d2b5e22282f88407106c06680c704e2080a56ac2cd159d2b4e110820895a3078c0e44ac780822b1a38fc52302621c7a567c221048127560c380a713a9269e13189a685ab0aec15282d4959b08843554ac7841a2b1a565c00314992b2601c832b11e6022c0a582149317262c11f4ac7828a021a0f9c1f303da099a562c0d304cd0b0616082ae9587056c55f43cd82920f32560c4690f790c4e1d181250625278606f81708b27164c4f082f6957b11ac55e47618482055c3b04abf822e275a1ddc3a30775283623384bd14190eee08c83ba845308a40b580a4887f16442e78a4a839b07bc0e64129825206320f0c43f03c10f760ad83a907b925d6525852312e90826166811705020904104859e8bb70e841fc85da945f17c45178a18957b088424e4abb85760b5255cc0510072264c06e89b093df27bc52d416980b205a255bc35506cd2ad607982e685070ca414147ff825e1ffa559c3a90a91263e1d0846b131d2ac619a882491d30ffc4744aaf85120afc4a34a5b87fe296a556c5c10b8d25ae06980fe8f9f04643e74957823225aa174c07b05d123b611289568b5b048c2d64609875223b22fcc04f0c1109a625e85f882e709a40b94a6b874629aa537c01314dd1b7e18386de893300bc24c4a2580762892553c32d154d14ee15a853a94af113c52b4a0b8656282a54ac32b15292aae06b8816923300f448c4aa9897a127231cc3a107b910ce31c84ae802b10cc00a4aa78426022a552c3fd06e20ce41ee4aa3932a28bc4d84a65950618cc2804a3f844628fa4b4c03900ae25a24e1c5c7122217242ca821f134727a453148f78b1e165a306c04711ed136e26d860d0a49267e19082e31385245608989a291f3044c47c41e9806207a22c8c2df07420ce42a441e983d21642047c03f011d1c8e10f89148c2b10241a544fd832e01ba123c3a1131d05ce12381730c2913b617080610e4505d606f8174849313c4124427d88be09f2123c4ed048d094e27e825292b3034c0b64545858a151229dc50f0a75082649c890d04120814188800f0219))) (q (q (ReplayFast.packedGroup 6 0x1202284c21f041113fe18b83ee84ab09c405c825489fb018456b41358362071a099c13311161e9c09a881487a30c641e844f9940a22ba270c7a10242045441e4133826604740928794826704cc2b8425584aa138405741d5898e12f445941d183aa074205ac02f06c202d21d6c041145906fe03a81a3075a06fa0c3c1590c06061a271c521130d12ae2198a1689030cdc4e18a3888df16544e28221002626ca22fc15d04cd068602880a100de01c427a80d5034107460e8802888bb01ec499437d8be2027c02c837c80cf00c403342f185e2212222dc3e31335116658085ea85e3212c20f883281c3106c01482f101c20df2080c063020111561408894811f0514047445384c2096c0fd4451842a2412213c10d0bad0b5629384810a56267a137c40b02ca05a44ec835105aa09bc1bd43f192e6156a096c3270259023e1968213011d09be27283b104de0fba16ac3ed07e20ecc13741ef83ca07ac43941e183de07820c8c19105a909a61a1826885cb109c17244498a320c82218c4030e5d108e4be832700720d3c22d86f887b3100438e41bf80ea068c43381bf01890f5625d8aea873f015c2c9439988ce0cfc554439385be2b6a1c3c001000a1c8a1c2c05112e222021b6cb3f15190d2602b891885d7172430085c68507108c14142e58366110c17242dd897e2cca15fc43304550a3e25784330a6109f62678a1a84cf0d0c4db41f98ff215920dac3f3069906961798a4905b9068e00c87c8833f265402884fc832b03cc09e819e82eb06540fc81a5069205d41928323064e2a7c20581a301620da412881b504ce0bf43d941b586c206d2133c26705fa04d445c425184a22342133c6fd0e9e066c1cf86dc8347234412881a306e2231a0d1ca9f03460bf44104251898a23320d1c5e500a60df407981a3073e1b820fcc19508160fcc0ba832506460c9c12887b51176230c5a581f91045094619188bf032a102c19382510f72095e39088c684a3065420588c7034a0e8419c88270bca011402887970fe106960ba88a8834703cc2f286e700a60e2c1be8752832b01a41a9417d82722c82078c3610d8d01a603481a503c60c8c079836901e205d41938317043a05f415c82c3058a068c1f7811106fa065413e8250832b12dc49f82b082fb069403481d30ff501a60ba817d00d200f419181a501e60da4078831700e201440d38a9f04ae0b0c4e5837d0329095e02a8b4c832b09441c6838107261d420bec06915f6133c0d34069834a03e40ba8325062e01a40be8195099e099c284825711fe2c0a12bc4e709c6095a133c4e109ba095e389826f07d506560ba817d11aa069407c80f101e612dc1918327043a0654158825706c221bc4bd88b884af20844bd880e832b0c8c1b48325064e0c5c133837b09c2139412b852f04de0fbc161818f032a085c14482b3051e11ba137c4ab058a1502133c94904a105f60348323034a03cc1b48175064a0c9c468817d0892040c58d821b06c2099c4608871083e09ba133c36107ea1c843a2861b0f49086e44f81b585fa22e20bec1a501e60c8c19381b5056206d40d280f3064e15d40ba8323043a05f44ca821b02461f9c40e8609116d086e04285551222086c1b088268437227c2f687e682fb133c0d2817d02ea069407880f9099e01a419282c304ce06541be832301e60c9c23184ff06da0e1410d838684cf077c133417d81f2033c0be850909ba06540c782c302ae03cc1928327042e0e14144828f0c2106d6267854500d20c940d280f102ea0df419180f306d20c9c128845908ba033c0be81b5057e06541758385864a0c9c0d38217132a063c15942eb84360bac394425184a20e141cc874086db13e42d4843085d70e1439341b586da1d1c3a2874b0e1a1ce439e82eb036a0f6443e436d870a1cfc38587430e6e0f540da8884857f1c241c2870684df1c3c228874c80d3069407c8327043a078c03481d315c2133c0de823305720b0c0d181110f7212dc49f42518e7a0e243a441bd89ea08b20d2c17500ea074c0d281bd08be133c11988d5132a05841be839a837b05d40d281bd04de097c1be88d504a10ac63d783610f250946128807484df01d4570803d0b6601ba128c1d3034a08aa0dec07504fa0e6a0d2c2b9058606920bac97d00ae0bd41928323062a0c6c0ba8919007a2724037807101e2240415c82c3058a0afc128819b0816106c47d81c10052138427281bd0a5e0acc2bb4251862e0d4c1f78a23046b139c47d417582ea0c9c192821682eb09bc4be8175046a098c12d82b905860afc128819b06a612a40d3425180ae0bd42f4832506460c9c0d2840b06f2055427084e504ae2d0a11ac17504de25f40ef8251032608d2128c26f064617a41b4897d064a094403a82b10692114c0818a9f06d9114e0ef843d04650db61b687330e621154466436d87260e7c36a42b186a60db422d8ae084a325f40ef87fa82eb09bc4be81df0bd205d40ab82510ff60ac211ac23506a50ac602b8075033e09d4119896f03f9094612d82b9057e0ac4128417584de17a44be805705ea0c9437281a712de12a40818353153e102c15881750e021c14381845311990ac612d82d3057e0ac2372c26f12fa17a40ef822b04b60ae415f825184a215de147889484df25f40ef805705ea17a41928323064e23544ca84f502c20de40ab898509c2) (ReplayFast.packedGroup 6 0x29fa391c03510ca0202280c5011085059e0b389ca8e3b0bec45a40e585f61db4421804901c910c60978430857f0afc25844f789ee1f5a33ec35d015d0ac61b482b10cf91c4e126813d148d1c3612185950bad06f60de89468ddf055c552465187462b9200cc0190ddd11c6238865086b30d641bb440f881e1b2a139c0a904e5014e02884f500a504de13f89ab0a4609b409b8a6a8deb085c37a4703829623ca358c767083e1dd2351c4051451194e01c832d154e05440444273809e09ca328c3b3064119362918894821b049408645ed8982234a23ac3b308ea0c82085c5570b2a042a094c2cd0251122601c8079137e0a6c02889b1045a278c12e81d90bda01b2101c48904051136052844c8c97148c4cb46498c0e088c4fe463b844226ca242c2cd1129068601c81a0803b0074242462b803a1ac2314c01d0fa1188e00e8b088bdb00742f641d1803a074222ec01d08b9038600e80e08bf3007459a4283803a0a0a28ac01d0a2917ae00e8a108a2f007428b4321803a0c8205bc01d016d070600e81c08053007401440bd88d22b044dd80bc8987083c24a40bd898602f2139c96304e5174e10f820585020ea40af88df0ac6155c2ca8205021d003e2358221153a0e8c537800f0f110816007820485870b0c31d8232850f147c143431394de0c4a255c5f31579067e25584ae821b11ac1d18281021a067a2d2c0e9100915de09c85a4844b08942bb87808a9b08840f285ea84a70aa41294531844a26b2297ca61061228d2224c04f067a1f3c0018802881b280c22f43ef86de28c21f3c01d0a6211242a143cd80f6069a0a6c4c502990926292854d04910d9e2e988a48677185c4b5431f850217e2171c37b01be0fba06ec31f0c9901a603480dc85c301a45274095822a025212ac2e30d45067e16f833a80d3067c034422787560b82068c0d104a903d619180f483c3089c0f0431d86b20f9a18ac11513a90bae48689a880bf097c02f42e186460f3215ec763131108be1f1817083b70b1c117419d84421c0a061c21f0fcd009e19e800480470bf4466401d833a007406187f0803b0b84454801d0046037401340c385c222a4061882d0f71067606187b90046045442740c3833a22d40618725004629cc54d884f057a18a441382cd112a052c0ed88be857b008c4278315168a0b6459588948547101417541db86d20d843154023804622d40cec2e103370bec454413f86062332061c2e1018504860a08a2c8187009c454402385c222a4011802785fe1de2011c2e305c2008c090840d08160ddc09f802706d20d9c3dd87c703b6030c27d8371027a06743248653112a0a64325413f85c60b84090840b06ee103401188a90f7222fc4638a8506e2209c1b08650804f2a1403b83688047009c090819b003a008c0374121862a0d32013c31d003a009c09088950a5e2bfc20682bd0e1a03cc06282a3027d14be311807d0a5e076e00e82e3004e03cc0ed470d863a0b8c1b4836b09f62bfa15ec31d062a0af2090c1210c450256007800b121a244404a470b84be25821ecc3a3023e0f62384c0c915da031204ac15901291c1e39088be885b0ecc2164705860e1db2381c21f0fdd1c061a0839d87421e5a1c8c4bd056a088c000894082a709ec0a9438f859212dc11e857e809b12f40268ae286af0e3c1c8839d0e550aee1ab836685730aec15c89d88aeb11a42ba429f853e18c20dfc03b037d06660cc89bc879f0eac1e746fd86662a6208dc8090236044c3cd46eb8c2e2aea175c33705d60d1a257c46d099612ba103c3630e75001610f89a308d2001400082071212298a373c9b103a62a8a340c55d141d054e0e9815287a306a456842038d020f420e5c96f0f46005c101401b849a006c0e542b3849a083c15946e5866e2c3a370ca27141d1b761fd8633810218cc51c406980d20d4a36ac91108ce1524006892e89230204489892e890b121424883208d87051448e41cb841e072a2bac575047d1ac628a899887cf0f9c519455f9242179c2f789110abe24bc00080808c130fdc53043e583ca18221dac35907ca0ed2307c60f02be0ea40548b410ac502b605686b08d6f0dcc17c46b180860524126836301991a8e1d883208d030c7c47a88688cf712fc0f58a888c7313d40b8461b864a24c2030c061088a0bda308c22114f917ae4d78a92834b10f40d243b9877217aa304c4bd15111806193892a8bdb1a8c07f45e388d209b22ebcb3b0101171633a8681047a19ea0f8c0410111054e1618ac4818f031c065824d02a5014e0f8805500a620ba0f8c06f00e207c43fd433b88d60cec2e245c38152255a2e0c4670686171205ac0a9016916ce08a81590ce516a60ac81170dd5164e11689d88ad70fe431c4069936201a41a64511864e2a0215ac22306862a1a026c3350bce17042f782d71222088c134892f0132090413582b513e20f5c02685110ad5108619a8911044609a44978099048209ac28782b513e20f5c026856a882b10542f185c3084115de484869c870f0e1c04045758b4216543de428d8d620a3435b454f843e1b0c2a7457187ca14c2149c53305261e54089879c826b00f409a454589021faa149c119023e1e42043c039010d029615d82b9014907b601c8292826b07b409a452f8a5e048c08f87988a5f1f0c08d882a8a5721141ff88aa8a4f0fec42c452187ee)) (q (ReplayFast.packedGroup 6 0x88c1b081a70e69078643683a1115e040c262841f0cae0784185834108f61f942f389b112722c1a0dfc86d11560e8444e82df06720de421987e4810f03cc09d81bf010d0de619c82df074226c410e844083c321b445784c5083e274a087c4110e5902063c7821f0ac60262001c0810006231c53684c705f6043c44f408183c2000c46388ab0f5a227419c8081000a1f92040c379010214021bcc33907420de44368081141d0de616f8af91166119c1c985af0aaa152c2eb41e18006231c3d688ab0eda22744c680818aaa11a42c84007962617c2001c1e10102231c0018007048f131c1bc4007898e1ebc52e85c7000e125c3c54007898e1ebc52e85c70b920fdc1998007074212ba003caf7048e1eda001c1e10102131c46383330006001c43786e10a560efc3b18995163e2072087ca5d0b92090c3c24003898e0ccc0038003021e0efe00287e68007131c19988450a56296c31985c90006155c4bb41e18102131c463833303c21ebc1d0831594ba127c2e441e1918e020419980070ede00b436e4007898e0ccc1fb83a114ba18cc2e480071389020604088c703c222ac3d6886d141e155418a8a1d048e22ca18ac86d0f5a22bc0d583be83c3020402b891903c10a6626186d483c30204463803d0f5a22ac45784c503c2210c28083f9086215542ad835f121a161449a8a4b11120c5414c881a862b093418a42998e421eb20f0c7ad021e0782040c8c701020fc43d6876d053221b402e81e50bee0754547894287e307fc08188af10da13142324081918e020414c85f10f5a22ac3b6884302ae140409783f08103231c04082998f5a078621687e481030a64463805d0f5a22ac0f080810742156c49a83f50e4215dc40d88890086093409e841b05f210d421e88b303aa11b2274c76d0fca183442144cb887a1d32124c4f10491130e13483d704cd12be4e284110ca906e60f3841f037112ae1fd86e086fb266c1be449f8c5e271224ec469139e178a24bc3a108d21c040068b04892b264405a449389ee02d2236c33f08de12aa20dc41b15ba03320ccc21f0ae904e609c89370aed0296052819888cb107c34d42ed859a0bb2230c0470e011106234844088630e842184247897a119c3178246886711a40d5821f0f1104de09b8562885b0d04002410f930a043c350442182b22afa1eac4810fd10efe0f38902809b172c02685c682531dfc2d181288723088c1ea42b791ce101424040f7807216d2026c04d12da174407b4259806a101c37241cf8822149c365404b897a119c11183430abe0e4449782690c0e099c135849d039e295c02582b704b10e3e328838d077d0de610b86a086af264c40089c1021e05c218dc2670ad21702172c0f30e250a9e38685f284df1b8c3b6423788d608dc5494239834e1aaa11bca79093d07d61ab842c826713cc0998378839b017c0d381cc83c300b43b641cd916a234c2f68acc82ab15fc0e6838f02a9073635f82370d55067e15382d881ef12f421040c78086031a04bc95b04dd017e04b80f70856132c02f81f708ca03dc04b842b00be07dc06786f31231017e38e805f1475055611c86a48267033c49381f50389043e028809f09ea01ec01e825f01aa18a40dd878c81ef1cbc02fc097051e03dc21e84af0a26132c236843308560b94087805f039a118406784f30de61adc274410f899611b421e819e81ef0a3c265846d012e10ac2498329063610f425784c30866125c172810f00be14f40e68461019e03dc00c86f305f20dcc28284ed008604cc0aa85c4821f0a3c265846d012e10ac249831b092a10f4257843d0866150c27284dd021e10f4219805d03c20be4378841b04be070459c44fd8c8618f411b8640885b1c6c36b43b5876a1fa40ac8846876b057c0ad87d287630ec421643798a0e142c0e242bf81b600a214cc70509f10a5616383e685231d0c444428d912a0a54146829105321ab2147c13f1169077627d8ab6812f025c0ee85c2812f025c03c832d128a11b414784cb087a12bc21985710f450a3e39881dd0eda1cc418384f883bb1cc40ee871d0ed61b8c0eec09700f207742fc832d128a1d4423684cb087a0a3a0eec74b0e62025c15f81dd14090afe398809700f20cb44a2805d06f228120eec079065a25142368637099610f41bc81dd057d0de621e84af05f2146c1da410f857e09941bc84fc812f043c04b85c28e9b018415f410f8e9a043c265846d087a10cc31b806104551d362fb810f812e1cc43b68097164d026e08780090135025e39883050ece0c0c182874f0e9a00d43a587310eb20cdc3b98637043a02042aa891112de011404b47518e6228123a7c74b0e6217dc502474d860a1cc43ab474b8e621c743bd442980a2028421486398c72027a1bfc55b126a16142aa85bf025e05741a0837f0ffd1d262c185810aae244451b46038c06171a3a3c30311811d1618188488b871c7444e456b8806039c2e1437f86fe15aa3a1c303111d08163f3888b116e030c1024741910e227c1ec88188e6322d43988a1d027d1cfe50e873a8497092c0fe473d90e21824407473b86061faa39cc30311711cde50e873386061eca398c71d11511cbe38e872b913a0c0c45143d981520f62214c05109ea097c06a81fd0f1903b6021824d027a03b452243d988520f620e8c1d103f91ca603a81a300aa28940fe47278b0a) (ReplayFast.packedGroup 6 0x3c147826e835f001c01c88b5041a0cb455381ae841b22d446882fb113e100409241e385f6227a003c8b503c608343d782fb113e001c50c814310de087459688b8841b078c46a88b5001e12dc15f80071432050c2f8821d05da017c52c820d0e660b1c596873c85db014403d832f09aa12a425282f9063a1c5a15fc1e311aa22d400784b70ec629b417d88a110320ccc304420d80a213d450c89e31569078e0f187af0fce083400988bc841b22d40f187e7066e1ebc02f800511a1078e3dc87f1057e22d400781e3096e004c106882483c70afc45a803b01e609bc176802511a6078c43c42ed85f6004c45342bf916a0bec15f873f0fc50b1e1068820857f017c46881bf11690a5e10f809881e303c450c428f80ae0a5c37c426f801e136402f84d6809715740258554847310d44be41e9833a08e20e6c0271139003e0078077116a066c0f48369117e209c1b086c70982131c040805f11a5003e00781cd0f72017c46a87f1048f004c46942458606232a0f1c2230982283c4a1855503c624440398045125d08361b084010a5d07a617d85e91151073645a800f11a223543dc87f1037f0cdc00241b785ea008415f4163802622ca095c52305be0e8c2a485cf071d003e001805f02560cb4479835b007201dc0a08163036e03c400788bd09822b32007c369001d03c602b81a70be228bc0c781d300d9003e00781bf098203c20dfc3d91125003e5588825001e20520dbc00302c604ac19688f3028201dc0d7c35b03530bec3a041638006017c095832d11e60504444807706b622cc455881b01522a72095c7b90006017c45a812b051e050c17d88a71142130437e870d0b91050e028816282570734001411d866e1ff2009c223068611ac38685e10ac6004a082c0a9023a28fa051c9df0255000e00188d08103130426488cf143a2322001c003118e06bc0828081028622d40db82fb098e0ccc0d483ff14b6172c2e385d10b7e0c1454a876b01460f7402e836f05f210d421e8abd0eed06a654a84c714521d7c41981e503d215342ba8849109a08740d441b7916a020408281af0006231c0a1830505f6131c3af87690ed6296c2e5896d15221dfa0d4c05d087a182c17c84b5058e27820a1c29b0352210c274881b0ac6155c48a40818006041419581af028622d4263808103e21de443c81e505f622a450c821d0ae9020645a88c706661fc41d4815f0101041608288b5118e06bc3bc87b905f62634454855d00ba28142e88a8d12de10d44698a8f0731012e4b685d11222012a0d7c003037e01dc0d7832b06ae06bc00181bf152a01dc45a84c7118e0ccc1da820d07fe296c1228481036d09162e6858907fe180c4eb87e0841b1f4c1d48080839f12043f041bf835e22d4463833305f606fc0e783fb1472171c2df820d0f561e6c1f783dc841b0ccc51c85c9048600f404181110236093420d8a31145628a20f0c2fb0e6e1eaa0d4c4c70351073e45a82fb035e041400388a8820b231c45a83fb039e0ccc51c81050b91073e240878a837f22d426389b8835f000c56481ae836f1f4c08b87e0835f091c45a41a982de0ed4345413b835e136a043c3ff010d043e3938564804b07dc0124003918e000c4588a75117622c419982fb114a043c3f6813b109606a446480f7143a1ed446784c114c906a618188b0827722c417d88a5021e1fb402b88bb132a13d40b08303119203dc1cf87b50e42208a087c2fb114a22ec1fb83031192287446786950b8e2444497800d131d021e2068694802700044974003918e000c00984c7021e073c26382fb113e06a409d80870fce17c45348631134a222a09dc4c710de04ec2ba81e50edd06a610e8a19018504ee17d889f07f6120407b87e6824b12043f140a383fe040c051410f918e0e8400984c706660c52072c0f7143a1fba051c76708ca1dca043c3fb0901004e00188c7002622ac04380e50146210c1fc846904de049409d81d5021d04ee02e876d108622ac1fc8041082203ac1768889041a1b5c07e8145049a06a2092c8ab108611a41fc88af098a043e4ba8889041a043a051ca691112049418980a3143217c410e81570b0d039604380130eda22ac00188c710da0fc409d84690356039444e85f7116607542a640e58eda210c0f2803107420b7c19c8049087e16442de8547111215442c580a701ca019c0db881b01c60914594413b83ca00c41d0846903560bfc44e8a190be2017427a821d02ae1ef42cb85990b1e15ec0db87d7048a206c01f813b035222cc0ea89e3067e18fc57341a9887a106c17c408780261db445588c708c21f92009c003118e22ac1d081bf0026210c04387e50352222452585cf03c216fc26281d5115e28744c986ef113906a6028803900f22b1c40d8993136218e40ab821d0c521f5c0d48ae90af907862348974810f22ac42183a1068205740404013874229a444480130fca001c57c889d014622cc16f8a0c802729a4444852307420d0400984c503aa22bc50e889d010e0b7c1fa881b06c211a4503401394d222240f08013061e09b42f3893913690786534849d111106fe43681bf10860784185889d143a03dc45987e502ba23b2185c8ab10860b7c19c854f0fca0dc4234885f0bb50786455884307f221b44578103098a107c2088754837f22ac0df805703c2287407b85e5116607543f2881b06d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c17d87e30fbe2bcc182873b080e287452a87ee809b0c141a28007145100360df8003860a0d1402680030342001c1378087001a287407b80530fd211a43e98a5b13de172413f823109de03942e4859504fe08c42e5896d08de18ec56a83a1074e0e9409d400d834200340268130810f0c140018345000e0134137809105f6021c0bf81cf024a073c182815f143a0ada0e7c3051452287442e852110c505fe0bf88e90901057e17d88d70d461202043c00d009a06840018087039e057c1ff848082bf073c54a815e839f2a541a28305000e28a450e883f0ba6218a043c1a1001a2a5402681cf010e057e0af888c839f0134137817f868a0c140038847066e0cba006c04d04de0684001800d068a0c1400381d705f605fc0e78a5b0b9216540f080e50fc626c42348b0683c30bec0bf8a5b0b92165454941d7860a28a407b87d2839f0c143ef80f710d505fe18287e901ee2282006c17f01220134137800305f60034092c3ff02ba296c2e38911135a0c140ce8a1d024900361828345000e000c5148a1d109a0c140018345000e28a450e817f009a09bc19b8345060a001c4198225001a082a0bfc04d00060d141828007108e0bec4508a1d02fe23120d0c003009a0c143d88333070a1e6c1378a5b05f6172c2e387ab0ba228743db829906da1e2a098c345060a001c2638a2905f6228452d85c90aae06840f18131110e2b1c48a88188343131c1a28305000e28a452d85cd0b120ffc17d8a951586221a001c04d060a0d1426380070e66000c29381a100060d14182800703c1000e0018305068a001c195835700062a5411481d707fe073c2638a5b0b9a16241ff8ac284530d141828007108e101c1ea41a1881e068426a41e18a4e08a2001c30500720d1400381e10852135400141b98b1a06e20f0c74707f608a20ebc305068a0a42098c405098e04c2026c1d703c20d141828007071e10040268ab905f6131c18287ab143a1edc546833514aa10d41c84313860a1e6c07b8a28809b0c1420084c7009a0c4c02b82f7086a1204072833514aa0e462e585d115790136182878b14da0cdc50e8a39009a1eda1c7c345060a001c3d7897f05f6227c02b8a1d01ee0bdc45e87e7086a2954556839086270bec09241d7860a075c01e834505f60c4c2da872a8627078439c840104510a46003874483af075c3994229860615120ebc30500720d1417d872b00ae01c417b81d7124907861c2831303c20cac182870300f20cac2f58475060a0e3c02b8a1d0522131c39d822913620a1425284550d690a46182832b00f217ac1c78a1d0e8a0d140af8290871f0bec18280391452221c16684c702be1f8c47989b100da129435f415f898e087c0af41e1862607841824313870a0e3c189415f8efe057c2cf438f871e0c1442684890fde101c2404239912e08e456a43938efe08e64fa859e82ff08e40bf438f860a0e3c07b897d086a213c3f8817f89760cd411183910bf6174416b85690b960904133817f14710e3e17d8a29060a122420387e3009a1a52189c305071e29b41a4831304890e3e2638a6d071e1eda189c38513020c4c3d9438f866a0c144be84350c221e920afc9111272057a1c2c305068a001a1bcc15915f90d6e153887a86271a542e585d109820cd41108abd1482113c18943398e92299a197c32f0df90c161828778865f172c2e385d10533244414c40db81b613b2123c24711b104c636481310b4d06b648f823109de18ec55e81ad082a10e2033c04500cd012e025898c862b105c19042a783ce0a9a16ec4830d2d0a9e0d582dc846f0a9c11b43138982262c34a410b81d6042a187c8b70ba6222a185ca1f011e20e211bc33509820db2105c22115ce08dc1eb88ec821703a440641078ec20612004c28102b2042c2b18a0100160024083820a85eb269c31c4203828e080c50541cd88d207320c6c111029612140c642ed82b223b2173c28715b21c5a163c1591276267215fc031005e203a112c84d044a20ca141c07b05060dcc38a41cd82320e8c0e6428f95de0be2137c345096e000a136c2430aae2b2c2dd40a58a3a0292123c313112d07360e6864a83e70eec2b988f8839b0a0421341af823e183a0b1c0eb1235057e4f4869c814b147c190406d80a21134052806c828712f438f82230bde0b5c3bf411d897a1922068c05100f60cb44df89b111e6194c11689e305ce076405b40bd80961862007c03d03e601b2003c00f000e2bec1374007801e001c03b826f017a0bec1a480d10f5502f600380770f5a1f940b187e5000e01dc3d6826f00be28740e688d081370ea40af809a80a70ccc08e400f800e01dc0078053035e1e940a180770f5a12dc3c58337017a1ecc50e87b70472184205ec78b043e06ac3d681e7017a0b74468805f0f6d06be02981af0287050c13741af80a6003c45a81af048e1f7c0d487ee848f003c02988b5048e06be25b805f143a234423481bf0fd6241c3ef41a99526152c3404053800e01dc58a800f096e014c46a81a905f621ac4508333095506a60298763103623544568b1f1329014e02980f185f603463f18337000a004c468805f114d014e3f2889d0e4621b200cc0d10031001e00381af007222d4029805f065a2a9c59b88f301e206a2029c007035e00e4007826d00a61352136c0390709083629183b904d906be00381af0072) (ReplayFast.packedGroup 6 0x1a3a120c241048a09bc135808f167a035c108c105042201b2135c00304d61e1c2b18595143d09ae13780d684830914096824084d31c7c2918458848302440bb824500fa003413783d301ae057c3c385630ace09fc4b685d10e3e088c23384bd04d211f4135824105a216dc29d426f848a04b400341ad897a06b204dc3410135017e30d805e8417082c22e4267922e017a12cc4cd00bd093e24782d4848b004c3dc423985fe21ea11bc307117108d652987b28463001c06b422985fe2042112c2ff10d50846074803084170c9402f4205801a0bb443c4203822607b2018c031008e07942b041ed81d607b424c41f9876a196a0f6c38d058d0786111817706860ed42ec84bd090a2a5a0edc28b02ee056434286eb0d4906de5a3846b024b002400140e58686126c03681d50c22153c21a897d027d008601087eb004204940ed804100f2126c0f040218042039454a8773111e03ac08bc2cd02b2045c0fc40e580422a541a18223097e0c1c0f6876880432a540208079093606dc4a7802101ca232425e8239023a223a072c4bf04460bf407241b78252080c1028579028e015c0208079093606da0fcc1f904cd081654a8003097e088c1c9815e84070bf439541ed82b22d220f1c3fd030d078601082fd0fc5043e0ae810f08bd076e1838758801721cc18387668013045c004400183ce12fc00580010569075e269834e8017079c11184bf0015071e20483ce81c308d447e4021946225f401089eb01c100360e28845001a07140e380530fce075c288812d0409075e43781d714a61dbc1f288ba83af2a144158725028204b443788b70dee222a0e7c2ff113d071e3d781c58342213a0dfc40901ea18ac1e741b990661d7c1f2884a804b03d41e784fb085e00920d9c7a9108106864e381308337066c3ab4025804a0fb20cdc2ff0f55000e001888882ff000c471415f800622c209fc003113904ee00188ac8263000c45a4129800622ba092c0030fc90416001881a81ef000c45940d780061df2036c00310d9013600187f2801b0134422804d11720034026806c801b013400687af150a1c94096814101ae1fd441488e5020a226206bc49b150a020417e889e809b003406b879b009a1c9414d89eb022225a407b88550fb2202c139886081ef0a6c4b48725029627ac07b82fd0fa903de11182fd100e214c521883a81e31ecc183875681af271c006c053001a03460018842801b0034043400b856a08fc00581b90b41021e00187ac810301e401c8057036d01b6183876e80a7000c455404d8ebe0c1c424400d80ee13e4183800c804b076c1f5400d800601dc3b6400380060d1402f88d3001a009438685c9024900961a28305004a001c006823714510096012830505f61f8c02b82f7086a009417d87e3066a04fc1828349098218443ef400d801a0d1418280d7000e000c02f8313010e013401c832d11e603dc0688aa700da104417d86bd059a221a026c00d01ae0d14182800706260cd43d784c115060bec040400d81e20c1406b8003001a00e407b8b4709820bec026400d81e20034203830501ae0cd43d884c105f61eac5188a8d06de10d455e85f50bba0f72006c0f100060ca41a2830501ae001c03d8335027e017c24484710982088417d87ab14620a0c5468373086a003455e803d03ee17ec16b8053041e093a078c345060a035c003831281af00943c580d70fce0cd40128345060a001c3e984c11506172c2e882fb0fc6015c59f82f681af00941828003068a001c3e984c100722d1c56987e081031eac2e585d106d9014e2608ad50f4d013611080e4804b000c182804d00a60bec012834500be0d244534053868a000c02f8245004b0c14026808101220d14012834901e10096182804d010207dc001842b00a605dc01e81290af208440e28025009a000c040842b060a07dc01e81290422071c0d981c5026a0d1402f844b019e118a012c02504e202fc07f80d7146104a6182804d01020d245364125880e1a52072c209110d0206009805301020c0c45c84c10545021e0bb840512fd02060298305009a000c18187b30446130410881ed0412223a029c3851452013418283490e8901361a2800300be17b40408053009a0d14001805f054622f2040c087066e0134029808101220d14001805f060a1edc4628039168e057444982cd033a2a5a040c081010f014c02683450006017c12c88768103013402983ab0122000c194834500be0c143db819d080e01e401c8b470642224c10181291049014e0268337080e0d1c2e38911009a0564298404d870a000c1a2805f109a130419b804d060a015c17b8435070a0d14001805f109a1844419400d868a000c02f87a514fa1eda001c003060a00343da82fb114a014c3f683031192287411b88ce80a7000c1a28305000e212c203800d0f6a0bec4528081066e0d1c2e485c7048616544888386801b000c18282fb114a003407b87ec801b000c1a28305000e212c20382fb114a020419b834700060d14182800710960bec45280810b9a16241518003068a0c14003884b080e003445d8a9508422242006c003060a0bec4528039001a16d43f6400d866e000c182887505f6229404080570606232450e88cf05ee10d43084003833604fc0018305143a234a001c19b0006003411b82fb060a1f8c02983490e75014e1a28305000e)) (q (ReplayFast.packedGroup 6 0x2282082c3fd0f8d039607281150f7102f601d897d1462015c50e8445088602f449240e5804604c40728149021e041420486f4820b008c01d809102de04141bb8b171499043e01181310292043c204867e821f008c126813101ca02440a4803b02de106c082c1590dda0e2c036818711b903960a4803b12fa28c422180bd01ca0c8c0e383730a5903960a4809102de056410b86e8817b052412680bd0835035e33286bb07061ae2011c827004615ac45f408f804e227a029c4a50c29008e0298323004603f4073861f011e18542f584a5043e1982047c023012203f4073816f03f1014e0478023812204c4011872514e6052c4f58a9b02de0ed42428686804704c4073809101ca014c06b802281ff10241d589e51515008e01188a881af18542048053064625f406b84a70bd62a2c19d86170c6a14340c140e581ce046c0f188c681af25f4250834a81a300043db40bd86460524056852d038d026e0d281ca811f035c0828159022607b424c894d13be2572043c31907c1020620989ec80db24ec4e64053899e1852023c0470ed611243b74047805a00844018403113d00c60108403046d008608a80eb005a17f41bc40138002100c2248003114e038c02b85de801b0c244c18824800f17fc04140058216039c3ae400382b209b42c1837880030004003884e80030244122807d000200141db894f04090006122807d000600040488005076e081454a89eb03c100161118001000e126c048800d01ce001445f400d8002209a001c00d0686035c010815f000600e400981b700a5000e010815f000204140738223001a035c003849b0122021c0018127000a014c1948031025212fc087813b0bd6069c16e81e88063049c018882d027d00c61a481b2800b0edc1b083690d4e001433340218026014c0008105017a021c233800d01ae0d0c0728a950249004e000856b02090016585823304c6096c07f4001800209140478223000e126c04881a7090a0b643524003879a1892000c00d0686000c00280010eea1c940888145028e224445d81590746100c19c4001800600141938223001a12f400980010d86008439281470412222a010c6c3097a088c1c987688003004c002807d0006003404d886f0ede000439288b9028a108c445811d113d004e111849b0122069c313815907460c6a001c22309360244009807d02be07540108053040a2a541c980028043003406b814300062b1c07240138026021a006c063000e126c0488047004200341db8223006203f4402836901d20d840d386da806300c400380210f0e158c2ca804706161e6a018c00700421e1c2b1856d04fe01b4023879b064e02440068063109606e438f88390d8602d4402402181d601b41a1809101a21e1c2b28585035a00c42bc81110422020401081ed103900862bc8021142a0fcc0c64081811e051c08b888a806303ac01880470686026c040886e835b01b4068832701d60d0c0d682110462080c54a891d103a04440f6420380da03ac06881ad04620d0c08b8203102908c619386c3022e2252108c0eb068602062018080835b1e1c2b385d10ac6165413f80eb00620c1c17f8343035a21d2068c30705fe03ac036804700c60d0c07887870062294c2b185670f6a09fc2ca85d10359026e04883b7040901b600380d101d6018c00380470936021c11187870062159c036896d129e1c640ea877f00062a54563809a808f00b40238490841b049c03f815d0e4e156a04dc05301fa026a0d9c2ed00d904de03181b281c30c1c17f885481370da459181048103046416340078026001a03bc7dd0f3d001e003813700ee02044a7867b0469020624d8091000e04dc0d3807700c6294c0ff822304d501de0038081129e02043ab8007026e090424d807714a62c72040c20d0102001c1228a510ece026c3b440818936001c09b824514a22a1404080e10422026c443890b1029026e549854b0ace16642bd82230502026a108c86b1216203a106c49b0122091409b8241150a03841db8369034e207c0ce8a7a826f001c09b8231010e001c59b8210835f0bfc40c4137929e021a095c779021b0c1c46640e182ee0244009800c8103108c0404077807a0d240704007800e09040bb809100ee001403e8a85001a04343ba88c3035e208a086c09102ee001403e800d076e001c542807704820d0c24d8369021a14440d3819d025629ec09b412b876e0da43b8875b0ece0e841b0864715cd0436048817700fa0034542824106860434023839d025504de1f2880e8257223440f84bd0f0e0d8409b410d88ce1dc43b4875b07420fd425e83610419001646880050f7101de003824102ee0244122807d150a003403b812b08460432095c077048a001c048817700fa0034542824109360204086c8c31046242c4524077800e0914392811100720484048817700fa003454282410686119c03b8423021a0e84095888710320d84134412b87420d0c16f8a0d11290436450812b111901de0488177048a01f400680070072048403b8a850482126c04084670e4a04441a1810d07420fd458c8523077a17542e789650b2211f425c8246821b2284086888c81c3015c518897d0df20384037404b853a2282002c3430009001e0488177009601f40068241000e04ec0af846101ad012e003815f010e012c06b4241848a04b4120426b83de) (ReplayFast.packedGroup 6 0xb64242800c806313941d9802b05c60faa015c3b30a320c82012c4e708ee0952010c3230795004e11084bd12ca25b42a58921047e24a420e83d0801b128c44a40038762017a000c0030001002e27d82ba8007099c468813100260c9c4958021004a000c0988013150a002c413803700190096098801314e6008410a8013000604c4010832702820484392802b12560036128800b001a07bc0cc400d8ee61ac40f3800c8043004c03c8131064e000c2888041004616c420c802500422252012c003002604c428880410b6204b4187402395b20a1c19040218a462682009c0210262004c0118779004a009e17f88a8804b000c2058091008d008e095802191a2000c09880130f7201b4010802711510086019840b0bd2015c518836900c2009454f83750ff6003c10b81f480271ee40108013004602544614023885a0d9a009c8c7002604c4001892b0632133c0ba84b30a6e12c421a835307e609f401083410046229445d804f06e20e8403f40238682000c009813112560c642678175096614dc258843506a60fcc13e80210f7222a4027837105de16e42ee83db0742023a009c02114ee00843dc81310dbe012c0498003138e086c00183a107ea004c17e87210272208444780f30bca008c09e872880270fd41d08003006203cc01d85e5027201d40d18055110e0b9400981fc812b009c45040318e422062010c7b9026200840018031012a230c46488bb07420fd41838a3d0eea17a44114095885a231a010c4cf0041024e216877080ff2c94177406d806204c2023c9e7099e0c642654033899e0fa2018c9c7000500962058aa102cd008e0798043027a03b4126871301921c2400f84fb001e0b4c160819480430d3c18c85aa802704f4487400d835627fc47b89b4801316943b240038006213a002c3611009000e00180018002234a001c2670006002400282cd0122069c0ce81da800b00044494003804600340238009000a000400180330806034401087768007000400480050006003401d87db004a004c06840258f822cbc46d4003801a001400480010122009438889590006100c3e081590b660e34060868880070004001402580fe00340028009000200c4060802502b21a241c6800381c61f3400188f0804b01fc018811101c60014004800101220b0c0128403117900960ab806d043e00943544031800a0024000803102b216cc33981190f8100c6002800900020244161803108061f0408a821f0cf100c610f86790d5200c43e680270049021e097800680ff00240ac809102de02440d3821f0d0900ce00088bc801b002400088250002002400280e7006600140048091067600041b4800d02b21a22019c369001a199a012c3e314622382006c36111790016011800d000a0c8c0a58950800b008c006814b0646002400283ab00490016011800d02961c9407e800100120014048816f02b2196a006c0230012024400689eb02de00040a485b30f6d00c608a87ca801b002400088cf0012000401888250046002400080e7010e024c03f80330aaa1564488856f02b200341d788f901320c441af823b09c5024e00480d0810f00040048087041a2312043c0010226039c0f187c48063002400088250226039c0ac81850b0616042ab891112ba0a5a012c4090049008e00080f7001300c416c8023026200c4043800901260c9c04d807908ea1064193848501d6018c4a88665017e1c44142828c812700c404a4087810e024c3bc409b864e01e40a381be812700c409880230e4a051c24282d9013614d435e84b7080623bc0ac8092813704c4004803105b212143008a9f0d8205641c4868707c61aea043c031010d025624289d0810f0864242859c8013002404d88c3006222340988087064e02544f383f3039a22da04dc0310012223404d88c3063e228204dc091010e008c0b7814700620024098832700f2223417385a8812b230426285088013008c00480eb00c600c41fe815d0c1a24f42b281110b0a0bfc0c582cd060e221c04d888e80130024043877502620c9c04a80228013008c0188131010e029c3b88469068200243b440a7864e025639281470185021e0188219012205bc24282d9076a1bfa018c0310046020e0988047864e2d12018c095017a04c43dc8083076e00c402384cf010d00c61db80310ef1020e05e87b9025e0254041837f080600843b84095817a029c06280950892229204ac12f010615742a58555012a26d2062c0a7017a02443da87ab169e0e8c19e8796814f02f40118057143a01843dc812f0076100c1db80830ab624d40ac80030b5a0eec07180a706be01cc063824b0195030e209834c817b04c405e80c30f5e1dbc010803107e6133c1a94087887a0d3c3d1808706a5030e09880230292030c4f5809102de0ed433981150335030e011813111a202440a483230186056408a86210ce605bc1d5822708ea081a061c1490186026c07840c382920c8c1d58409044e18541b28363096e276c3168621030205e404940bd818622ec0988023017a1ed459788a4818703143d78091145615742aa854b012a030c4d940c58262008c0488323029202f407283f313ce04141d58227038e0d8c29480ff0a7e03141f68aab102e1c2c0bd8206818b14a40a4803b0c2e1b640b68265015603bc103822b018a093412981fd09f904161fe8105165e))) (q (q (ReplayFast.packedGroup 6 0x22c0698170802b271c02388d1064e050400a81f10a22044402481cf013a0e8c00c409d864e06d200cc4690c9a0ef42e78019118d012619381f10082014409a8129013e03a404e80b8802b271c0a0832712a6011c00a80390116048410a4015857e08940d581cf035e050c45080a9016a0b7c024801482870d841fa83a1023e12520a0c327024e01aa05cc9e3031e01ca04ec327014225540f8804112a6014409a809f013a063c0c980730a6a02e433e8086827f07bc095868c821f0c9c0eb40b783b202dc03940f9807a03e403740ff855a03c651080dd80f6043a06cc32307860372069c25f01b2034c0788073037603fa043c0bd010e1294269413b84ee040209cc25d04b608b2094c03d025201c209ac051014503ee038815300dd018e03180fa825f018c100412d80c607ea095c06303fd01be037877880e301c43bc407380e61de203ac0750ef103e607c8778825307dc3bc40f381e61de201cc0390ef100ee01d8778807b00f43bc405180a21de2015c323005501860308130824f0344072400b878a002a037c05100dd01c60288070824b2a14098407380a201ca08ec27505b5023e047844706d5046e06d84a900890466062869901b902ae06d80c500ba0c6425684a505f20f8c1a8405381b60c8c0298106803f007c05580fc822f055c06240e781ce1de2043c0ed0225019e2018a09010e15640ab855300ce027a08ac07f055d03be0bb811502f21af4077866a822b1a1c32d80ef81ee248a04cc0590146044c07489e304ba026405d80ee814b07bc357403387560d62000c0330001015602a8000809b0134000407b80f6029203fc07b00fd044e0de8000806f01ec01b8000821f2abc000407980f601e2010c021000104261be8000804701ec011410780f617aa082c107000103fe03d81d081fb18e4000401d80f6007207bc2b9000103c603d862881df01ec31140ed8416000206ac0d5000103a627a800081cf0af400040e595e20002071ca2f0001037603d871681b7286400040d18bee0002065c2eb0001031e52f8000818b17c400040a181420002061c301000102fe4b3800080b7016c00040bd80f60c8205bc07b016d02e603d81c080a3014400040a793b2000204fc09f0001028e4a38000813b0584000405d80ba000204dc8310a9a204a032c66500ca1a4204ac001012a0df2048c00100f6024204cc00103921bcc0d881bc80b30164000407d8002016c0e98946809f01ec0008295009e2762036c115010901ae000807b0e2a2a3450c85f1063a0c52015c07b08120eac0154011921a0044559406984be25e2022ca8d000100be32c866b0302199200cc5911151003e00083270d89001e023814e800b0004002800700720b82003c001000a0c9c023877901fa001c04f89d9002e28b40a885110012003c00c845303fe24ac4f14019800217c4017865d03ca0062017c22903ca197200cc001005e17c400c8238801f000402380050ef2001c2f889d9043a027c00b8905145a05442888213008a003c01780a900d2216c42b8835016a0b7c0d5801480d3011c41b80a9005e06ac56085970ade151c05a82df10a1001e0028327069a001c00080470ef203ac0748069001f0bfc4034007808e03f41b480070cce011c1f180fd070219a2003c9ed000b011c0a78293056200040038047000a1de44ca8157108a29c44024005808e001c2d28047000e21140238007000a011c299807d029e018c07e806c800f01f4023800f029e001c0358778800f003c000899502ae04bc20183a3125a0e54003406b825e011c0318162801f000440e80e7008e01f40a785330132018c170800f02d2196401e806b117a2c3443786750b8a079c26788cc81332074073804700fa053c299891a812f0014422409582d20dea049c07b07561024191852d06e600aa012c07b09ca0092018c07b081200c203dc07b000100662018018812313d428b8946811f137426f407f814a0a2203cc5150b3501b61b486d0806f28bc06d8036808f011c000403186460eac0158031004a0dec07f82630a81011e09881690816256c0368165012e0c5c27f83ed0f06011a036c13100da0c5c04b406d8262102c0b282e907d1002603180eb001101a602e85f10e2a13d406f822e804301ec127802080b3099402c81bc80c30c9c5a2803f08a1011e2a0816b008d015e03180fc80ab269c04e8638809f0b141f3404d85ea251a025ca530261011e16289d8806f01741474033837a01640b8859280530fe448a815b01450046008830d021100661b081f2800300043f8400f8ede003c01b8051003200f424d86e700e1006601b849b13621b9c10e89dd11061ebc507855d0a962b02007c76f0096003c4758019054e21fa00cc037001e00cc0bf400f826200dc0288047093626c437384f5134e08b40ef897d001e006434f88b9086e0d6a00cc325091a126c4d8805109ea08b40ef897d04ba1b9c45c835b086e1a4c36684570a1a1b3a007c9b103b2014427a8325132a01ec01e800f00520134107804f0642121c00c404f801e0d7400c80af0762191457a404d807a1a840e1813508fe02e433e832080970004023804b009a1fdc268849b034e2b32025c1310ede294c57d806910fe00e40d487be808f23bc09884b70c3900de00087e6806700f4034402b8642037401583ea801b11e40bb83b70832) (ReplayFast.packedGroup 6 0xc0038005001212140bb800b0026122c1d880228027083c12680431442006c02f80988017083c1928005049a010c16480ed0025000e0008009090a001c1078325000a093402182c91296005c00180190016004e00e80131442026200ccb31041e006200bc001129600242428007041e0c94002824d0592005c598801981fe0374144842b00a200844fd4017800200141648009090a001c192894b0662004c06081770826083c0ee801d02660e6a009c20f049a0acc155801d01e1001e002800711520bfc0734007800a039c0028009090a09340218083002e1ee4003855d11a2004c469401781a20432003c02d00d900160008009090a005c0028019000e231a00cc0010012121400288bf104e1c843dc40058002209c45f8005005600a446340178012121400b87b9064e006404640178002005c00288c6802f209c00087068013000442780470012231c45f801700621c844134031802a000445f8047118e0fd4091802d05fe19fc03b88a906be03140cb80c90cb2033c1cb8682802f000442788bf001204440188827027a2254019855502fa193c43c8051002e03e404f807d017d00ce0008895019622fa018c009109e00be00088bf008e095a004c84f02621ee40928327005e0d340008047104e231c45f88a902120da408f82ff06e20d8402880090df500be000884f02620c9c09280c502ae00bc0638827117e02242498038805f27b4098402b864e00e400c808a8047104c509402184c2096c097401f8002104a00cc213001900260c9809e80030024000801902961ee200cc1c5005603ac00487b9038a0684015829b00ae00da004c02111a200ac0d08131000200bc0a48009131a156c2c28559005a071417f8307119a209c454801f00320344011835f0126261a017c02b004e00ac4c6855b0b0a15744b68307119a000408881c5005603ac068848511a612f408240238876011200fc9f3118d00662b788f8800304c40d0802b0042006402b80d5053604ec080825d04b609ec00f802313d6274433b868d047a00040f586a1099e1382011c01f003200ac0d0813101aa0404138825b02760aac191807e803f006401581a102620354080827104b604ec02b829b0042008c10b80ad008600bc01880f5003e0332018c32306ca11cc05e83c5022900be01581a102620354080825b04ba008411680e3014e00c45884023803200ac0d080570536008410c40198066071401d802b02620c8c0d083b7006e0a2c017866b0812013c33880190cca0b3c01f866f0a1e008c067866d09d614943098605060e140a011c131064600bc3358409009e19c401f866f0a1e00ac0d0803b006e006433282cf051619641db8663049202cc33383c1004602f201fc1a1007600dc017866b0cb20aa41e386630192199c0598826804704c4191802f0cd6102402786710cde143c01581a1007600dc00c8665059e0b2c1458021076e198c27882490a7202c424d808e80330a2c00c802304f20a8432e866d0cc607ac0f28172805f068432c803b02620c8c1f98181005e03bc0cf8023079e01a201dc0330cbd00de16c84850cc900ce0d0884f01d600ae09889c7026200ac02880e9026a0c8c495811313c601d40738b0a80570c8c1a6840900a203a404f80330269008601b8020804b0c1c17f806b114500860d0802504b203940288131004a096404f804d004200aa01bc131004a134436f802504b20392019cb1100d201bc03a803d15c10086012845b006602541aa8020804b0ca41a78130804703dc16d401981ee047200bc03b01e601ca00ac03b01e601ba001c00301d900360988327003224ac00c8037002a003401f8059002e028c09c806301d2278c02080090cba079443c400d803200dc0248025014e028c02d8327011628b400a8053004600342888083054a0014034812d02aa12dc46380290135003600a8019006e28b4012804900a6008c00688d080a70a6c0a5805705b2121433286a50442042a011c019006e01240128327011628b400a805300460b6424286b30d4a0884140889a80a7028c02d80a70a22020c152800500d204b40aa84b71106153445e40498092005400c81271081012600c82ff006d009600c8037024e005409b8327145a0d3400c802500b62b7c09c8059006e049c00a80490202104c0028145090a27e2024c327069a0a6c4f5814b0792018c084848501ad009609c8a2d064e022c02c8019002a027c14f80550322009404880af028a018404c80bb084a01e41464037864e014409a803901d224ac4f1807080330054193801900a6014409a8039013e28b404580d3029603f402481070c2a00dc252803080a7006400a808100ca038401bc3ad00820a6c02e80db018a00dc0748053023605c429a80df01b2105c1794065802a00640408511075a0a6c02b832713d627dc1a683c312be134c24280c301420194034812e8103006414d8015025607bc081805701020bc42d286d2810304ac0524019802a02040308005003207bc095808701d60da4081809705e21c3a043c0570cb9020600a88d1064e1444043810f01020274070800d117d027608d80ab0231021e1d68041002a014409a809f01d2021c02a811313c602dc0024087802a02844aa804100a2027c0698135064e03f41a683df010e27da024c215120a04fc01c4019864e014401c809f01d2)) (q (ReplayFast.packedGroup 3 0x11e4086800d008e034400d8001118e031446987b9131a055c233833f0aaa048c00840038006160c121898d02ee1ee400b800f003e0072001c001080603ac08b80068003006c23c800d05fe001400d800100062634005855d01a225b401080128037234400d804b0049000e001814c8043000c567400f801e04c200ec34d0261006e19281308033000c0c44017864e04c2000c0010f5d004e00088bc8017000445c4009800222fa003c00303150016000889e800704c40048005090a020c3dc80010012000c43c88bf000e03ac0f28066800f039c0024003801212140038325000a09341648003166201ec00c40038002) (ReplayFast.packedGroup 2 0x50002000c00387b9007203ea003c003000200140038879007a03ea003c0070016002401a80850ab61614006884f08060062006c001005e0054413400b82460022003c1570007000c04f4005800204d2001c0510003009c001884f0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17271 : (runProg 6 (evenMask 217) (s17271,get4 s17271 0) p17271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h34 h36 h38 h44 h64 h72 h77 h85 h88 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6565 u34 34) u64 64) u98 98) u128 128)
  have u89 := (R (R (R (R Z6566 u34 34) u64 64) u98 98) u128 128)
  have u59 := (R (R (R (R Z6567 u34 34) u64 64) u98 98) u128 128)
  have u123 := (R (R (R (R Z6568 u34 34) u64 64) u98 98) u128 128)
  have u13 := (R (R (R (R (R Z7361 u34 34) u64 64) u77 77) u98 98) u128 128)
  have u21 := (R (R (R (R (R Z7596 u34 34) u64 64) u85 85) u98 98) u128 128)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s17271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7170,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u88 88),(R u44 Z2446 44),Z3854⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z7555,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u21 (R u13 Z1455 13) 21),Z2781,(R (R Z4764 u8 8) u72 72)⟩,⟨(R Z616 u108 108),(R u36 Z1828 36),(R u121 Z2982 121),(R Z5216 u22 22)⟩,⟨Z793,(R u44 (R u36 Z2225 36) 44),Z3469,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z7253 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u24 (R u21 Z1152 21) 24),(R Z2565 u34 34),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7736 u34 34) u98 98),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1537,Z2833,(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z679 13),(R (R u101 Z1904 101) u103 103),Z3158,(R Z5460 u22 22)⟩,⟨(R Z825 u72 72),(R u37 Z2278 37),Z3546,Z6942⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7444 u34 34) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u24 (R (R Z1225 u8 8) u22 22) 24),Z2630,(R Z4314 u22 22)⟩,⟨⟨Z498,(R (R Z7759 u34 34) u98 98),Z498,Z498⟩,(R u91 Z1591 91),(R u24 Z2869 24),(R (R Z4856 u8 8) u72 72)⟩,⟨Z711,(R u37 Z1973 37),(R (R Z3259 u123 123) u128 128),Z5793⟩,⟨Z921,Z2356,Z3666,Z7025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7479,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1387 91),Z2695,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R (R Z7796 u64 64) u128 128),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2933 121),Z5032⟩,⟨Z755,(R u44 Z2130 44),Z3382,Z6787⟩,⟨Z985,Z2414,Z3776,(R (R Z7118 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7196,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R Z1066 u5 5) 21) u22 22),Z2463,Z3866⟩,⟨⟨(R Z295 u72 72),(R (R Z7689 u34 34) u98 98),(R Z295 u72 72),(R Z295 u72 72)⟩,(R (R (R Z1499 u77 77) u85 85) u89 89),Z2788,(R (R Z4775 u8 8) u72 72)⟩,⟨(R u13 (R Z640 u5 5) 13),(R u37 Z1879 37),(R (R (R Z3101 u108 108) u123 123) u128 128),Z5278⟩,⟨(R Z801 u8 8),(R u44 (R u36 Z2231 36) 44),Z3475,Z6886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7279,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1194,Z2578,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R (R (R Z7740 u34 34) u64 64) u98 98) u128 128),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,Z1544,Z2839,(R (R Z4819 u8 8) u72 72)⟩,⟨Z683,(R u101 Z1939 101),Z3194,(R Z5474 u22 22)⟩,⟨Z830,(R u37 (R u13 Z2291 13) 37),Z3564,Z6988⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7449 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1330 u25 25),(R Z2645 u123 123),Z4440⟩,⟨⟨Z508,(R (R Z7763 u34 34) u98 98),Z508,Z508⟩,Z1606,(R u24 Z2878 24),(R (R Z4880 u8 8) u72 72)⟩,⟨Z716,Z2051,Z3323,Z5799⟩,⟨Z933,Z2368,Z3690,(R (R Z7033 u64 64) u128 128)⟩⟩,⟨⟨⟨Z175,(R (R Z7487 u64 64) u128 128),Z175,Z175⟩,(R u27 Z1398 27),(R u37 (R u21 Z2710 21) 37),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u44 Z580 44),(R (R Z7836 u64 64) u128 128),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u36 Z1771 36),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z5058 u22 22)⟩,⟨Z768,(R (R Z2165 u98 98) u108 108),Z3390,(R (R Z6829 u34 34) u98 98)⟩,⟨Z1005,Z2427,Z3811,(R (R Z7132 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7206,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1140,(R Z2483 u108 108),Z3875⟩,⟨⟨Z300,(R (R Z7694 u34 34) u98 98),Z300,Z300⟩,Z1504,Z2796,(R (R Z4788 u8 8) u72 72)⟩,⟨Z671,(R u37 Z1885 37),(R u57 Z3117 57),Z5404⟩,⟨Z806,(R u44 Z2236 44),Z3496,Z6902⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7292 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1198 u85 85) u88 88),(R Z2592 u98 98),Z4054⟩,⟨⟨Z459,(R (R Z7745 u34 34) u98 98),Z459,Z459⟩,Z1550,(R Z2855 u103 103),(R (R Z4836 u8 8) u72 72)⟩,⟨Z687,(R u37 Z1959 37),(R Z3206 u128 128),(R Z5496 u22 22)⟩,⟨(R u65 Z859 65),(R u101 Z2313 101),Z3598,(R (R Z6996 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7455,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1354 u89 89),(R u36 Z2657 36),Z4592⟩,⟨⟨(R u91 Z541 91),(R (R (R (R Z7767 u34 34) u64 64) u98 98) u128 128),(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1629 u64 64),Z2897,Z4912⟩,⟨(R Z720 u77 77),(R (R Z2061 u72 72) u103 103),Z3351,Z5820⟩,⟨(R u91 Z964 91),Z2380,Z3743,Z7047⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z7526 u34 34) u98 98),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u91 Z1423 91),(R u101 Z2734 101),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z596,(R (R Z7842 u64 64) u128 128),Z596,Z596⟩,Z1811,(R u57 Z2953 57),(R Z5090 u22 22)⟩,⟨(R Z773 u77 77),(R u44 Z2175 44),Z3417,(R (R Z6843 u34 34) u98 98)⟩,⟨Z1025,(R Z2433 u103 103),Z3818,(R (R (R (R Z7136 u34 34) u64 64) u98 98) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7248 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1145 u85 85) u88 88),(R u121 Z2529 121),Z3881⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z7719,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1513,Z2805,(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z675 13),(R u101 Z1892 101),(R u121 Z3142 121),(R Z5443 u22 22)⟩,⟨Z815,(R u44 (R u36 Z2240 36) 44),Z3522,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7434 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u24 Z1208 24),(R Z2618 u59 59),Z4210⟩,⟨⟨Z488,(R (R Z7755 u34 34) u98 98),Z488,Z488⟩,(R u91 Z1584 91),Z2860,(R (R Z4850 u8 8) u72 72)⟩,⟨Z691,(R u37 Z1969 37),(R (R Z3233 u59 59) u64 64),Z5618⟩,⟨(R Z906 u22 22),(R Z2350 u38 38),Z3647,(R (R (R (R Z7000 u34 34) u64 64) u98 98) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7474,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2678,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),Z7783,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1656 u88 88) u128 128),(R (R Z2911 u88 88) u128 128),(R Z4963 u22 22)⟩,⟨(R u13 Z726 13),(R u121 Z2102 121),Z3375,(R (R Z6738 u34 34) u98 98)⟩,⟨(R u91 Z973 91),Z2401,Z3750,Z7078⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R (R Z7530 u34 34) u64 64) u98 98) u128 128),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1427 91),Z2753,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z608,(R (R Z7852 u64 64) u128 128),Z608,Z608⟩,(R Z1815 u100 100),(R u121 Z2977 121),Z5146⟩,⟨Z781,(R (R Z2219 u108 108) u123 123),Z3445,(R (R (R (R Z6847 u34 34) u64 64) u98 98) u128 128)⟩,⟨Z1035,Z2439,Z3824,Z7161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7171 u64 64) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u88 88),(R u44 Z2448 44),Z3859⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z7556 u64 64) u128 128),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R (R (R Z1494 u77 77) u85 85) u89 89),Z2783,(R (R Z4765 u8 8) u72 72)⟩,⟨(R Z617 u108 108),(R u44 (R u36 Z1835 36) 44),(R (R Z3074 u59 59) u64 64),(R Z5218 u22 22)⟩,⟨Z796,(R u44 Z2227 44),Z3470,(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z7254 u34 34) u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u24 Z1158 24),Z2568,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z7737 u34 34) u98 98),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1539,Z2834,(R (R (R Z4810 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z680 13),(R u101 Z1933 101),Z3178,(R Z5461 u22 22)⟩,⟨(R Z827 u72 72),(R u37 (R u13 Z2285 13) 37),Z3548,Z6944⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7445 u34 34) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 (R (R Z1227 u8 8) u22 22) 24),Z2632,(R Z4326 u22 22)⟩,⟨⟨Z504,(R (R Z7760 u34 34) u98 98),Z504,Z504⟩,(R u91 Z1596 91),Z2871,(R (R Z4857 u8 8) u72 72)⟩,⟨Z712,(R u37 Z1974 37),(R (R Z3260 u123 123) u128 128),Z5795⟩,⟨Z930,Z2359,Z3668,(R (R Z7026 u64 64) u128 128)⟩⟩,⟨⟨⟨Z141,Z7481,Z141,Z141⟩,(R u91 Z1388 91),(R Z2697 u100 100),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z565,Z7805,Z565,Z565⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z5033⟩,⟨Z758,Z2150,Z3384,Z6790⟩,⟨Z989,Z2415,Z3786,(R (R Z7128 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z7198,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R u21 (R Z1067 u5 5) 21) u22 22),Z2470,Z3868⟩,⟨⟨(R Z296 u72 72),(R (R Z7691 u34 34) u98 98),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1500,Z2790,(R (R Z4780 u8 8) u72 72)⟩,⟨(R u13 (R Z642 u5 5) 13),(R u37 Z1880 37),(R (R Z3102 u108 108) u123 123),Z5382⟩,⟨(R Z802 u8 8),(R u44 (R u36 Z2232 36) 44),Z3488,(R (R Z6891 u34 34) u98 98)⟩⟩,⟨⟨⟨Z35,(R (R Z7282 u64 64) u128 128),Z35,Z35⟩,(R (R Z1195 u85 85) u88 88),Z2580,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),(R (R Z7742 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1547,Z2841,(R (R Z4822 u8 8) u72 72)⟩,⟨Z684,(R u101 Z1940 101),Z3201,(R Z5478 u22 22)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2304 101),Z3570,(R (R Z6992 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7450 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1345,(R Z2646 u123 123),Z4524⟩,⟨⟨Z509,(R (R Z7764 u34 34) u98 98),Z509,Z509⟩,(R u24 Z1614 24),Z2886,(R (R Z4885 u8 8) u72 72)⟩,⟨Z717,(R (R Z2058 u100 100) u103 103),Z3326,Z5801⟩,⟨Z934,Z2376,Z3694,Z7034⟩⟩,⟨⟨⟨Z181,(R (R Z7522 u34 34) u98 98),Z181,Z181⟩,(R u27 Z1399 27),(R u37 (R u21 Z2716 21) 37),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),Z7837,(R u44 Z583 44),(R u44 Z583 44)⟩,(R u36 Z1773 36),(R u57 Z2947 57),Z5061⟩,⟨Z770,(R (R Z2167 u98 98) u108 108),Z3412,(R (R Z6839 u34 34) u98 98)⟩,⟨(R u24 Z1008 24),(R Z2429 u103 103),Z3814,(R (R Z7133 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7214 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1141,(R (R Z2484 u108 108) u128 128),Z3876⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z7695 u34 34) u98 98),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1506,Z2800,(R (R Z4794 u8 8) u72 72)⟩,⟨(R u13 Z672 13),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3132 121),(R Z5431 u22 22)⟩,⟨Z807,(R u44 (R u36 Z2237 36) 44),Z3517,(R (R Z6907 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7401 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1199 u88 88),(R Z2593 u98 98),Z4078⟩,⟨⟨Z478,(R (R Z7746 u34 34) u98 98),Z478,Z478⟩,Z1552,(R Z2856 u103 103),(R (R Z4838 u8 8) u72 72)⟩,⟨Z688,(R u37 Z1960 37),(R Z3208 u128 128),(R Z5503 u22 22)⟩,⟨(R u65 Z866 65),(R u101 Z2316 101),Z3602,(R (R Z6997 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7456,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1355 u89 89),Z2658,Z4644⟩,⟨⟨(R u91 Z544 91),(R (R (R (R Z7768 u34 34) u64 64) u98 98) u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1635,(R (R Z2907 u88 88) u128 128),Z4946⟩,⟨(R Z721 u77 77),(R (R (R Z2062 u72 72) u100 100) u103 103),Z3353,Z5832⟩,⟨(R u91 Z967 91),Z2382,Z3746,(R (R Z7072 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z7527 u34 34) u98 98),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u91 Z1424 91),(R u101 Z2738 101),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z602,(R (R Z7845 u64 64) u128 128),Z602,Z602⟩,(R (R Z1812 u100 100) u103 103),(R u121 Z2973 121),(R Z5091 u22 22)⟩,⟨(R Z774 u77 77),Z2207,Z3420,(R (R Z6844 u34 34) u98 98)⟩,⟨Z1029,Z2435,Z3820,Z7146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7249 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1147 u88 88),Z2537,Z3882⟩,⟨⟨(R Z326 u5 5),Z7721,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1524 u22 22),Z2806,(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z676 13),(R u101 Z1893 101),(R u121 Z3143 121),(R Z5452 u22 22)⟩,⟨Z816,(R u44 (R u36 Z2241 36) 44),Z3524,(R (R Z6936 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7435,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u24 Z1210 24),Z2623,Z4226⟩,⟨⟨Z491,(R (R Z7756 u34 34) u98 98),Z491,Z491⟩,(R u91 Z1585 91),Z2862,(R (R Z4851 u8 8) u72 72)⟩,⟨Z708,(R u37 Z1970 37),(R (R Z3234 u59 59) u64 64),Z5730⟩,⟨Z910,(R Z2351 u38 38),Z3661,(R (R Z7008 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7476,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1379 91),Z2680,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),Z7785,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1657 u88 88) u128 128),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4970⟩,⟨(R u13 Z728 13),(R u121 Z2106 121),Z3376,(R (R Z6754 u34 34) u98 98)⟩,⟨(R u91 Z977 91),Z2403,Z3752,Z7080⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z7533,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1428 91),(R (R Z2776 u22 22) u38 38),(R (R Z4757 u8 8) u72 72)⟩,⟨Z612,(R u44 (R u36 Z1823 36) 44),(R u121 Z2978 121),Z5157⟩,⟨Z783,(R (R Z2220 u108 108) u123 123),Z3446,(R (R Z6855 u64 64) u128 128)⟩,⟨(R Z1036 u88 88),(R u44 Z2440 44),Z3825,(R (R Z7162 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7192 u34 34) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u21 (R Z1063 u5 5) 21) u22 22),Z2450,Z3860⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z7560 u64 64) u128 128),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R (R Z1495 u85 85) u89 89),Z2784,(R (R Z4770 u8 8) u72 72)⟩,⟨(R u13 Z628 13),(R u44 (R u36 Z1836 36) 44),Z3093,(R Z5219 u22 22)⟩,⟨(R Z798 u8 8),(R u44 (R u36 Z2228 36) 44),Z3472,(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7255 u34 34) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1164 21),Z2571,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),(R (R Z7738 u34 34) u98 98),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1540,Z2836,(R (R Z4815 u8 8) u72 72)⟩,⟨(R u13 Z681 13),(R u101 Z1934 101),(R Z3181 u64 64),(R Z5462 u22 22)⟩,⟨(R Z828 u72 72),(R u37 Z2287 37),Z3550,(R (R Z6949 u34 34) u98 98)⟩⟩,⟨⟨⟨Z88,(R (R Z7447 u34 34) u98 98),Z88,Z88⟩,Z1307,Z2639,(R Z4328 u22 22)⟩,⟨⟨Z506,(R (R Z7761 u34 34) u98 98),Z506,Z506⟩,(R u91 Z1597 91),(R u24 Z2872 24),(R (R Z4868 u8 8) u72 72)⟩,⟨Z714,Z2011,(R (R Z3262 u123 123) u128 128),Z5796⟩,⟨Z931,Z2361,Z3670,Z7029⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z7482 u64 64) u128 128),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u91 Z1390 91),(R Z2699 u100 100),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z576,Z7833,Z576,Z576⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z5039⟩,⟨Z759,Z2162,Z3386,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u24 Z1001 24),Z2420,Z3789,(R (R Z7129 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7200,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1138,Z2476,Z3873⟩,⟨⟨(R Z297 u72 72),(R (R Z7692 u34 34) u98 98),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1501,Z2792,(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨(R u13 (R Z643 u5 5) 13),(R u37 Z1882 37),(R (R (R Z3103 u108 108) u123 123) u128 128),Z5383⟩,⟨(R Z803 u8 8),(R u44 (R u36 Z2234 36) 44),Z3489,Z6895⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7286 u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1196 u85 85) u88 88),Z2585,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u65 Z441 65),(R (R Z7743 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1548,Z2845,(R (R Z4826 u8 8) u72 72)⟩,⟨Z685,(R u101 Z1941 101),Z3203,(R Z5490 u22 22)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2307 101),Z3575,(R (R Z6993 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7451 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1350,Z2649,Z4526⟩,⟨⟨Z510,(R (R (R (R Z7765 u34 34) u64 64) u98 98) u128 128),Z510,Z510⟩,(R u24 Z1620 24),Z2888,(R (R Z4889 u8 8) u72 72)⟩,⟨(R Z718 u77 77),(R (R (R Z2059 u72 72) u100 100) u103 103),Z3339,Z5802⟩,⟨Z935,Z2377,Z3696,(R (R Z7036 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7523 u34 34) u98 98),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1421 91),(R u101 Z2729 101),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z592,(R (R Z7839 u64 64) u128 128),Z592,Z592⟩,Z1782,(R u57 Z2950 57),Z5065⟩,⟨(R Z771 u77 77),(R (R Z2169 u98 98) u108 108),Z3413,(R (R Z6840 u34 34) u98 98)⟩,⟨Z1018,(R Z2430 u103 103),Z3816,(R (R Z7134 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z7238 u34 34) u98 98),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1143 u85 85) u88 88),(R u57 Z2490 57),Z3879⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R (R Z7696 u34 34) u64 64) u98 98) u128 128),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1507,Z2801,(R (R Z4795 u8 8) u72 72)⟩,⟨(R u13 Z673 13),(R u101 Z1890 101),(R u121 Z3136 121),(R Z5432 u22 22)⟩,⟨Z809,(R u44 (R u36 Z2238 36) 44),Z3519,Z6911⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7408,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1200 u85 85),Z2594,Z4094⟩,⟨⟨Z481,(R (R (R (R Z7747 u34 34) u64 64) u98 98) u128 128),Z481,Z481⟩,(R u27 Z1560 27),(R Z2857 u103 103),(R (R Z4845 u8 8) u72 72)⟩,⟨Z689,(R u37 Z1961 37),(R Z3210 u128 128),Z5555⟩,⟨Z898,(R Z2325 u77 77),Z3613,(R (R Z6998 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7457,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1356 u89 89),(R u36 Z2659 36),Z4659⟩,⟨⟨(R u91 Z546 91),(R (R Z7775 u64 64) u128 128),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1653 u88 88),(R Z2908 u88 88),(R Z4957 u22 22)⟩,⟨(R Z722 u77 77),(R u121 Z2093 121),Z3372,Z5839⟩,⟨(R u91 Z970 91),Z2392,Z3747,Z7073⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z7528 u34 34) u98 98),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R u91 Z1425 91),(R u101 Z2740 101),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z603,(R (R Z7847 u64 64) u128 128),Z603,Z603⟩,(R (R Z1813 u100 100) u103 103),(R u121 Z2975 121),(R Z5095 u22 22)⟩,⟨(R Z776 u77 77),Z2214,Z3441,(R (R Z6845 u34 34) u98 98)⟩,⟨Z1030,(R u44 Z2436 44),Z3822,Z7159⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7251 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1148,Z2541,Z3883⟩,⟨⟨Z343,(R (R Z7733 u34 34) u98 98),Z343,Z343⟩,(R Z1526 u22 22),Z2829,(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z677 13),(R u101 Z1898 101),(R u121 Z3149 121),(R Z5458 u22 22)⟩,⟨Z819,(R u44 Z2242 44),Z3525,Z6940⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7440,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u24 Z1219 24),Z2626,(R Z4254 u22 22)⟩,⟨⟨Z496,(R (R Z7757 u34 34) u98 98),Z496,Z496⟩,(R u91 Z1586 91),(R u24 Z2863 24),(R (R Z4852 u8 8) u72 72)⟩,⟨Z709,(R u37 Z1971 37),Z3251,Z5789⟩,⟨Z911,(R Z2353 u38 38),Z3663,Z7022⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7477,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1380 91),Z2684,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z7790 u64 64) u128 128),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1658 u88 88) u128 128),(R u121 Z2931 121),Z5025⟩,⟨Z733,(R u121 Z2109 121),Z3378,Z6762⟩,⟨(R u91 Z979 91),Z2404,Z3754,(R (R Z7081 u64 64) u128 128)⟩⟩,⟨⟨⟨Z247,Z7534,Z247,Z247⟩,(R u91 Z1429 91),(R (R Z2777 u22 22) u38 38),(R (R Z4759 u8 8) u72 72)⟩,⟨(R Z613 u108 108),(R u44 (R u36 Z1826 36) 44),(R u121 Z2979 121),Z5161⟩,⟨Z784,(R (R Z2221 u108 108) u123 123),Z3447,(R (R Z6862 u64 64) u128 128)⟩,⟨(R Z1037 u88 88),(R u44 Z2442 44),Z3830,Z7165⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7193,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R u44 Z2453 44),Z3861⟩,⟨⟨(R Z294 u72 72),(R (R Z7688 u34 34) u98 98),(R Z294 u72 72),(R Z294 u72 72)⟩,(R (R (R Z1498 u77 77) u85 85) u89 89),Z2786,(R (R Z4773 u8 8) u72 72)⟩,⟨(R u13 (R Z639 u5 5) 13),(R u44 (R u36 Z1838 36) 44),(R (R Z3100 u123 123) u128 128),Z5277⟩,⟨(R Z799 u8 8),(R u44 Z2229 44),Z3473,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z7256 u34 34) u64 64) u98 98) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2574,(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z406,(R (R Z7739 u34 34) u98 98),Z406,Z406⟩,Z1541,Z2837,(R (R Z4817 u8 8) u72 72)⟩,⟨Z682,(R u101 Z1935 101),Z3192,(R Z5473 u22 22)⟩,⟨(R Z829 u72 72),(R u37 Z2290 37),Z3551,(R (R Z6982 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7448 u34 34) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1329 u25 25),(R Z2642 u123 123),Z4387⟩,⟨⟨Z507,(R (R (R (R Z7762 u34 34) u64 64) u98 98) u128 128),Z507,Z507⟩,(R u91 Z1598 91),(R u24 Z2875 24),(R (R Z4872 u8 8) u72 72)⟩,⟨Z715,(R (R Z2035 u8 8) u38 38),Z3321,Z5797⟩,⟨Z932,Z2367,Z3689,(R (R Z7030 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7486,(R Z162 u8 8),(R Z162 u8 8)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2703 37),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u44 Z578 44),Z7835,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u36 Z1770 36),(R u121 Z2942 121),Z5051⟩,⟨Z760,(R (R Z2164 u98 98) u108 108),Z3388,(R (R Z6796 u34 34) u98 98)⟩,⟨(R u24 Z1002 24),Z2421,Z3810,(R (R Z7131 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7205 u34 34) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1139,(R (R Z2482 u108 108) u128 128),Z3874⟩,⟨⟨Z298,(R (R Z7693 u34 34) u98 98),Z298,Z298⟩,Z1503,Z2793,(R (R Z4785 u8 8) u72 72)⟩,⟨(R u13 (R Z644 u5 5) 13),(R u37 Z1883 37),(R u57 Z3106 57),Z5384⟩,⟨Z804,(R u44 Z2235 44),Z3491,Z6899⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7291 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1197 u85 85) u88 88),(R Z2590 u98 98),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z7744 u34 34) u98 98),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z1549,(R Z2853 u103 103),(R (R Z4827 u8 8) u72 72)⟩,⟨Z686,(R Z1957 u98 98),(R Z3205 u128 128),(R Z5491 u22 22)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2310 101),Z3577,(R (R Z6995 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z7452 u34 34) u64 64) u98 98) u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1351,Z2651,Z4536⟩,⟨⟨Z511,(R (R Z7766 u34 34) u98 98),Z511,Z511⟩,(R u24 Z1623 24),Z2891,(R (R Z4895 u8 8) u72 72)⟩,⟨(R Z719 u77 77),(R (R (R Z2060 u72 72) u100 100) u103 103),Z3341,Z5811⟩,⟨(R u27 Z945 27),Z2379,Z3742,Z7038⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7525 u34 34) u98 98),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R u91 Z1422 91),(R u101 Z2732 101),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z593,(R (R Z7841 u64 64) u128 128),Z593,Z593⟩,Z1791,(R u57 Z2951 57),(R Z5089 u22 22)⟩,⟨(R Z772 u77 77),Z2170,Z3415,(R (R Z6842 u34 34) u98 98)⟩,⟨Z1019,(R Z2432 u103 103),Z3817,(R (R Z7135 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7242,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1144 u85 85) u88 88),(R u121 Z2525 121),Z3880⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z7701,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1512,Z2802,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z674 13),(R u101 Z1891 101),(R u121 Z3137 121),(R Z5441 u22 22)⟩,⟨Z810,(R u44 Z2239 44),Z3521,Z6915⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7410 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1206 24),Z2600,Z4110⟩,⟨⟨Z486,(R (R Z7754 u34 34) u98 98),Z486,Z486⟩,(R u27 Z1572 27),Z2859,(R (R Z4847 u8 8) u72 72)⟩,⟨Z690,(R u37 Z1962 37),Z3211,Z5617⟩,⟨(R Z904 u22 22),Z2329,Z3614,(R (R Z6999 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7458,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1357 u89 89),Z2662,Z4679⟩,⟨⟨(R u91 Z548 91),Z7782,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1654 u88 88) u128 128),(R (R Z2910 u88 88) u128 128),(R Z4959 u22 22)⟩,⟨Z724,(R u121 Z2096 121),Z3373,(R (R Z6721 u34 34) u98 98)⟩,⟨(R u91 Z971 91),Z2398,Z3749,Z7076⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z7529 u34 34) u98 98),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,(R u91 Z1426 91),(R Z2748 u85 85),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨Z605,(R (R Z7848 u64 64) u128 128),Z605,Z605⟩,(R (R Z1814 u100 100) u103 103),(R u121 Z2976 121),Z5144⟩,⟨Z777,(R (R Z2217 u108 108) u123 123),Z3443,(R (R Z6846 u34 34) u98 98)⟩,⟨Z1031,Z2437,Z3823,Z7160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7252 u34 34) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 (R u21 Z1151 21) 24),Z2554,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7735 u34 34) u98 98),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1534,Z2830,(R (R (R Z4808 u8 8) u22 22) u72 72)⟩,⟨(R u13 Z678 13),(R u101 Z1901 101),(R u121 Z3150 121),(R Z5459 u22 22)⟩,⟨(R Z824 u72 72),(R u44 (R u36 Z2243 36) 44),Z3545,Z6941⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7442,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u24 (R (R Z1224 u8 8) u22 22) 24),Z2627,Z4299⟩,⟨⟨Z497,(R (R (R (R Z7758 u34 34) u64 64) u98 98) u128 128),Z497,Z497⟩,(R u91 Z1590 91),(R u24 Z2866 24),(R (R Z4855 u8 8) u72 72)⟩,⟨Z710,(R u37 Z1972 37),Z3257,Z5790⟩,⟨Z920,(R Z2354 u38 38),Z3665,Z7024⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7478 u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1381 91),Z2691,(R (R (R Z4736 u8 8) u22 22) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7795 u64 64) u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2932 121),Z5029⟩,⟨(R u13 Z739 13),Z2117,Z3380,(R (R Z6783 u34 34) u98 98)⟩,⟨(R u91 Z980 91),Z2412,Z3756,(R (R Z7085 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z7554,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1430 91),Z2780,(R (R Z4761 u8 8) u72 72)⟩,⟨(R Z614 u108 108),(R u44 (R u36 Z1827 36) 44),(R u121 Z2981 121),(R Z5211 u22 22)⟩,⟨Z787,(R u44 Z2224 44),Z3449,Z6872⟩,⟨(R Z1038 u88 88),Z2444,Z3833,(R (R Z7166 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17271 ok17271)
