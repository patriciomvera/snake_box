import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 954862086377865268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 9372062974519473537064) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 630578723212591112) (lf 1941613) (lf 1941613))) (node (node (lf 40133852209159) (lf 3219847) (lf 40133852209159) (lf 40133852209159)) (node (lf 1369129474381430824) (lf 1026937272601968724) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8855446076609906966728) (lf 8265006135112823734324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389599349) (lf 9395634188) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 1080971123154092056) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 783709907710230552) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 1062947927477813256) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980484285) (lf 84672327663636) (lf 16980484285) (lf 16980484285))) (node (node (lf 8043618172539944263818) (lf 878304193193394216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 7822284261949826400280) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 13154312260) (lf 15504023779) (lf 15504023779)) (node (lf 3473689) (lf 108864805060676) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 1008908580441292858) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695939) (lf 1116994973712973882) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 9127198728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7379454317793297612932) (lf 86871083409438) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93089501971846011145191444) (lf 1080981571400237142) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531287650685304900) (lf 9150593972437638709312) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549813) (lf 891789696731316236) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 878307490923020316) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 95669055520814) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 1112496869495832588) (lf 14967070931) (lf 14967070931)) (node (lf 70927023808609) (lf 936830091722620948) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953567416) (lf 7084360458003596869660) (lf 12953567416) (lf 12953567416)) (node (lf 13134604257418382180388) (lf 1048627) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408169) (lf 891802890870849572) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 163831125229602) (lf 963877535526600768) (lf 163831125229602) (lf 163831125229602)) (node (lf 13758931085) (lf 1117010366875762774) (lf 13758931085) (lf 13758931085)) (node (lf 8657969261) (lf 891787497708060680) (lf 8657969261) (lf 8657969261))) (node (node (lf 7526974222789667537028) (lf 109964250185800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123072213014) (lf 1135030264486920288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623416) (lf 1062926486464200716) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 963865987433283630) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135030265628426396) (lf 806234502782550030) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 3195139) (lf 129752707727386) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 125355869429860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565910645915652) (lf 954857689606422558) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 107764152565808) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 999913472794427440) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 3288719399) (lf 963880284506996808) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 7379562416274619760686) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 1062924287440945160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842263877932630150) (lf 139647641542782) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1135033563021803622) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 9127780360) (lf 15101255881) (lf 15101255881)) (node (lf 16846250171) (lf 738668407435853838) (lf 16846250171) (lf 16846250171))) (node (node (lf 828746454143238280) (lf 1008893187278503966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9298023808194401697948) (lf 1144019868133081152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612375) (lf 12013748250) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 122056797306916) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 1008901983371526190) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 6641611585233067819048) (lf 1646665) (lf 1646665)) (node (lf 16175112361) (lf 1112503470458011718) (lf 16175112361) (lf 16175112361)) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 1026927929504596020) (lf 6912598055) (lf 6912598055)) (node (lf 13490495625) (lf 954858790057574446) (lf 13490495625) (lf 13490495625)) (node (lf 200119438671981) (lf 6936615357632695353352) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11216124835161333678120) (lf 1080980471888609364) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8855446076609772716176) (lf 9371810779537410097204) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 114358605185036) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 864776900026302492) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 12013633548) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8658083903) (lf 9932505108) (lf 8658083903) (lf 8658083903))) (node (node (lf 15944730714125) (lf 954855489308098600) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 9298167903037351002136) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 13288529990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277083) (lf 13154385988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 1080966174479351866) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 1080969475228827712) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 114358336749576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171595) (lf 107213659177000) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 1135024766928781398) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685190164) (lf 9371981922920320254016) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9298276040562678857908) (lf 7231970430594467725324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230220957885309074) (lf 954870333855924252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504349) (lf 116559776448596) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101288605) (lf 936847138179645452) (lf 15101288605) (lf 15101288605)) (node (lf 70927023611969) (lf 8191201126827155750932) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 846763051944411276) (lf 107214062059566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 9150449837458353291292) (lf 581699) (lf 581699)) (node (lf 130307497681093) (lf 98417296932900) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162411) (lf 8191237164420267802660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 1026927930309902400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1144046258291196016) (lf 1695823) (lf 1695823)) (node (lf 8657969201) (lf 7231970428395444469768) (lf 8657969201) (lf 8657969201))) (node (node (lf 1171471) (lf 123154967126112) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 1080989264223535204) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 9298276029010826690656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523849851) (lf 6051225688587089690638) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 1116988374764159022) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690034719) (lf 891811142040076302) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326211) (lf 936833390257504282) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 136350985707640) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1144008873956327454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 135803645329456) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 7674737350748855124028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 1035937878545055816) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 8265042160611307880494) (lf 14966972559) (lf 14966972559)) (node (lf 2007251) (lf 7305550241306580729868) (lf 2007251) (lf 2007251))) (node (node (lf 114908697059469) (lf 94568201674776) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639541) (lf 1117024662070427760) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 135798813229064) (lf 16711868569) (lf 16711868569)) (node (lf 70926889607277) (lf 882783596853985294) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 50031738724379) (lf 1080950781316562974) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 1144037460319125600) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 98416625844250) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326221) (lf 13153894448) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436579) (lf 1035935128356700206) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 9297942731852075089960) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712081609) (lf 1062963873282097232) (lf 16712081609) (lf 16712081609)) (lf 3522881)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 1646729) (lf 1116988376643207214) (lf 1646729) (lf 1646729)) (node (lf 132507057873069) (lf 8190993954647226564616) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 8855301948771138011194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564533) (lf 738667307924226060) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 756690508633669660) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 94569275457576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 806234502648332300) (lf 6376087579) (lf 6376087579)) (node (lf 140204511772862) (lf 114359142055956) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1279055281468424212) (lf 1008898684836642856) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 35738356260913) (lf 7084306414808068325404) (lf 35738356260913) (lf 35738356260913)) (node (lf 64328745918533) (lf 16577593424) (lf 64328745918533) (lf 64328745918533)) (node (lf 3359007) (lf 13288603718) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1135014320964337722) (lf 12416524453) (lf 12416524453)) (node (lf 1925259) (lf 1008916279237279816) (lf 1925259) (lf 1925259)) (node (lf 8523751471) (lf 738665108900970504) (lf 8523751471) (lf 8523751471))) (node (node (lf 147336437276676) (lf 95667175841838) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702859460757) (lf 1026943873429831776) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007253) (lf 9298276011418640646208) (lf 2007253) (lf 2007253)) (node (lf 974935) (lf 8707745985290935238668) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 131952939237488) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101239453) (lf 1062947927746248716) (lf 15101239453) (lf 15101239453)) (node (lf 70926889525345) (lf 936830094944108564) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10551960982613777367054) (lf 105564660129856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1728707) (lf 9371846795140289593372) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 891811143516471332) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 936838891037130788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 129754989961356) (lf 1080971125838446656) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 6862999539014284247086) (lf 5436465167) (lf 5436465167)) (node (lf 62129722499121) (lf 8707745983091911983112) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1216014783430770703) (lf 126453502009446) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466519) (lf 1135032459752079460) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 9372063014101892137072) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 9529851918) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 878300893987373086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472877) (lf 1080962876280012852) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451415) (lf 12013699092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 139649520590974) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 783720904437121064) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15504023721) (lf 882808889044140092) (lf 15504023721) (lf 15504023721)) (node (lf 3522871) (lf 8707800059272789360708) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 11745411214) (lf 1117002671837872200) (lf 11745411214) (lf 11745411214)) (node (lf 1513271052884099144) (lf 9150593962542034059310) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023635) (lf 666609713886167052) (lf 2023635) (lf 2023635))) (node (node (lf 936828446616682632) (lf 864774700667502616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825541145) (lf 1144046259834699888) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 891787497708085256) (lf 16711852233) (lf 16711852233)) (node (lf 14020102025499227619388) (lf 7231970431693979353102) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10404369013426501156891) (lf 1135014319085289502) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 1144050654458658936) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 11006828580) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 15838576688) (lf 3293455) (lf 3293455))) (node (node (lf 125906229469349) (lf 1135002772938129454) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 9297969753449839362088) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664420122824) (lf 5239505895649074839560) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 864793392365174842) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 1080962878159061044) (lf 1679555) (lf 1679555)) (node (lf 139104396091597) (lf 7305577260705321746440) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110512261177481) (lf 83572548526104) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 9298167921729048674362) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 8191093036038052151308) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980732527781374738436) (lf 810733704162213916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126004373065261234) (lf 864783497096069160) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1827035) (lf 98415686320140) (lf 1827035) (lf 1827035)) (node (lf 70927023841393) (lf 6936714443421567451156) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10537361557) (lf 1080971124227833896) (lf 10537361557) (lf 10537361557)) (node (lf 106115624304824) (lf 864785696924631068) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382426180) (lf 15838576691) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227941) (lf 129757271130206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 163831125229602) (lf 900827140743299136) (lf 163831125229602) (lf 163831125229602)) (node (lf 15906513101) (lf 963886880033259604) (lf 15906513101) (lf 15906513101)) (node (lf 1648386740367179822) (lf 8191093033839028895752) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 86321394720901) (lf 107214867136570) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 1080987068958376032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 8855401035659521736776) (lf 16443416725) (lf 16443416725)) (node (lf 2023639) (lf 891789700623810572) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 1080949681804935196) (lf 10268893331) (lf 10268893331)) (node (lf 11658900736126696767516) (lf 810743600102408238) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1008926177527169180) (lf 806229005224329230) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70926621089857) (lf 107762474844186) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122608365592719) (lf 116561320181844) (lf 122608365592719) (lf 122608365592719)) (node (lf 55530236715013) (lf 9298275991627431346204) (lf 55530236715013) (lf 55530236715013)) (node (lf 134706081079493) (lf 1062947929356861476) (lf 134706081079493) (lf 134706081079493)) (node (lf 3309873) (lf 999906875724562480) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 1135014321366990912) (lf 4228259887) (lf 4228259887)) (node (lf 778319) (lf 9297969756748374245422) (lf 778319) (lf 778319)) (node (lf 958563) (lf 8707754990291166740488) (lf 958563) (lf 958563))) (node (node (lf 96217938927759) (lf 136349106659448) (lf 96217938927759) (lf 96217938927759)) (node (lf 1368215) (lf 1080990367493259366) (lf 1368215) (lf 1368215)) (node (lf 15101255893) (lf 806222407751811080) (lf 15101255893) (lf 15101255893)) (node (lf 16980598971) (lf 114358739402766) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 954849991749959710) (lf 10268893321) (lf 10268893321)) (node (lf 139100905971869) (lf 1008911879311720512) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 1112496870032703508) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 103365099356196) (lf 3227913) (lf 3227913))) (node (node (lf 55528894308389) (lf 864786795295408174) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 1008900885806055464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999657) (lf 1112497972765573188) (lf 16711999657) (lf 16711999657)) (node (lf 3506491) (lf 936857582734803014) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 1144024269602144328) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353737) (lf 9298276001523035996206) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 84671790792716) (lf 1859763) (lf 1859763))) (node (node (lf 114358941221000) (lf 1008889888743620632) (lf 114358941221000) (lf 114358941221000)) (node (lf 12416622761) (lf 1144050657881211000) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 936823494652878856) (lf 15101141145) (lf 15101141145)) (node (lf 16980598973) (lf 882783600880680974) (lf 16980598973) (lf 16980598973))) (node (node (lf 102815008792731) (lf 107213927809064) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 7084333434206809341976) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 2023472) (lf 15101321425) (lf 15101321425)) (node (lf 3277077) (lf 114361826410556) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113757855906) (lf 878304193998700596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646791) (lf 9298023796645367906344) (lf 1646791) (lf 1646791)) (node (lf 1117024664285675688) (lf 7231754255613330292744) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 954870335466537012) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 810743601981456430) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930661) (lf 78074452492296) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 11216124835161333678120) (lf 1026937276360065108) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8265082710607389065360) (lf 8855301945472603127860) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131109) (lf 103363488743436) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 1116976279800709144) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1080947483117223960) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 98415418540040) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1139548161054703804) (lf 7231817312605183361044) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8043618171440365453450) (lf 864783496760524840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 8265006119719660945432) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 16577495108) (lf 15772459235) (lf 15772459235)) (node (lf 3490073) (lf 114362363281476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 1008913531397734458) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794255) (lf 1135009372222488634) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 103363220307976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793767399558) (lf 107212988088350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 93091568025198314593337380) (lf 1117010364661170262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531270608053633044) (lf 9298167925027583557696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443547861) (lf 936825693676109836) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 900805696709787676) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026805) (lf 98967590404148) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 891811141905858572) (lf 16846151899) (lf 16846151899)) (node (lf 70927023808577) (lf 1062930883168043028) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10537312397) (lf 1144006673658003496) (lf 10537312397) (lf 10537312397)) (node (lf 12953551032) (lf 7379508363183486566428) (lf 12953551032) (lf 12953551032)) (node (lf 15906676963) (lf 1466496) (lf 15906676963) (lf 15906676963)) (node (lf 3457321) (lf 7231970443788607258660) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1008911878976176192) (lf 103915460010125) (lf 103915460010125)) (node (lf 1941709) (lf 1117015864433901664) (lf 1941709) (lf 1941709)) (node (lf 7584194641) (lf 936823494652854280) (lf 7584194641) (lf 7584194641))) (node (node (lf 7527046280383705464964) (lf 116557897359444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515699) (lf 1144037459983581280) (lf 1515699) (lf 1515699)) (node (lf 52232641372183) (lf 9372081006510169096264) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 81373390077966) (lf 2040053) (lf 2040053))) (node (node (lf 10671546503) (lf 1144000076588236828) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021045) (lf 1026916382216585262) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 98415820537870) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 10335813658) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552427150) (lf 125357413204068) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172896167502018) (lf 1080958479173025822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024071) (lf 135802839924784) (lf 6913024071) (lf 6913024071)) (node (lf 3506485) (lf 1062971565098647600) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 4228259887) (lf 1008916277022687304) (lf 4228259887) (lf 4228259887)) (node (lf 14027448463) (lf 8486367060699206123566) (lf 14027448463) (lf 14027448463)) (node (lf 2023669) (lf 78074720927756) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581174410) (lf 139651064135806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4362543157) (lf 1144040758518464614) (lf 4362543157) (lf 4362543157)) (node (lf 16711950551) (lf 16577003528) (lf 16711950551) (lf 16711950551)) (node (lf 16846119099) (lf 7231862345302922264590) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401632412) (lf 1080973871396290632) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612319) (lf 10335739930) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927599102173188) (lf 1008913530592428078) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 44535120453701) (lf 7084333443002902364200) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 1062958375723958342) (lf 16711983305) (lf 16711983305)) (lf 3375425)))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 1080962875944468532) (lf 11342766243) (lf 11342766243)) (node (lf 1712329) (lf 1008901985586118702) (lf 1712329) (lf 1712329)) (node (lf 200119438647396) (lf 7231763262812585050120) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 9740205152083657170950) (lf 3473789) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369155863667154984) (lf 1117009265149542484) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5839167571) (lf 9371846808334429126708) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 122055186694156) (lf 8389566549) (lf 8389566549))) (node (node (lf 29138736029715) (lf 1143997877564981272) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228358203) (lf 94568604368926) (lf 4228358203) (lf 4228358203)) (node (lf 1794139) (lf 9396215820) (lf 1794139) (lf 1794139)) (node (lf 70927023595583) (lf 103364025614356) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 33537051025429) (lf 954870334661230632) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 9371954879332323426328) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 13959299123) (lf 1876069) (lf 1876069)) (node (lf 3293467) (lf 114362497499206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1080971125435793466) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 1116998272247857216) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 122054918258696) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269899) (lf 11543904395) (lf 1269899) (lf 1269899)) (node (lf 103916265447573) (lf 1144031962425442390) (lf 103916265447573) (lf 103916265447573)) (node (lf 1745107) (lf 9150666030031676768320) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 7305757406889440149516) (lf 991351) (lf 991351))) (node (node (lf 7822230218758660702340) (lf 963856091493089308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 117659288076374) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980336853) (lf 936825696293617676) (lf 16980336853) (lf 16980336853)) (node (lf 70926889590897) (lf 7305793440084505690132) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1302559) (lf 98967590363188) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9298023790048298139676) (lf 680003) (lf 680003)) (node (lf 130307497681061) (lf 846775147242684452) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195179) (lf 7674737337554715590692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (node (lf 103365704188044) (lf 1035933476740448320) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465223) (lf 1135043457082949752) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 7305757404690416893960) (lf 7583965233) (lf 7583965233))) (node (node (lf 43433863667727) (lf 123158389719136) (lf 43433863667727) (lf 43433863667727)) (node (lf 2023609) (lf 1080989267981631588) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 9372063005305799114848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 7305604285601620901902) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 107213927727134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557138589) (lf 1135002773273673774) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701911) (lf 999897533097164814) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 1062934181702926362) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 136352529481848) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7822203200455068467230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 122057803939888) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424567) (lf 8707755018878469062716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3506547) (lf 4764917767) (lf 4764917767)) (node (lf 385039) (lf 1080973871060746312) (lf 385039) (lf 385039)) (node (lf 1712209) (lf 8855337970971087274030) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 8190993956846249820172) (lf 2007219) (lf 2007219))) (node (node (lf 114908697059465) (lf 107213927677976) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543145) (lf 1135039056821846128) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 846775145363636232) (lf 15101239497) (lf 15101239497)) (node (lf 68727732019261) (lf 891790796242944014) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738740763) (lf 1080971123556745246) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592303) (lf 1035953268285292644) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 882803943590625306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162383) (lf 13288128560) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 1080971124630487086) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477224663142154248) (lf 9371729708147047514152) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16712081577) (lf 1112518864292118608) (lf 16712081577) (lf 16712081577)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1135014320561684532) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 1144009974407479342) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 8707502788712033533960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 417811) (lf 1144030862913814612) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 9150449853951027707962) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 6936714439023520940044) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 878294296783290396) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 783718703803252776) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107586587) (lf 738667312688955404) (lf 6107586587) (lf 6107586587)) (node (lf 1148555360443547838) (lf 122055723565076) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279055281468424204) (lf 1008913530189774888) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 70922862567473) (lf 783720903631814684) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328745918501) (lf 14898937907) (lf 64328745918501) (lf 64328745918501)) (node (lf 3440927) (lf 122059750096976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 1144016569262653498) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478226382986) (lf 1080973873275338824) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523669583) (lf 7231862342004387381256) (lf 8523669583) (lf 8523669583))) (node (node (lf 17985282052) (lf 107214061830190) (lf 17985282052) (lf 17985282052)) (node (lf 6936804533563976614036) (lf 1035951068926492768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1745045) (lf 9372062987713613070400) (lf 1745045) (lf 1745045)) (node (lf 2040055) (lf 882782501369053196) (lf 2040055) (lf 2040055))) (node (node (lf 2080579607) (lf 1026906486276390940) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311901) (lf 136350985748600) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980385949) (lf 1062926485860220940) (lf 16980385949) (lf 16980385949)) (node (lf 70926889525313) (lf 90170288537626) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 87421577519247) (lf 107215270019136) (lf 87421577519247) (lf 87421577519247)) (node (lf 1859779) (lf 9150593952646429409308) (lf 1859779) (lf 1859779)) (node (lf 16443547845) (lf 1112497970618089508) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 1062939680603734052) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3260781) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1116998270033264704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 7084360467899201519662) (lf 6375989319) (lf 6375989319)) (node (lf 70926083956785) (lf 882780302345797640) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 9961593105864873598982) (lf 126456924602470) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564839) (lf 1135032463510175844) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 9372081028500401651824) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 103363622961166) (lf 17114833147) (lf 17114833147))) (node (node (lf 1261038683667218440) (lf 864777999202385950) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472861) (lf 1135006071808557108) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364451359) (lf 16577101844) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 8707755000186771390490) (lf 3383707) (lf 3383707))) (node (node (lf 55528088969251) (lf 139651064365182) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 837764099965665320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 891816092325429308) (lf 16712081639) (lf 16712081639)) (node (lf 3359035) (lf 936856483223175236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 12752117902) (lf 1135017066589290568) (lf 12752117902) (lf 12752117902)) (node (lf 1513271053890756686) (lf 9150620984139798331438) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120639529) (lf 1135043454868357240) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 891811141637423112) (lf 14295834777) (lf 14295834777)) (node (lf 14020088513050675347516) (lf 7305793436785970806798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426366930962) (lf 1144001176099864606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 7084252369413516525592) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 417840) (lf 70925010329681) (lf 70925010329681)) (node (lf 3326223) (lf 1048624) (lf 3326223) (lf 3326223))) (node (node (lf 125906229502117) (lf 1135014320159031342) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 7084387486198430908456) (lf 14027399367) (lf 14027399367)) (node (lf 1080990369708572840) (lf 76974940848136) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 878307492936286266) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 864793394579767354) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 84671522357256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6198790635083801870468) (lf 107212585435160) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1466515) (lf 1026938372113596502) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 9298059838636526469184) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8707601870102859120652) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840614172431630340) (lf 878300893853155356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 900812294115098664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794259) (lf 76973800292364) (lf 1794259) (lf 1794259)) (node (lf 70927023841377) (lf 7231862348601457147924) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103914386186381) (lf 1116985075893731368) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304824) (lf 1116987276057837596) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382426148) (lf 15839158380) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309861) (lf 14899216478) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 19998818338) (lf 954868683447631936) (lf 19998818338) (lf 19998818338)) (node (lf 14027432077) (lf 1117009267364134996) (lf 14027432077) (lf 14027432077)) (node (lf 1648379043114500142) (lf 8707601867903835865096) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 95117487743109) (lf 105562781081664) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 1117015862219309152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 9371909869724328706120) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 8191291194421656813580) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 1080971123422527516) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 837765197866680366) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266031145116) (lf 12013649934) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70926620958785) (lf 108861986488346) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 855771350710796430) (lf 117659288035414) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953868501719538221060) (lf 9372062967922403770396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081079461) (lf 98417297588260) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326257) (lf 936857579513495600) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (node (lf 3288719375) (lf 1144019867797536832) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 7084387489496965791790) (lf 6375989263) (lf 6375989263)) (node (lf 958547) (lf 891787501600555016) (lf 958547) (lf 958547))) (node (node (lf 113810124972175) (lf 136352529252472) (lf 113810124972175) (lf 113810124972175)) (node (lf 2023591) (lf 1117019160754192486) (lf 2023591) (lf 2023591)) (node (lf 14430150857) (lf 806225706286743560) (lf 14430150857) (lf 14430150857)) (node (lf 17114816747) (lf 122055320911886) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268876937) (lf 954870333990141982) (lf 10268876937) (lf 10268876937)) (node (lf 139100905906333) (lf 1080969473349779520) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 1112497969544347668) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449))) (node (node (lf 10773132748219717271556) (lf 878307492130979886) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486430125394151096454) (lf 1116987276863143976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503794345) (lf 936856486645727300) (lf 15503794345) (lf 15503794345)) (node (lf 3522875) (lf 8707863110767084290118) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 963886881576763476) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085524113) (lf 8264979113515059462196) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 693631311650439180) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1144052853146370172) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 936847137911209992) (lf 16711950489) (lf 16711950489)) (node (lf 16980549869) (lf 8191246159524894654478) (lf 16980549869) (lf 16980549869))) (node (node (lf 120407194837147) (lf 878297596123529256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 8264925054926368129048) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 12617932860) (lf 15101321425) (lf 15101321425)) (node (lf 3375385) (lf 122058407919676) (lf 3375385) (lf 3375385))) (node (node (lf 8412490009117514285188) (lf 864790093830291508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512009) (lf 9371810772940340330536) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 7674476113383164837896) (lf 15906726115) (lf 15906726115)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 1008905281906409524) (lf 3154452519) (lf 3154452519)) (node (lf 1646789) (lf 864786797510000686) (lf 1646789) (lf 1646789)) (node (lf 1639378441600868452) (lf 6051171642093026263048) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369155862660497448) (lf 1035944475614822484) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8855378520966094717072) (lf 9150449850652492824628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131093) (lf 107761535320076) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 1116976280136253464) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 806222408020246540) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2089087) (lf 7674539170375017906196) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 878307491728326696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 9371846792941266337816) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 13288128563) (lf 15772475619) (lf 15772475619)) (node (lf 3162395) (lf 122058944790596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 10920724715757726105608) (lf 1026922978950807610) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925327) (lf 1144016571477246010) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 107761266884616) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454317793767399556) (lf 92368641548328) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 93091568025198314593337364) (lf 1117010368419266646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 9371954901322555981888) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443547829) (lf 999876089398820876) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 900827138327379996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 102266125287482) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 1112497969007476748) (lf 14967070875) (lf 14967070875)) (node (lf 70927023743073) (lf 7231970434992514236436) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12684861589) (lf 1144021519011135528) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 7379562406379015110684) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1048695) (lf 15369789637) (lf 15369789637)) (node (lf 3506473) (lf 7305793448880598712356) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 1008913531800387648) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679501) (lf 1135030262943416416) (lf 1679501) (lf 1679501)) (node (lf 7584194609) (lf 999873890375565320) (lf 7584194609) (lf 7584194609))) (node (node (lf 7527046286980976582794) (lf 116561319952468) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672326) (lf 9150666047623862812768) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039993) (lf 7231790287708884205582) (lf 2039993) (lf 2039993))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 103916399599773) (lf 1035923581471342638) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690034775) (lf 846775145766289422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 7231862351899992031258) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 131952939196528) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1116987276192055326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238163494748198) (lf 108863664209968) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522869) (lf 129750962896944) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 1008916280780783688) (lf 3288719375) (lf 3288719375)) (node (lf 14966972615) (lf 8855301942174068244526) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 639588116121894924) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574514024582) (lf 878287699444989976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639465) (lf 1144040762276560998) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 806234502379896840) (lf 15101255833) (lf 15101255833)) (node (lf 9372081034554964132026) (lf 7305649321597894688782) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32437673631771) (lf 1026907585788018718) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298010295745849426076) (lf 1080987065535823968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202699579551) (lf 16577151002) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 11006902308) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552483) (lf 1026916381881040942) (lf 95119098552483) (lf 95119098552483)) (node (lf 40136939708425) (lf 8264925063722461151272) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983273) (lf 1112518863621029958) (lf 16711983273) (lf 16711983273)) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1080971125033140276) (lf 11745435815) (lf 11745435815)) (node (lf 14027399305) (lf 1026916384095633454) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441600868452) (lf 7305550239107557474312) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9740205152083657170948) (lf 3506557) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 434227) (lf 1117009268907638868) (lf 434227) (lf 434227)) (node (lf 6107603027) (lf 9298167918430513791028) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 129751768203276) (lf 8389566517) (lf 8389566517))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124059) (lf 900806796556959774) (lf 4094124059) (lf 4094124059)) (node (lf 6376087635) (lf 16577036300) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186634616894) (lf 107762072190996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025421) (lf 963862688562855976) (lf 33537051025421) (lf 33537051025421)) (node (lf 9371810785588751483038) (lf 9150666008041444212760) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162520133) (lf 13960110160) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326235) (lf 122059079008326) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 1116994971498381370) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 1135012670757371968) (lf 1925339) (lf 1925339)) (node (lf 8523751527) (lf 129751499767816) (lf 8523751527) (lf 8523751527))) (node (node (lf 1155085) (lf 13087637648) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 1144031966183538774) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 9298239982621621616704) (lf 14295916741) (lf 14295916741)) (node (lf 1040503) (lf 7305793435686459179020) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957683957892) (lf 963877533110681628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860061) (lf 123156846215264) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698586269) (lf 1112503466565697548) (lf 14698586269) (lf 14698586269)) (node (lf 70926889590881) (lf 8191237155624174780436) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 34636696870927) (lf 107214464712756) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 9371810766343270563868) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 882803944261713956) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 891802894763343908) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 129754989961380) (lf 1035935129564659776) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376005711) (lf 1144050656337707128) (lf 6376005711) (lf 6376005711)) (node (lf 70926084186193) (lf 7305793433487435923464) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1216014782356905990) (lf 125353990381668) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564851) (lf 1117018061242564708) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 9372081019704308629600) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 693632416530776078) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261021641035644936) (lf 878297595452440606) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139101174472885) (lf 1144009972528431150) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690001951) (lf 1062947927880466446) (lf 53332690001951) (lf 53332690001951)) (node (lf 3482023) (lf 7231970438291049119770) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 138550008963196) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8855220868584682405918) (lf 1630279) (lf 1630279)) (node (lf 16175128805) (lf 129754385449008) (lf 16175128805) (lf 16175128805)) (node (lf 3473719) (lf 8191246189211708604484) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3539315) (lf 9597689991) (lf 9597689991)) (node (lf 104465350049934) (lf 1080973874818842696) (lf 104465350049934) (lf 104465350049934)) (node (lf 12396716473473078771784) (lf 9371846805035894243374) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056439) (lf 639588121490604044) (lf 2056439) (lf 2056439))) (node (node (lf 114908697043081) (lf 810731505138958360) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543129) (lf 1135039060579942512) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 882803942382665736) (lf 16711950549) (lf 16711950549)) (node (lf 70926889558125) (lf 999877188910448654) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 1144039659342381156) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161129118) (lf 11006271524) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 13959299120) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 1116988374428614702) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 6862999535715749363752) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 135803645722704) (lf 16174882985) (lf 16174882985)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1144013270727770164) (lf 15503581351) (lf 15503581351)) (node (lf 181425459019842) (lf 837768498280611892) (lf 181425459019842) (lf 181425459019842)) (node (lf 139104396091621) (lf 639585922467348488) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482931) (lf 1144030866671910996) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 9371810782835944980538) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 7231862344203410636812) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801187861) (lf 94568470110236) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 810740301567524904) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 1112479277309526028) (lf 8255135771) (lf 8255135771)) (node (lf 140204243140798) (lf 129752305074196) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279055281468375052) (lf 1026927928699289640) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11806208975238779568176) (lf 810742501396086812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 59930162274341) (lf 14899142750) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178789) (lf 129756331606096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 1144021520219095098) (lf 12416524425) (lf 12416524425)) (node (lf 14027432133) (lf 1135017068803883080) (lf 14027432133) (lf 14027432133)) (node (lf 8523669551) (lf 7305649318299359805448) (lf 8523669551) (lf 8523669551))) (node (node (lf 17985404941) (lf 98965711314996) (lf 17985404941) (lf 17985404941)) (node (lf 9002857885867424759972) (lf 1035951072684589152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 9372081002112122585152) (lf 16443416773) (lf 16443416773)) (node (lf 2089207) (lf 7674737324360576057356) (lf 2089207) (lf 2089207))) (node (node (lf 5838675991) (lf 1026927927893983260) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 138550009004156) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980287645) (lf 1112518859728715788) (lf 16980287645) (lf 16980287645)) (node (lf 70926889394241) (lf 10335158298) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 105014032031887) (lf 109964250415176) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 936847139790258212) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 882808885621522480) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 1116999922857476160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647239) (lf 8855247898978539700270) (lf 647239) (lf 647239)) (node (lf 16175177937) (lf 7674737322161552801800) (lf 16175177937) (lf 16175177937))) (node (node (lf 87420906365063) (lf 131951060148336) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564823) (lf 1144039659006836836) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 9372081032898448162936) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 107761669537806) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038683667202056) (lf 878307491057238046) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 103915996946589) (lf 864793392700719162) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364418591) (lf 98416223191060) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178761) (lf 936833393478991898) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 878300895061114926) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 864785697729937448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128777) (lf 1062952878165819452) (lf 16175128777) (lf 16175128777)) (node (lf 3391803) (lf 8191291226307494019142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 104465350049934) (lf 1135017070347386952) (lf 104465350049934) (lf 104465350049934)) (node (lf 123709085573265) (lf 9298194936729743179822) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403))) (node (node (lf 114358941237388) (lf 900827138058944536) (lf 114358941237388) (lf 114358941237388)) (node (lf 8120639513) (lf 1135043458626453624) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 891787500996575240) (lf 16711852185) (lf 16711852185)) (node (lf 16980599021) (lf 8191237152325639897102) (lf 16980599021) (lf 16980599021))) (node (node (lf 10404369013426501148690) (lf 1144021518340046878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228243487) (lf 8264843990133075312664) (lf 4228243487) (lf 4228243487)) (node (lf 193522637217886) (lf 1466416) (lf 193522637217886) (lf 193522637217886)) (node (lf 3195157) (lf 107764756545596) (lf 3195157) (lf 3195157))) (node (node (lf 125906229436549) (lf 1144009972192886830) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399367) (lf 9297996775047603634216) (lf 14027399367) (lf 14027399367)) (node (lf 1117019166727536808) (lf 6051162634893771505672) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 900827140340645946) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925325) (lf 900822191598796858) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 693629112627183624) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7379382255801213173892) (lf 85771571781660) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 1026938375871692886) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9371846814931498893376) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 738667313292935180) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371454885892) (lf 878304192388087836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486450842) (lf 1026913083681701928) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2056411) (lf 135799081664524) (lf 2056411) (lf 2056411)) (node (lf 70927023841345) (lf 7674584206371291693076) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10537361549) (lf 1116999921246863400) (lf 10537361549) (lf 10537361549)) (node (lf 106115624304824) (lf 1135001674567352348) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134568224772871192612) (lf 15838666860) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326245) (lf 15838740588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 19998916654) (lf 954870336271843392) (lf 19998916654) (lf 19998916654)) (node (lf 1679557) (lf 1135023665873649748) (lf 1679557) (lf 1679557)) (node (lf 1648386740366983214) (lf 738665114269679624) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 95118293082253) (lf 107215269789760) (lf 95118293082253) (lf 95118293082253)) (node (lf 466967) (lf 1117015865977405536) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 9371954905720602493000) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 8707800028486463782924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429659287) (lf 1116978478823964700) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187757) (lf 864786795630952494) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135030266031079580) (lf 9530433550) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70926084087873) (lf 114359544709146) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 999886538786652302) (lf 123156846174304) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940559313576148996) (lf 9372080982320913285148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497435301) (lf 135800692932644) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 999907975236206640) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401455) (lf 1144021520621748288) (lf 401455) (lf 401455)) (node (lf 647183) (lf 9150422825756193669166) (lf 647183) (lf 647183)) (node (lf 974947) (lf 8191291192222633558024) (lf 974947) (lf 974947))) (node (node (lf 6420178585566483398790) (lf 138548129915004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2023575) (lf 1117019164512288870) (lf 2023575) (lf 2023575)) (node (lf 16711868629) (lf 9127223304) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 129751902421006) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393365) (lf 963857191004717086) (lf 12416393365) (lf 12416393365)) (node (lf 7084401006900703232156) (lf 1116998270368809024) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025097375) (lf 936847138716516372) (lf 123710025097375) (lf 123710025097375)) (node (lf 3326217) (lf 108862657576996) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599102173218) (lf 900827139535339566) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486466154191170060422) (lf 1135001675372658728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 1062957276212330564) (lf 16712081637) (lf 16712081637)) (node (lf 3195197) (lf 1062958372301406278) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 1008922874092453972) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178546321) (lf 7379562419573154644020) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056518695862450) (lf 7231817308207136849932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1026927927625547800) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 1144052856904466556) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 936823497270362120) (lf 16711753881) (lf 16711753881)) (node (lf 139104664527037) (lf 891790800135438350) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6862900449933387776138) (lf 810740301231980584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 9371729699350954491928) (lf 12953575583) (lf 12953575583)) (node (lf 1843409) (lf 13153894451) (lf 1843409) (lf 1843409)) (node (lf 3408153) (lf 129754989428796) (lf 3408153) (lf 3408153))) (node (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 8855337967672552390696) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 8190984947447971807240) (lf 16846266603) (lf 16846266603)) (lf 3227975))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 1008913530995081268) (lf 6912548903) (lf 6912548903)) (node (lf 13490495625) (lf 900815594529030190) (lf 13490495625) (lf 13490495625)) (node (lf 200118633341028) (lf 639585917098639368) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369155863667154990) (lf 1080980468130512980) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8855446076609906933904) (lf 9298023803242437673012) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131061) (lf 108861046964236) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 1134990678310223896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 94568470151196) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 9395658764) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8658083935) (lf 90169885884436) (lf 8658083935) (lf 8658083935))) (node (node (lf 1286173) (lf 900827139132686376) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9150593950447406153752) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 13289021510) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 129755526299716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145800) (lf 1026927929907249210) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695883) (lf 1008911881190768704) (lf 1695883) (lf 1695883)) (node (lf 9298240007368015970476) (lf 108860778528776) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155211) (lf 92368640958504) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 1135024763170685014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 9298194946625347829824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 1062926485121531916) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 954848892238331932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 105564660170816) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 936825693676134412) (lf 16846119067) (lf 16846119067)) (node (lf 70927023743041) (lf 7305757411287486660628) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12684861581) (lf 95669055479854) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 7822284264148849655836) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 2023552) (lf 15369789605) (lf 15369789605)) (node (lf 3522857) (lf 7674728330355460833316) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1026926277485690944) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 1135039059036438640) (lf 15906480269) (lf 15906480269)) (node (lf 8657969233) (lf 1062924286098276360) (lf 8657969233) (lf 8657969233))) (node (node (lf 7527046286980775231620) (lf 117657408987222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515687) (lf 1035953271707844708) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 9372026976508780085344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 84671925010446) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 756691608145297438) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021037) (lf 1080959577745129518) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 882803942785318926) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 882790193923751962) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 131954482970736) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1135001674701570078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007367) (lf 135802974158896) (lf 15504007367) (lf 15504007367)) (node (lf 3359031) (lf 7305793462074738245692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 1026930679290298440) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 9298023799943902789678) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 7231763265011608305676) (lf 2007267) (lf 2007267))) (node (node (lf 79724190736521) (lf 878294296514854936) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 1117024658312331376) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 98415417884680) (lf 14430052505) (lf 14430052505)) (node (lf 2072701) (lf 8191093037137563779086) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 1026927928028200990) (lf 50029859676187) (lf 50029859676187)) (node (lf 9298023808193998979228) (lf 1117015862554853472) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699514015) (lf 806234503587856410) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293453) (lf 12616958000) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063587) (lf 1035923581135798318) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535120453641) (lf 9150368779262130241576) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369576617) (lf 108863664685126) (lf 15369576617) (lf 15369576617)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 1116991672963498036) (lf 11342766215) (lf 11342766215)) (node (lf 14027399305) (lf 1080959579624177710) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091627) (lf 7674485120582419595272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 483379) (lf 1135023663659057236) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 9396289548) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 711654512359882780) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254890043) (lf 1080950781652107294) (lf 8254890043) (lf 8254890043)) (node (lf 8255168603) (lf 738667308125552652) (lf 8255168603) (lf 8255168603)) (node (lf 140204511772894) (lf 108861583835156) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 33537050976269) (lf 963877533915988008) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 6862945485923151052828) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 13959618640) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 1116999922454822970) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794187) (lf 1144019870012129344) (lf 1794187) (lf 1794187)) (node (lf 7584145455) (lf 9127854088) (lf 7584145455) (lf 7584145455))) (node (node (lf 147336437276676) (lf 95667176431662) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702859460773) (lf 1026943869671735392) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745093) (lf 9372026958916594040896) (lf 1745093) (lf 1745093)) (node (lf 974951) (lf 8191237151226128269324) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309060) (lf 1008892087766876188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221977629) (lf 125355869470820) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386005) (lf 1062926485121556492) (lf 16980386005) (lf 16980386005)) (node (lf 70926889590849) (lf 8707754996888236507156) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52228882915343) (lf 107214867365946) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1112496871106445348) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 8191291207615796346916) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 129753983254668) (lf 1080969473014235200) (lf 129753983254668) (lf 129753983254668)) (node (lf 663631) (lf 1144052855360962684) (lf 663631) (lf 663631)) (node (lf 70926084186161) (lf 8191237149027105013768) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1216014783430647814) (lf 125357412974692) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466535) (lf 1117018065000661092) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 9298276037806919712880) (lf 14430134471) (lf 14430134471)) (node (lf 8523833435) (lf 90169483231246) (lf 8523833435) (lf 8523833435))) (node (node (lf 1261038683667218452) (lf 810734803673841694) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115557073053) (lf 864790094165835828) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701855) (lf 98415821193230) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795))) (node (node (lf 1017911383462019235) (lf 138551552737404) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 56630687899719) (lf 9371846796239801221150) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 882808893070671932) (lf 16711999717) (lf 16711999717)) (node (lf 3506487) (lf 891820486949388356) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 12752117926) (lf 1117002668079775816) (lf 12752117926) (lf 12752117926)) (node (lf 1513262256791076936) (lf 8855446057362144362542) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023651) (lf 81373255860236) (lf 2023651) (lf 2023651))) (node (node (lf 79724123619464) (lf 878300893584719896) (lf 79724123619464) (lf 79724123619464)) (node (lf 8120705081) (lf 1144046256076603504) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 1112496869227397128) (lf 15101239449) (lf 15101239449)) (node (lf 70926889492541) (lf 1062927584633159694) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523358271) (lf 1144046256412147824) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 12013830180) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244303) (lf 14898937904) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 7084360464600666636328) (lf 13490512069) (lf 13490512069)) (node (lf 16711753897) (lf 129754385612908) (lf 16711753897) (lf 16711753897)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1144021519816441908) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 864790096044884020) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 81372987424776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110511187435657) (lf 11543863363) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532083) (lf 1008923973604081750) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 9371846811632964010042) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 7674584201973245181964) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 878297595318222876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855787295844221082) (lf 837761899331797032) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765696389844703002650) (lf 76969236889612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70927023841401) (lf 9933160468) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 86322065875085) (lf 1035935127954047016) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 837764099160358940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328208785445) (lf 16577708126) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195173) (lf 13959692368) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 900825487919087680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712333) (lf 1144024268058640456) (lf 1712333) (lf 1712333)) (node (lf 1648386740367179854) (lf 7674584199774221926408) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 147336437276676) (lf 107214464483380) (lf 147336437276676) (lf 147336437276676)) (node (lf 9002857885867424759956) (lf 1080987065200279648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 9371900862525073948744) (lf 14295802005) (lf 14295802005)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 1035913685531148316) (lf 5838725143) (lf 5838725143)) (node (lf 11658630518499585720348) (lf 139649520631934) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1135030266031145164) (lf 98415686975500) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70926621089889) (lf 103364428267546) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606218076303) (lf 116559776407636) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 9371954881531346681884) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 1112503468176310308) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 891820483057057840) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1135012668542779456) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 9150395804158429397038) (lf 5302181903) (lf 5302181903)) (node (lf 16175169744) (lf 8191246156226359771144) (lf 16175169744) (lf 16175169744))) (node (node (lf 96216999387271) (lf 131954482741360) (lf 96216999387271) (lf 96216999387271)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 806221308240166920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 108861181181966) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 900806796221415454) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971885) (lf 1135009370343440442) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424395685918) (lf 882803943187972116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211529) (lf 11006246948) (lf 3211529) (lf 3211529))) (node (node (lf 29139809902597) (lf 878304193596047406) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466157489772093634) (lf 954857690277511208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128745) (lf 891820490371940420) (lf 16175128745) (lf 16175128745)) (node (lf 3440955) (lf 8707800060372300988486) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 104465350049934) (lf 1144024265844047944) (lf 104465350049934) (lf 104465350049934)) (node (lf 132505178579089) (lf 9372026949020989390894) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 8707529812508821061644) (lf 2056371) (lf 2056371))) (node (node (lf 114358941237384) (lf 954870333587488792) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953526453) (lf 1144050654123114616) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 1112497968739041288) (lf 16711950537) (lf 16711950537)) (node (lf 139105067180221) (lf 8707745986390446866446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421711769747) (lf 94569275416616) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341855) (lf 1135001674298916888) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 974896) (lf 1843423) (lf 1843423)) (node (lf 3227925) (lf 108864268189756) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 1144021519413788718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614601) (lf 9150449844055423057960) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664419893416) (lf 630578717843881992) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 954870335869190202) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679499) (lf 954865387127341114) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 90169080578056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454313395251101828) (lf 107212853870620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538661720085) (lf 1080981567642140758) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 8855446067257749012544) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 882782497342357516) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 864776899690758172) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 1080956279210246184) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794203) (lf 882803942651101196) (lf 1794203) (lf 1794203)) (node (lf 70927023808625) (lf 882786895388868628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12684861595) (lf 1134999474403246120) (lf 12684861595) (lf 12684861595)) (node (lf 12953567420) (lf 1144008873822109724) (lf 12953567420) (lf 12953567420)) (node (lf 13134604253569890156580) (lf 16577822828) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375401) (lf 882795691481890852) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 19998916642) (lf 963875882702389312) (lf 19998916642) (lf 19998916642)) (node (lf 15906480325) (lf 1144030865128407124) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 882780298319101960) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 109960827592776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 319511) (lf 1135030260728823904) (lf 319511) (lf 319511)) (node (lf 16443416725) (lf 9371981927318366765128) (lf 16443416725) (lf 16443416725)) (node (lf 1693419988264583224) (lf 936825696897597452) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187741) (lf 900815592649981998) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135026967093543068) (lf 16577052686) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3162371) (lf 122056126218266) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 123158389948512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 774711505487986718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 103366105989168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 1062958370958917680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 954873085252239432) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 9297996778346138517550) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 936823497874341896) (lf 811091) (lf 811091))) (node (node (lf 7600770206283894702214) (lf 138551552508028) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361316282518) (lf 1135033559263707238) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 12013600776) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 9530507278) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393353) (lf 963877533244899358) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697964) (lf 1135012668878323776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862815) (lf 10335182874) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178765) (lf 114360215797796) (lf 3178765) (lf 3178765))) (node (node (lf 10773348921001831055364) (lf 963877534318641198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 1144008874627416104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112393) (lf 936857586157355078) (lf 16175112393) (lf 16175112393)) (node (lf 3277117) (lf 999913475076243536) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 62126769446953) (lf 1008922877850550356) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 7822284277342989189172) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 1080947482781679640) (lf 5570207763) (lf 5570207763)) (node (lf 12953526441) (lf 756688309945958424) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 1112503466297262088) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549821) (lf 1062927585975828494) (lf 16980549821) (lf 16980549821))) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 7084360455804573614104) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 13154803780) (lf 6913040483) (lf 6913040483)) (node (lf 3424537) (lf 12617515068) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 900827139937992756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 9371846801737359360040) (lf 14027399365) (lf 14027399365)) (node (lf 137454793089250) (lf 8707493781512778776584) (lf 137454793089250) (lf 137454793089250)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p32892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5943a589530efa0e2c0dd8131029d42361a68357211726c439d89bca1130ae42d381fa939b10bc20f853d21060d3c4e650878d7e0a8c842d05b10e5420e8408abf0e5e290a840c72d0e76295a4e6c9bd0e5a273283fc38b03750706259812c837b06f416a81c082731ad409c507d89161d3c40f84a4a0f72aec217842701560bdc1ce837f06fa2bdc2b6896d0a9e3dec83cc30d1e7d1fa63a887e8a0ef0dfc1d050758afa14e2839c57d0a6d1dfe43b877ea0e30bdc3538295069a12cc15b484990c6212282ed05d029d41be443877c90cb1d4c4328660a0db41043bd505d8efa416e44387bea0ab1b7c389504d8ea61f1c160500d9126210a779c2c1200e1dea4cdd00d1fd9234605480a70af603c2150c2a111a2266c7799055209a229282ac6b309f613a44c8873d0e62260c4cf813986fe1b4c09c8712a09b18fc82d80a9014e41b2779c0a9014e268c392899109f64134452857d01e12346150905d11a24154779506da09a03c2835c73d0e4a296a82ad05509f6412447087251191415605480a7209a03c444c88e10e4a1c6446488dd09da13dc45f80830a66230c44c8025002a227409390548f031e8c4318780a0cf0dfc830504d803a00548264a978d6a1c52531ca9715660f3c5314139885e109c05580a90052009c00e80150ad604e40dd48d191a20dfc8079066a0d31a9415c5067803a005482688d120ba029c05480f106fe2364832c6c507411f8e3f18394a0c71b4c830c6b50e21415e1f18cf29c871ad482b49d98aee1c4a468d05d0542412483088d90c7e109c20f8029003a005427d84ed09c6234427b88bb078a0f6445f827f13b2390c72083e31c7d418645d873d1191417e529873d15754176150863f20b7109c20f840b20a541660fb85bea0af0e2438a50558222385a829c57d090141463a7878287d70a5c1f5504f895e0f12823c2970d6a1b7c33e4fe789161282579c71115b70b3433e49f1852a0ad215cc29505710a8682182a1208d2346213841f003a0054208809f0142412427d8480854302a405388d1054201f44f880ef11b1283e26f853893e301f42058427083e02a405389f101de120a4f8c47f117e13ec23f89f113b3020c44c49a7883e14f2150c8d10caa102c0538027002a413c15086c50bba1b0c4d38251049e07f41a4835706aa27644c1899f0e6a26444f8c47f11492766217841f003a00544ec89f1013e11fc29e49f1803a109c1ed905113e209e451b8a4b079e28fc26e89ec93e302a41358e0693db10bc20f853e93b327644f8873513c211fc45749a7934e25dc12e8015004e07ec20f8029078e02a44e089ed04d63b824f6c1d913560a5415c87ff1c7e165472347ff803a00543d2c15b01410a8682788d10caa102c235899b15b629bc2fa89ed040a0a844e443eb8dbe3f9a150c0a704a2093c19081d103e6283c14682e5044a1e843d2874b0e9e1efc3ff82a305420fac3468693079e2bcc5458aa306b6137c49e810f1205413e46886550ba617344e4904f157611fc46c504f814e009c00a8251049e07f41a4835714a61cd4579504b849e0d240fe48d191a2174c779d04911b1234677980a9014e007400a904b209e109c20f80a90052007400a809b115e236446885dd0bd20f1c46683db117e41441e788c709ba230c1db8e0b04b638fa828c0a91c1a096c720504b884e107c014801d002a412446c85dd0bd213a427a83c707b6412a779c427083e02a40538029003a005403e80f311b2229445785dd0ba617a41e388cd11a20f6c45f8083113213a427a88c711860f3c1db8ef304b63eda827c0f3209b1044050504b813e22fc46688d1118e230c1db83cf1c99412605480a701e9411e213841f0152029c00e801515ce411c82480a1013e13ec24080f4a09302a405380ef11a9411e05480a70822102c07988d4a08b1ca45275043815209c2820c893104509ce369871084e309c416982728433072c10c477990ba1de281fc51f02fd0ace14a82b297232e445f7832917e540f614b86d906390e8e14b8316873f0e8c162839ea077329466387391995333e6558ccf0e3a334281cc37f0e2540de0298ff2a06b029c02880c0a06713441ec5031814e091c2238053018540be42887f190de1fc2816c2d30735132e35884caa057111402881a301813f9602a8fe487b70ebc1ed5029814e015422080c2a04f2bdc55d872914a504e609d81390ad610bc01840e181520382812c03f204702cc810c285203f1d8444087b69fd302a406f80e1013e02740a28387060a3fa27f9c0a71fe5407643f87a88e8b02cc3b187450fe20ef280dc3a70b2a011c1de47478e8e1ec280cc7f50f3720cc3cd47ab91021eaa80bc265019d40560678ff79fee1eaa7f8c03f1fe202ca809c047043e0f940318086a023097411d500f86020e82806c661104a402e44388668ff321fc3fc50098c8a181a803c8930f8d40163d4887f0ebd400e03480cea00308cc04f4fff87161b4c7f54ffd90fe1daa7fdc87f0f093fe63c38ff791021db27fac85510661d9a7f9c43b01853fc60ef87630f3321bc3cc448988c60382243c487082e12227f7c68b0de120d641b88349fdb122c2634feb8d6a157c3894fe98d6e084416f4fe7870a0c7a18dc3850dbe0c6a7f2c441078d3f8e35a8fe1842a172a09ec4d7027a142212ac0bd04a907960f281ed0061) (ReplayFast.packedGroup 6 0x1e0c05480a703ae03bc45a41d78d560a3445281d70642225a0ebc28d0d5614cc12981d7054d094e35581d103b2243c0538aa713762a6c39582530c2e2a7a452c28d0d56029c35f88730e961efc15282a7064207440ec89b7150214cc1298617151d1f1635581d68ea31d443e2478385e60ba44be4715851a0a92262c7830262139427c84ef05421c5449188a502b613142be80a9014e03c44638015083e00a41e288c3117e234609b86ab015602a4342848b094a20643a988230992241c4ab8f3907c63cf2262c131054213bc27c84e5114a056c495857b11a224dc450855f128e131451f87231555251e5498723147524de4a389830abe1c8c4d144c58a8622842af84c514ee1c8c51b44c585e6122c34286ab0d7e21c443987530e96208c40d84c5094e0f941f18e28925702ac05481bd12a61c8c4b989278d6a267a452c6ab015602a445249238f0604c427284ef05421aac05580a9124622962bb81bd114a0bcc85189590d0a1afc439888712ba122c40d84a4914b15f482488a492471c540128015026213bc48fc12d069a0e7a488c0a9014e03ba487c48b0d7e129443988f1910e206a3c1c13111e21e0c48848f18262139427c84ef05421aac17987150f06249c491892b0d0a1afc43887531046122c35588f1079e24dc35b891f121e04dc7f685430aaa250c4cfc6d30e1d247e05580a9037a04ec2af81bb12860df4391891e92af04dc0d78fec920f3b641f18ed491e302ac05484c9098a04dc2a181bd121d23a67438e8507c63a223c1c4ef002a107c01484f9078a1394213801d07b202ac05480a70afa15dc0de87830312398c7438e851d163a240d783e312ad1e0e27c84e5084e007401483d909de005420f83c50afa1e0c0558e1b11bb412404f4783815602a4053807d01e2237479c87831e75237605380a900fa03c40c48e871d0a1e0e1f288be8e2b04c427789ec82630a8405480a702621c5447489070f061c7c38b8aeb212e23723c1c8f105ea1aac4d18afb0e5e1a0452d899f09d6136453b8aab010604d435f887b0e9e1e0c0a9499f8156029c4f681a9069e2742483c2a10e2a23a44788131004a0054084890713462bec397868114b6295c4cf82f50d5613ac26c8a771556020c09a86bf1442054252bc025002a29ca483c2a10e2a23a44788131004a005438f87230e2e2bac52b890714e70494298812a920f009400a8907133f049c48cc34b073d241e4cf810905ea1aac27584d914e62a9c041813502a21dec3c187530e9e208c43d86bf0cb61a0c2648ad1079e173456f48f1920e1c5c48548e991e224641cf835111d124664789093215a246403e81310a661c5415080ab0152029c855857d0aee03c40de88b5021e428c45050ab80fa02a405389430e3e24e444e847f01e1424e0988533004a005409288f10262009400a853320e2049a48cc2a105ea23c40988025002a42ac2998919021204940938151069a0bdc26c839d06fa424a48cc13111e20a8417a90ab215a24640a880ab0152007400a8e170aee02840de84e12125246609882a1215614cc05580a91232253e2bb81bc92330bd44a78919022614bc493494f821e253c0998152a1570a8417a86ab0f061d3c43d90ab0d0a1afa855c8f1026242ac29980a9014e009400e8015024e249c8568a01021e15f470b80f5013542b614a834d05ee1a8415b50ab8a5e04c2854ca770e3e29aa478c71502620a8405580a9004a00542bb85330a5e06f409388f10e46242c4a18a93214e25ca478c025002a049c05580a9037a247c51d88f1214e254a38ac131214a1c52853c1112145429636986b50aee1c3a851c0ab01523b0c78981af1e01428636986b50aee40e284dc89310e11c5635a813121360dfc2bb8714a1370a8484d90a10e5e1cac52750a195d61ce452b4277871209da84dc2a12136427e46e872f1175427643187a2a13704c484cc0a9014e425e23f80f4951f2a3c3958a86a12b0a5c36f831e8f8f0b043e3875310e21afa849c13502662572848c0a704a2029c01380150c2e423e0fe824aa11b296c39d8ac290eb21dc43a5081871613342b54abfa1022b0c38b8abea1031cb43908afa9e0f2adc38f8ac282630a84217841f004a0054098853921020694095841f085e14dc350839f1356422c4de8a4315861ce43698f07156d42061508131083e10bc29b85390156029c84081a8a117029c01380150e7624bc4d886a10d3a1bec0fe8252a1030d4c1ad908a9443414443d42bb852a0aea098c2a1096612bc258813093571c843918a4292ef1b4c38149618f46218c43c48f9814e2bbc47c89d0925f423484048f98c360942098c42f083e02ac0538131035214f44b088f9073e423247cc0ab014e06a450288f912ee24ba4b0c0ab207a029c0d480a9052a0adc16282c905ee06ec846892f1442290c4b083251355423639b87210e76296c4d88a4f0da63c1e30d87029433185438149ab82ca3cda4bbc10f0156029c7378f01031a3c2a098c49b139a14d4380813113221cec4c1835112ed04c619086ab05e642340988a0511f224bc1468687021e225e15281d78f7e1d2c43986be82630bcc3738027002a1cdc390873b02620d4448a88e9112e26ac0fb810f1e0e3c3478a81d703b2182481783c082630c8405580a913f626c452d88f1123e0a343438347021e28641528f010f7e)) (q (ReplayFast.packedGroup 6 0x44408a88ff14160c1427c84e50f060f141ec8a6b03e223a45648189076e3ce2013c1310a5e009c09890a1004e03c409c85e5073e0d444e4871f13a104e60788027026214cc20f8029004a00541e581390e3e250c5498ad504ee13e485483b7123e42b41298f0c84ef2a4c34289430d5602ac0128015024e242c85682f50222285435f828d10e61d2c3df82a506420ca481e8a32827314cc21784270152009400a82770356176c4638271024e42b446a84e30ade23b446e8139152523b62998139128523768518111022a23b246ac13915ed176e014841f002a0f2c29980ab015200942ec85db15162b3449e8a6f076e235409389030aee04447968f03035e3b1246acaf7035610bc21384e5154615bc2aa8f8484ef02ac05488d50bb209da46ac0a904e204e44fa862f15c5231e27d84f90be109de4a7896c827318b431889e6804f04e409880f1004e254c7ff8a5b0e3e294c2ec862d1495009e09c813101e210c42178427083e00a40138025003a00540d588c714a617bc2ec84ed09c6179451b83d9078a292c51d8a3f04ee291c1e78a5b0ade0edc2aa8fcc918f04e4098871f214a296a45ac5a30cf9225e09b848b0991208e8428714827304c485281388ea71ad42ac871305aa135a3a7c74f103e1282150d05d0e2909de36986b50b1217c434a84ed09c6126433e82cd13b104e63938739026203c457b85ef0bb213ec27684e30bca29dc571890b15262aac56a86af0afe1a3c24583cf026a0edc26488230c821d4c41c8598826304e409882a101e204e409888dd0d661a542ec80290862009c2f28276826304e407881310bca225c5738273118d225e07881310bca04e413988c7112d09ce35a837f04e504c60988351027227140988351116a2352470c40b090123564e48737137922d607881310272107c1a8834d06a6109c2f78481002a009c0ff80f105fe10bc20f80a9014e00741d080f505a608dc04e84f50a71225e57b87251575075e146868703ad1c46268856a898b12ac33e42b586fa0e8209cc1310dfe04e20ebc6ab05d2421a09cc0290862009c07885e10bae16242f581d705960bfc09c84c483af03c42f581d705ae1ad41d084c483af03c42f58131056a075c2624307846e0b4c1d041d786a6178401485d70862009c2c483a1059a0c1c217841f03ad0c1e37c867c856b00a4218802701e217842eb82778b1204e6369871102722b6a0ebc4ab0a7104e6369842f084e249c8408710826303c40eb85eb03ae03c409c829505f21a8415b8131096623520ebc0f102720a5417c86a1056a07c40f580ab207a10c420f86250e061b4c46381d711ba41ec51641d7884e107c2f7848103ad04e60788431085e109c20f8029004e009409c8897060e1a542f785eb0bca120413b88e1156e22d447c89c491c3109c20f848111c223e445a8a430e4e2b0a13bc6950da609dc24c84cd124d23e6053824b07360dfc0eb48e1883e10c43128703137a1b4c39289d091bb237455b8ae70e76293a46ed05f11ba1cdc52148dd8e721cec55b48d98d3a286244bc139085e107c29c88dd01e2225c09c88e10152029c07788d911921cec45d48e18156029c01280150352056c09548dd873e131246ac5ed0a1113162629026827314d409c48c79e0e1cdc3908aee854322d452182a1158522d6835904515dd075e05480a7046603cc46488e10e4a235209cc69f015640f407884310052009c09c81d70da61c0c2558277116a186c4e448b595ce417c44bc2ff10870dfc1cd42778d6a17642f2858915e5075e078842f084e009400a839f204e13c427a84dd024a15a42f585d904ee075c52182a18e4e2ada13bc427003a00a41ec8a33142a250c5558a7712162b8c194810f079e3c9a0ebc72511fe2a7c50589391452043c2a583291e5104e605381390da61bd40eb82511379075e053872104a2274209cc69f03ae1c0c83381390e6e1c8447c413995861c7c09c41d7898a1b4c381892f14861ce409ccab70c3626f2078c2a103ae09dc09c80f1211504c6217841f052a1a8417d88b5056d03c60eb82a101e204e426286d30d6a09dc39d89830e6e293c098842f083e009c00a884313f60a5435082fb06b20d5c29c84ab0966422433e484386420bcc35580a7051a1a1c35f89b110e6186c3a587bf054607441274139854209dc0eb80f1026204e4390839f06a227423d1c6ab0d0a3fb435f874da136208a09cc30106fe04e41a9839c827310bc20f813884ef075c0788131054209dc3d18ac30e3e2adc3a680f10262075c13b842f083e42b4838811f0a711d363a6909113791e8e180837f073a1d361a889bc84ef0a84078899105e6075c09886ab014e131452186b50da61ce455b8277112e210c35f88790e9a1e8c11181d1137a186c12748b5823e048429c484385e61aac32c867f0d061a143438aaf14fa281426f84f3052a0bec090878303a212ac111867d0f3e16043a98ab314c6210c2e248ab8446229616090070f3d225e13c904313c11e0e35082b884ef02a4101820504ee2782262c9ab2119094e50a8115152504e6507813883af0a840789083157e0dfc0988301139a0e72078c131054213e426281d70afa14cc12980a7015203c405581a9213e0d3c4554253803a005446e41d789ca13bc084811f02b6075c34286871401075e3c186ab03ae2624487898c83af) (ReplayFast.packedGroup 6 0x201420a4801900610523e7c80908291f36400841485831f3c16047cb8f9a0b023e4c7cb05811d063e482c080231d0400847498e9200423a1c74300211cfe39f801095f7115c8014af7809e0f1a579c6b520712bbe055903e830302ac0c0417d815605f20c1c0ab03050616055818487bf0ebc1ef43d7875e0f5a06ec0a901b9039605480e48e1f1ad4387431f852e0c7a18ec297063905fe055817e89330ec424c40c5814e0312063c0a7018d02fe05380be878b0eb41e241078536041a15bc295056d2bae35b8fe08b971adc2e543dd875e0f721ecc3af07b116261d9858887870eb41e143cb875a0f2a1e4c3ad07910f1e1d683c6839f0a640e740e38152038a06fc0a901bd122605484888187029c06140c1814e030226bc6b909ad243e1d6890e937b118c4de4ae7814e40aa571c3ad1fc92b7e24d85388d83062407e86c1016d2b6e3c18756958709ac0674a878a3a2a1a55fc58b03f51d863b0876c931b10f44c6471188ca1c4242fc417084614e2419c83310bd2aee2d285b30cf92ade1d684af07952ace383863c8ec322043b04aa791022a9a557c05703f52aae02085950e892a9e02087618ec202ca551c06f00e20b7a54fc471101e2a6e4408761016922ae17888aa952740bc3034a8b87c6010454584708ebb1f843ae4a8f898205242804a8b901e292c05840a587ce11c2051c0a3002602924a3c3ad087a12bc02d83c48403018c4a341f98582198480587c88033080400c81f8836706cc16f4a878a3619f24d1c45513452a06208809c94fb08d416f47d185821fac3e8478791021e1a53bc5f90bee16042e54a738c9e3e5a537c6950e0529ae02682330401296e0b8845514b5298e1d6843d0812013c8274a5b8c8a113c7eb4a57875a10d41e249cd815214940db89cc94a71d5c525c8810ec1290e1d88432947f0eb402d83c686370a5c18d4a3b948a29743908a54946f146429c49cd82fe007c06f47a9939a1ea2519c979136609e44d44a2d817a22f2514cb6116b21c845ae4a21896614da50ac2c704dd05c622a8170941f16dc0fe484790ee211a3ddc7e10f75282e0a481168bb715dc2ed486790ce1982502c173001a08fa500c051032e040409649fb861a3d524f3c02103f527861c98f9693b3162c303417182e23dda427c02308651dd64278881101d0236440877481170234000808a89b7136c2b4477790de1dda4e8c0fd02e5273643f87ec904f21dc41349c9841a09ba4e2c4db0ad505c67c781710dde3e4218cc297063126f6054806d01d6037a4ddc06d01ce03824dbc06d0092039c04f49b1864e08f24d5c3ad009e101c1e349a3889e11647ea481ba0de206a4cfc25d050d05c60b88f7693232134304495d805a10ca4acc6d90631214e1d9867c82e305c476b8959109e22043db88531273096c14347dd91021f7242ecbf506462fc23c2c2ff07351da680e884c82e33ddc3b4844f02e2061c0548f8b01d210ec06080c500a609320b8c44f0ed23e2c4ac80e9109a213c43f88810f0a1edc42e81ab02e23cec1cf8f9107260674584485d81d202a422480e304ae21723b4c44f08921da47e58eab1f92257449e86091c96000c426806d01d621fc07087a904ae08ea3b4c44f0ed23e2c7c78e87031e257449e8f0f1c4e01047c083ad0806243a42ec28710a70e4c7c8433990a60ce43efc85d0fbd1da64ac89391d0d104e3f0876882e3104c0b8498d895e14e24c4c7b7050d260e3d4887f0f6925f634f870292e7029c03680e701bd25b61d6844100aa16dc1e349698156040481f495d806a24f24acc6091f1d255e01a80b292a71ae435a8568929f0a740fe4947806a021a3c4c85d0f1105c618681709287013c050493d925602ca49ccff5016924de20c841f125f0a6c14c803092573fd430449238dce18223dcc8330f7115be020856e923f009400b8447018d243e02c843d097a0f1242ac83310a9242e212842d0ad5241e35a838520a91c4e35a871292071b6438148ff852a047c17d82b6862f0a5c18b48f9838e3fc23b5c76b10fe1d52405c80b082923b63c1880e91bb0104059846f11ab1da43f08814862f0e0c18b48438606210a3acc86f0eb123463b688c79102213a152c0ab01520a92461c5eb0a0d22fe1bf906491770b1c1d04311851e059418848a1851e0c4244ec0f51175226605580a911230b2416281ba8fdf224c44847d38a2206bc0b747b185aa0e82057c0af0ece20cc3d8823c819702cc3b3876910661f843d8880b047a032c20a47bf884e02ca3c1c8810fdd1d2e3af80b08d8305bc7fd875e8adf15bc05845db896614e22b7c3bb084f1da43f087f6854b0e1c13682d9037509de0ad809c84a7044c38a413991261f4a098c6ab0d81009e1298027026204e423c847f117d04e60988577014e02a407a80ab037a22840988533014e02a407a82530272009400a889d118622fc27c8127214e2262129c1390262107c05580a9014e00a400a83e1078a15f42bb81bd01ea09dc12988a084ef04c407880270afa04e405380a901ea09dc1db88c284ef178484c88cc84a73e1405580a91daa06bc79c41398a5e04c2013c1310a5e009c0788131083e02ac0548029004a0054543857d0aee14cc0de893912d204e4084812709f613e42728ae7078a29ac4688a9e827302ac05481bd12d22a1c213841f014e00a400e80152146))) (q (q (ReplayFast.packedGroup 6 0x7ea88ad09d0f813b1688a8ec4a2ef088c8bb859aa2b714648ad51798a3e14e28bbc82f0f4145d62788538a2e7065c76251718a3e060a89ac3a9226940e681c87549e0f1eac52588010166142c0018f07030545be3d58a4b100202d40598169000608fa8b6c1c5002145ae2db8bf4a2d3071c11f494f80b616dc1e5411b929e046a8b3c773102945963e6880ca2c7457c3cec79d10ad45863ae8814a2bf071c0ef515d8ffa20428adc4690ad545664638606a2af204c2385155806a454e30391519fea02ca8a7c8d5016505be07e816ea29b00f4059514b9ffa1ed2891c25b1ffa407489151498f5640428a3c01f0141451629281c2a287115c5845045a08a1fd28a0c25d047944fe3b9880aa27b108c06d8ec4a25f1a9489747a9838e0ef43d4823a9e533ca43e7478d8f1a05ca56dc3e500762b6a540c15b150144ee2c58ae2a2733f848815137a032077a89ac45510012b6e809859515b516062c0867ca267014422090daa263011c2ca83c08bb714640d185daa25f07cc4f850818812420286dc40521b544b64b98387137544ae12d823aa253060c862817e90d30fec233807307b621a41ec512780e60ebc1fd8858a24b3ff413291239102448622e9016a237111488d511f85d21af288ec0492237067406051198a7a14e434f86d50cf9445e03b906b875e41aa1c2c6df070a418288ac3830305405680a8f2ca22716a42dc867ca2231db44639008a21f09ac7968ff715f54436068910b8c7644264198770a20f12bc1f683c4a20b015422084af080a0f12881c595201144061f8890ea1ff15dc29b50fd8a161f3253ec22d14f943ee0af815905bd43e62e08636a1ef0bec15b50f587020c62879c3b7149143c60e2901081f700ac07d81fd053a045a877c6570bf143b60cc8101030543ae21981830dc20c62874c5190a6d12b61e283c70b4a12b2873c1e900611f6e3ed8660836706d40d950e5903e201a871c83d1039438622a83d2a1bf1a6c36289f0a1bb10fc86dc4b70789436601081fca1af41343cf822682bb05740ab82dea1ab08fc80280b4a1a73fdc06847a580961e92868c101219f012c866c4b302b6049a865c4cd0931432625783c4a18f14fc0c190c587061faa861c5bd17e943060308084a15742ac05850bf808202ca85ec25b200d4296852876ca177111c1238053018d42e6260849b0a09420621f90808ec31d8457d50b788b606bc06841e783ce00c285ac1250d4e049a859c37b073542c617c89f0a15f02cc855c427077942a62fe85fb0cf9429e09281270d4e27c2843d087016542963d58f2d838e3cb2097c12f03b5428e543867d0bfa10ca848d09112ad426e21f909aa14307342e38588a13f00ac0fd509b8b7a28fa84cc4af07852abe55782b6825f0a74094c12f002e04a284bc845105e166a849c4430c42290e37d86f5150e290c33e50918f9a1d7a846c3810fd5422e8098a5312ad42263b68a4b12ad224e4498956a10f21dc3af4ab780b62ada442c7670ebe1d1c7fe8884a10710fc1f885bd15ed412601f81c7209142062d78af6953721bc54d876ca04f16bc813507b87de0f1a838c05b0b7a0f2a45ac5ad116941be1c49060a0d70fe442c50679ffa21b2832c59b107a2012449c75f1ffa1174449505f882e41762128624909321243e5505584ae0a12827d0050475412605b8767208b1d1c8084ab7887e16f455b504384d62bea436c45d10d91e363c4841482df1444405878d02dd12d62fe85fb095b12b425a867ca07f0f4c1dd87f90fd92afe2d881fa8287071455f413f827e050c01850399ffa0332305c6e70c1540ce069902b9fee08ea813c055088a2ada805c21b0509401e0e3823aa007101c1e24ffb80e600c27f8c4df07b13fb626883d69fd31db4067400f8f56096c400800f04752b6e56d83bc9613096c80a8b089fcb105c0604fe18f9a21327e5cfcb04753f5e0e3859504761da43034fcb8f66202a7e4c44100aa0302796c26b04751fa63f486609e5320cc31d4f07861208fa762c10102fd3aae01a80b097eb10f402c84bd07951b0628886c097e301840664b6188ce01dc0724b5d816600040674b5984b60342584c25b04792b0e11980a0955715b44e6c6df070a0c624e2c2650c7925661fc83da912f119c03b80de91270184561488784b622160678881801208ea43fc43d15ed21de7fe886f84b62bea436c061202d21ae23489c490d301b47f4474580821d1209ec6b902791b0601e86c0814b112c0524867874e2aaa431c6b1112d216623290328b8b1abc2e243bb874e0eea1dfc3a7077d0f061d383c0877b0e9c1de44c78d62131a41bc6b11fd91af635586bc8d7f1aac35f44c98d621322386c6ad0e190f461d483d087ab0ea41ea42a3851a0a8a153c28d054d0f4e1d483d28fd70a5c4ac47e188d227323edc7eb0fb51e9e3f587a68f9321dc3e447498fc21d223d9c7e10f651e763f0879c8f1b1f843c647738fc21dca400c8811001004644080108f2f22043cb4517906e145a415c8371055207e41b881e8f1f20dc3c7483d90c620f241dc88710cd20c64438884905f221c41d47d5910e1f523c8c8930f21124643784908e8721bc3a147fd90de1ff23e6c87f0f991cfe43f873e902f21fc42c480990fe20c2330c86d0cc1201e4358660900b21a43304517905e145a248c8170921105640384149007) (ReplayFast.packedGroup 6 0x23362a681548d7b0bcc35e413185e604c2152c4b3056d032e06580f1004e2b4415288cd15a90a9606580f1054a24ce17f9076854b032c0138ad101e2291c399872f0549233638c8717054b2b242f58acc8197032c1908f73015602a476f8f4304b60c344f292851449032e0548edf1266061c7b9842f0156029c054825b13ca0a944b28e8f1e8606bc46680cb1f3603d47c4857b131924ce7bf8f73138224cc1ad9299083e029c00a80a91cda233407780f5081a0f1c77c804101621d8c3f883c1093610bc20f9072a53302a412d827113c94a5e3b380b2a52b13d409252938106089a948c38104d94a3e3468714a51b1a1c151528b85ee4a2635089f0a50f3b4c1868ec6a50b02ac93c52838d9a2282386c71d0d921c3291fc381063d08f680e823c90631af4378883110e5434e22e90d31e59059e22e923e8197059c0b283a70082032a940c6d10e1949fe17c86a503e20ae2033c06500ce1f2293ec2fd056d1f7e1ab853e8ecb1f7c3b2527b8fde1e7a93cc381074549de380862690071fc440148c99196232401851b3870e46ca80fc287203e02da7f9c0ed1fe549d627488f29ff312cc2804277809609da3e9c1af0fa63fe40695147869e0e7a866c04b228e4332939d14b050d49c614282eb050d49be0d39250a4db071c808526ba29e0292934c6ff0cf9498e28c846124c5499e10f828aa4cb01dc01842a9855208c40fb52638af215b2930c19d018d497e10f925790da099492b525da02e476e7fe91daa3cf116c8f3525b84b6496680b9257a2960a12928c05324a1495602982430185494e0da810121d5494612180c6a463018c1f3923101490ace17d82b2a49f087c0e382850f6e1eac11d524d838e18ec91c823aa497204c41986369fdb11947f6523fa47e033a924c4d123f5491e039809ea48b10ac018524382b6028a920c69b11fd279e00989e6a47f1dc4419863ca47b1ca431e523b8c7648e63d98860a46f117c1fb923580e60f6a919c45100c211c4918d161010d48be03684889fe701247f9522da04202d2915c78b24531d1c11f511d888a4472913c2f9056516ee2dd85ab0cf9489623480de8793013c1e45223851e0dc43e85221840e17162bf85c4a43f113c321847292bb02ac293831512b946e622b91b8a43b195421c8484951f1d8c3ac875f0ff2018c22a8085151e0f4a51fc435147d486e2278470a43322543864a0583f600640e682af0cf9105618684150f9e1e243a38a04a40b111c12480c4a3d315ec8f45193881a0124076845f23264812801c0490882400a90bc03b07d20eea896c9bb225a46ca90ac0410775484e20284af23c946e63fc8ffd00d246bc06684c12371414e21b9052a423110c216860f0a7d483e22f857d07e6120a906c06307a92b7e0c38adea4171b6c83052098b62188a903c5cd0909481621d83f701da120a42cc3af07da216232dc07709530ebc42c44a387de28fa15ec4a90cb6128a0aac137106d05360aa82bd0299480e21d91eca40311041e25179833a45e2182c095060a0582187c45f08c2135a0fcc30f03f1456e0db915aa3ff21f435f51fd853e320a8fdc51908ca15a209ec13d09fd47e603183e5010947de03183e521c131fe11189610d7d2e8605e8250894b122c2524b81a22a0a9a5bfcf7d07263dc25b9cba116e604440878c7e96e72dcc5bf8115170147d62bf81f8a3e701dc23383d8a3e307f412651ef8d7e20bc439495d92ba060a8f6c049018147ae1f683c2a3d311842414ba7889e192c2384ba196e62e840898ba6a3cf06bc5f851e5887a0f0a8f1c55f182b0e2c54b4b99888a069c0634b95982a478c5ca83231731478e60a83250652305a81cc0612072021a60dc07712b130565cb8c15065e306a8e9c12123a547861f4803b0109477e22880cea3bb35040308ce4a3b7203423851d98fda0eea8ebc80f08e140661de901903c542ae02090aaa3ab050401851d38d4e0ae2069c06908ae034a8e8c45108e1473e02283baa23f1a1c88f51cd8272220a8e5c0410f7e0eea8e4c44b08e1471e03480611c81471603080868e8b0e9c3a251578ca246220b8c28702e21ee48ab51c181fa47028e1c28722962bea8e0d0b71ff21f4a8dfc44f0f9946f632884728aaf06ac2608556a377191430451b9835615aa237c76314961fc440783bb08de126c2b8853a8a8301a41ea453b8a76106c2a051b7870e09ba8dac43b01d203028d9c09d013e083487d51b188c6120a495c92b016d46be03483d2a35b0c3440587b3047946ae03183d2a35323b41dd40b1808202c28d3c013003e147c0ce818315de031c29e8383068e1faa7f2c0491fca26ea8d2d09d10091df61fd80a109d20f62315c2070449188e311841d0c551dee2ac8af2898f04d4173814f0ef61df4820905b098e196c38a46d78a4a060236ac6d50dae10ca86ec05907da43728d1c013004207fa8d0c3e308dd467e1d6843d0865467634386bea3371b44450519986960e728cbc07708ce03828cac68b05da0cc4129519380e60f64272809ca3230e2483143978e3a0dbc1cb518f886a2bda8c6c35911fd462e32880a4a31311442389167019d461e3698712a30b19548c1c439090144fe0d78511227e03328c0ca870dea14da8bfc03f016545768ae80a4a2fb14e42a0850b0dce26463e68990a2f71094485c90b0ad20e2c830516da2da)) (q (ReplayFast.packedGroup 6 0x348c303530388d206dc9818184a66f1bbc304527ba20638da930c64510661ee442a825d0c1218f431d8285050e49c4386927b0c55348e3a3879b22be09ec80341df83be3a023cec257232d077e3fa8855220639fa0a1c1431b1a0f841f483e319be19e433583b5015201b40ef8d231bc6039c02489b7125e08cc6d885bf0b2a233a0efc06d01520ebc49780491a11050e0a1879d03be4982863c25d0c792aae32289908673193c37783390c11280623481b70a4a15dc9378aab2661065e5008197088a147c94b87df218d4cd6259926f218d49867c583e51c5144e600f8445033a2bbc06a80c08fab111493041df8f3a0f843ea89b7043608cc7ca8f5f1eda071c0ef4219874e44e20d9c1b301b20862989c577088a14640d385388f3b050c3ce9312a4a3111491dc19d1d7b147c29f479d82861f541f089b704660f8c7b583e31d7a3e3a0efc0470b2a440c3ce81de9d7b0f8c3b48f5c8fab050c1da88e8828701dc0a18ebd247641ac3ea476984ba1da23eacf951eda0f84233807707b649447c947418faa1d02928c6450b820e9c22c92511e7a09742888f28a4a3116432285c104ba18ec42d8861118e1eac3dd8445033a440c3049141050e3d7c19392511ef14cce3838caea6630674997c51f030148ee23383e100ee0f6c2e480f9236d3af60a1846707c244b475e8467225a3a8c6938d2b00fa01dc1ed85c1039241ac75d4769a00e1da488141c984ba19141d384591e5218ec286850f10b6218446387ab0f76440c303901124e20a142c8858d039246941124143828648ea996c5950c0d48ee1f4846707c201dc1ed85c9236e03e471083e907c238b4233807707b6171c835846700ee0f6c2e083a71c56113c328825d0c763ca442d88330a22231c4098e1b0c1211cc222819d0dce15c499051b7912e46dc8cb414387c2119c896807707b617040a18e81038e113c325825d247640420a1c3e108ce44b474083e108ce44b474683e108ce44b473f83e108ce01dc1ed85c90b82013411980a120d6013432883e1225a0e9c0a182511d16113c12e815f21f63ca428585111cf206cc189819f03014cae409932990664c9e12e863a82871944227825d0c76216c46387ab2012050c8085325837e05dc018512d80da039c024912ca6474c8429c86ff150d4c8629e853b09622a1a40ac51f102943b628f90eca63f063c788531d815201b4026892ea1cf07d4873509f802e427a98dc01f03094c6635b86b900ee0f7a908c4430c4648443144427816e109c1dd5229808206341869229016d4c5e0209315a29e11c2989c3e907c6389a851c44321454c462218621085a14da987c45523554c36226930b8a221f32984c295052e0d92983c29b052e060a982c3e308e11d961f191c8866f02dc3b28336a607007c06f52f781d64bda929c41b085a18a240ac0a912d2066492947b38f662052980c01b005e07da97fc46901c94bf620b84250c514bee255853e8f7f1efc1e052f9902e2032559c45915654bde231921d881e487296fc2ad003144de0239136a27f116c89f44ad880a12b25aec45116b9434e13590d2a34f11148d3477d80e61df28a1c0692285271632289c4a35f115c8d74a2585d228928ccc6830d7d124617b919887570eac248528d888e4b7a940c2e925191c361b7870c8a83115c2a0519d86e64a027f2c0e71fc9436e02c90daa3370ba48ce50cb86e6466a290c5212195176e22285da95272a4c1de52f588d206e41c480e4a4df1114937522f81d648ba945c34d2515480602a9200a3a70bec8e9518d8d424632979c7010c4523b64768470a4ef110c93b52f187c22e9a557caaf003123b647683bca5df0a3c148823ea1a3066486852ed8dce14fa975c70125c14b4e02092d2a45348a43b352e98c8a18ea90ac23301452a060258a8095bf485456f80b08adf0e9c2b7474988a20e9c149829100c20fa401d84710e922052973c279066d4a5e02881a3088a031a4b4c19912d12bde1f88af6a31f1d1c94b44038806463a8f0c06323c14b9622583e724194b8e21b857d236143fe28c90fea5c3147c0cf853ea5bf09240614ac981d62b22907c437241d4b762309052a5b703ac4de91b7245d4b661329024a5af15f424352d5a1f60282866c15b21994b4e05992cf94964b3a968d14f23a14b3e4078ba6a59b117c1ec52cb9ffa20345d35125901e20343d59124a59311942194887901a3ff440787ab110d480e0769202a58f039c88e52c58f321eb2961c40b24394b0622c8f28a57f00ec85752bd88c64aee2059052a573219444186f0a2e710cc429c3b110a5431e22281a30202147c8639172a56f091c31452b58072087c91852b3907a167a958c3ff15c54abe22f9052a55b016c88352ab84ba4092954c44f0c8611c2953c013220d4a9620085b7147d4a8e10f8b10a53b015494e52a18b5e484a94fc40123094a7621f84010b5e0f1a94dc43f07da16bc1e152998b5e4792838c43f20e1441e21e9106a2f311148bc5137a26e0ef2736c21f00c200e473651af87ca46ba942c055095e48028d9c3ff121d432622d80cca17b0144063508d843e0184736c08715ab1d5c3d590bc95a3100c21a804f21912b36076840f087647a2564c06d137a46cc91747d381fa1f4a523c347211928969469085223d279622380c68f1b0c343c649c18d9a1bc24b2c6910e29) (q (ReplayFast.packedGroup 6 0x145a800c39107d238b4227806b07220104059900107c2119c03683db0b8245969948766a0030e441f18f8e872301ac80083910c8601ac22793168723113c1c89316a29f0c9c14350e585ee0b7a84bcaa7101d41962c58744a0034b4c0354fe5809a40027e5d14f23913f1628892c09d3701dc23383db232e08548db4dff8fea37ae42a90089b930c348a0466f80ee19bc8cb4d718dce126c29d4cff84ba071c7e54a01a2ca11c20a1c6b30a0d022e1bd826e80d7050c035808b19fe28047b64a7388b24c2a500ce2914023e546b88f9314e63c447ca83a724de4cd47bc8f3d0a220c346e48deb0f6e11646db8333155537ae3d5914094e749bc7bc803b1bd63cf44f08f9514e61edc6db4a73918e1e0c1dd849b14e634b26f5cf79031637262888f79074e116420a4db78c8a267a6ced0111306267a699c00d022d28067148f951402176c7884a019ae228046998f3c9ae300ec7af9345203534ce9378f79061a062c19c8f969a1f11543e64cff81163a22403c37f152d198e1fc8cfe811701ac0a18663089e022a1cbc6431a1d022e04583971c42201c7b7864308e20e9c407880d118e1e0c98592171e6a126c696c4451867067428f8c32900f388432191d70aee146422288c70f06485c24d8d328a2f145c4034c33a5da182252dc4cd0cf91fa6370831c872f022c7b843918c8e3f12045c3911a5a022c60d83a70ca235c46b687e887232e9c2278d2d01160e444078783242e1944222849b118e0e9c30488010dce142c29f865707f230cc05e8b62872319441c8847124de296a1c8c03b101e1e0c1de858d0b22485c40988330f721eac463880d0ca20e9c9378a5b0722362409743918076203c3c183bd0b1a164490b880d0ff2204c41987b90f56231c32883a723561ac4097d2ef072d022e69683911ec62e9c40887590076087c04380090116203c3c192170f2e052424d821f007604bc78a811303b50e466968391174e0f340e8803b101e204c3c187b91066485c1de868f089e192c12e9327050a48842bf9096872349bc7be8f8f14b60e440528d998ca63e721c8c06303a236646ce803b101e204c40688110f061ee43fc8759242e0ef48d5920d23c2021c347857f026a0bc410e859b0c9620e48268391133d20b6911882c825f068c09741cd839a162269ad02f0c1134ce49185369a5f086c0fe4d2d9c5a34b460d8e1e9a5b38b4328926f1c46113c238880f1026231c3d587b90c124504193899e86730e4c19c4d25891643942524d1d8006404268ac10d0e7d198e3318e80983719446894663828601ac6f98663074e19446838d0b0fd3113c5d3880d101e231c3d588130f7220cc3c1921700760ef4347858d072f09748a087cd0c120a1c938863d0d9a0c9c24687e9072d25662338c1a8cdf119c8db821512b1198e0a18ea70cc6127c74d466380d637fc01d8ea702860e9c0e8844f0c962e9c4078813101a1e0c41983bb077a1a3c7538d2f1a66097499387cd02ef18f42bf848d0d9e4192035c14300d605dc6968deb1b923a449a18db682ef01ac331866f05b60b5c16e81770092039c03680a904de073c7f289bb01ba1084234932482ef09bc02480e700da02a47f289bb01ba105c2108469018606fc0bb81e51a2d198e03581431a6a34746ad8d2508961944982880f0f06406c68a88c70d661adc303858b046610442fa406b8cc601aa9a6d3431ebd4d2e2888414a693039c540c06d15014d1e69187f4a68b4ce43fa5343a0364cec3fa406b80d63a229a0c35503f92b0e0268411158501ae331806aa67f407411d46639d22198a98cc595226d473e1be8eb7869e0e623c6c5110f193a462088233136d39de1988a249bcb071411d4103820600c268dc295053207f2331c0e70cc5345e20889b699ff195c5b14663809211148f680c303bf069c126406b80d6050c0ef8e9b1d4e127e5d383d1901e1eac93641df846601ac7538143174e204c419880f0f06192c0ef8eb7089601b4208849d1cee01141de858b25a908be117822905bd01ae0ef814307a23a840358e9120361fc4408844b0c864c1224ec4110f4901ae32183d1046601b420887a51ce201140ef8ea10896346c68b8143074e01ac98243d1828633fc2258651260a203c3c1901b101a1fe4331881280d7203c409880d0f0620cc3fc91cf077a127424f858b0b1a37942e083d507a218dc03591bf0d9e15444cd52d59b8e379632b85f28cc701f43314dc78b824c9a6d9c41125a933fe0ef8e8690d3069429c466390661eac1d3880104ba4984808863d001215441e941df80da02a41d781df01ce0124497886883bf119c036814303be3a9c1fe83db089e192c5d385c12655077e331814319fe3a440ef901a9a27011c687c595152533fe893846700da0ff41ed85c10cc601f40a181df2036344c68781c91d31198e23383af263a198c1fd912c8cc7198c7404cf7870209ba331c6631d191df622792608cc7050c3318813174d198e3288855009a0fec23386070b1608cc3be90ee8287050c3318d5b19ee33fc1f28de099ef0fa41f18cf69ab7119c98c466382861acc33786630d6e0f841da8d5b1a5a26dc11985bf0cae17c26adc6b90d6e0f8403683dd07c634946f28dc701ce26dc5408651043608cc6ad8db3008a4cf62ca9163a2c6181a93dd27b07ca440c7d5533b808e4ce62ca8d2390aa) (ReplayFast.packedGroup 6 0x9e413e8ceb1ba600ec91853db9a8e375c6ee8ced08a2221c8c553d9a7a603da9ebd105014e014c14c829b00620ebc82b89371aea11ac14a81ff03ee030c2f080f70b62179c536806b0ca237729eac46b27a701ac6bf53d19fee401a9e6c65124612d7e12d8b3c969f0a5c14a8b4f16aa0cac5af4bd584b62c4a5c8c297052a2f545c880bd16314a9e02a824727993fee0538ffa90b34a9c42c41e1838e010c0f04ffb80923fea9e7c80d243d4f3614c82950b7a07fa9e5c055220d283e14c8295141d4f263a38f2c991b061c0c48c8d1ac1415e82b8ced07ce375a82bc3e920ad3fee14c829b075e3fea9e3c19d19194f161f488dca6071494981539980da4e62984c19f191932660358c8f84922792646c51f260d32060d3870104924c2263dc297052a320463d8c990646323263dc297052a0c9c1988c7a99030a5c14a8c81191e0cac65153c38c96339a9e0c5ad21454efe7fa933aa05b0b1c81653bd801646fa24cc4cf09314eee9a28855102602929dcc58b26754ede211853e8e87071c3a153b587c24a1224cc10509314ece0db80e4a7630f844a353af884a15dc266890aa75b16dc909538b88864e2a988c58b26214eae38090fea753005c29053a78ece215499d93a58b16484a9d1c30903094a6620292988e8703f418687430f5a45a29d0c30d1ea14e7e0068240a73b0f84971539ba1524de2783c1011e0d463e01f918ea7330eb4027892ea713095c9c45397909a181a9cac9ad03b2270a915c6750e052746288818b061a071c91589d083c30a7c0f04f1b807e00f478d53938eea4cea962c04725890e5e02383968f53011c3d450a78276429a9c8c40d25c54e3e35c8502a19f069486742df9b36367c16f52e18e02110c97084eb27154e3631f9314a7171c0475e5389a00a401a934c6f924d14e1e0ec81d6a70b3cec0c48f0ea59b147c0d45145a28a060a24cc4ab0931468628c8710a0eb10dc28f83f7896641d208bc07307ee4b3203fc44b2341001e0ed800700fe045a9c1c40d25ad2e8e1988ba2a37311842bc91b8a703102c230857b23094dfe1869168a5a315cc76f4541808202cc3af87f91ffa1504968537d9ffa1fe42a0537b881612cc2be885f20a528de2bc8a36a19b104486653798e02110c314521b8c8e486a9bbc7012421490e2089242a63f4c7c7bc530b85364c2a9bac40d09094dce35b86b30bed4dc614a829903ed4dbe23481b701bd4db620692428a832bec3178540a6d7102c2bd8486a18b25a487690c519f94da620592e2a55f102c95750e5852a4392870c4c121c14d9e3268e2ea6cb010493d4a258e2e28925b3c70514521c8c3948b66a6c74d8c7ec83e51cbd4d8e1f183e91cb54b162ca9007258a457a8c7d18f200d4d863168c6ca6bf1b9c2134c7f85e631fa97cd2f9156545468a8860687bb01cc1ee535d8df21bfc543867d0956133c42f8499003e0f629adc1ab02d94d663779350a3a311448e8916701a146e628c91b8a6af1bbc0c7892aa6ab063c37793538c8224aa9a8c6410c114d3e373892aa2a301048a8534d86622c8a9a2c6430c114cee3218606a4f71174930c26b110b221405951a9a35211c2923c3fd248d475e18680af831a02ba56fca4b0f062b7a8d2c537098b12c42624427808214dc29e849b030e109a874c6ad0d5e18da75ec51f033e14f272ac06d01d63f92510c4370afa288267ec1991d7933e621b857921d11d2e22793148cdf0624539874a823700340e2811a87230c2487641c988223f92035c39100d63db2097c15b158501ae03581c9025e02b407c866e825f01ac02091d701661d9c42a81c9072204bc93d934c825f0e447c5806b072207248eb8cf907ca1d142c68591008202cc8e5875f0ff21d9c3a388330f7221541d38455241a1abc322812e99f3074402080b30ebe1d9c42a83a719fa33e472a84551a1e40248dd86cb0b22163432288330f7209749939261050a49c4315850d23494ce61f28200a66b13042814d159a2a021296ac2f7164d0fee1a4839e83930e4496a8f95224e3e4c6c78d8b07f6119c03683db0b8201f40e452d5872201ac02091d71f1602cc22a864508221d9c42a88332012440c2c58f5f04664b52994c857082645fa992c2f50d7d4c2e14a812aa5df114c9854deb816637ac3b352ed81664cec3b352c18a1e1f328ebc3911f2939168bf877d8ece1d1c936439180d601041d3839107c20fa41f1877d23ae3904723807708ce0f6c25485c11c8a113c32180b30ece1d7c5258833237e203c31b854708e5475e035839107c21df496083a71ee24bb485f8a4b101e1d9c419875f089a119c03683db0b82190c8eb52eda24e3dba960c77d07220f8c7b5477d8c961df290bc69d0b7d475e8df9217243d45968b280b28efb01ac1c883e1008202b4059876710661df407c91d700ee119c1ed91970b82095c800c44f0c751df60358041200202cc525880f0ece20cc42a875f07220f841d3806d23ae119c89383db0b821df4976844d258211ca976d1031ec11df61c883e123ae119c03683db0b8201ac020900101661d9c41983e903a21df42269326a58346fc90bc5470c6d475e8eb806b008202cc525880f07220f8c7c6844d08e615cc7c851d780d6010480080b30ece4ce48eb51e182b612cc28451d7889e01ac1c890010a860fa402080b324c21d9a07fc0ff01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3e24d8a8e9ba701b497f4dab8266488c8ff4d9b8e5e39da6b3c2a3222a0892679c2e702260a9a66dccdb19e632843938cca99e71c9439e8cb299b71ce439b871f19492da65b38b68954703841c380de845f013486c80a0820701340fd82f9045e2a8c0814141892e05040834b1980c24322589cb1f163209f45894c8d8102376a60dd15d25c9305e1bf83790dc9001652580b3000a45ba5eac49b02392e4603b846707b52d762d88b5c96bf2e9c325880f262a1eac68e4b5d85320a548188247217602e40ff4b3984ba0a1202bc299052a015c0fe4b1d87d22e9c8b3886c962f1144030925c95ff02a414c829b075e4992535c43f0b5e41ea003c009000d035e12e8983050902060408d9b14d6035c040846b1639035e57f808108d629ac03582950536035c4078a4b016a45344ab80b3030e336c6768033096e04b206bcd75174e035c6ba846b01f22bfc3288a6b01520f8458b83af00ee465c23383db125e095c2e0803301661d9c4199000962f0f846ba8b170ca22d7459c89471b612ce658b8d752316251c6724b179aea2bfc8bf8a4b101e2ce458b918b19bd2c5e58b8a6b01ae11ac59c80f9232e361a5aec08108d629ac03590572392375a59cc08108d629ac58ec06b162a35fa58bcaff271245fa58ac0a927312bfe06b8d0894d735d412e8a6a9537203c4068a4b1ffa2d72535cd7501022e4453587b51ffa1edc52580d71a122d7469d4a6b9aea035c23580f5059e0b341368b47050e0a1410d8a6b08d6020406b80f5059e0b341368b21049e0a6414a8d091a76368c228873b110a2d2401985dd03f929ae6ba8d3b08a2221c23948a781260244018489d9fc617da237c041215602cc0c3846e880b10fc2d786208733452c140410b80820f8c7e586531efd020606b8d09010235fc02080b30ece1d1c1cc8d75052a042c0ea926d1add075612285b114d5042e06b8d09010235fc02080b31496203c6ba8cdf07d22e9a040c0d71a1235d423582cf05860b4414a843f21b6354401e914d0ebe16bc840840501f2337c0b0909b1ade08dc10f8b1b163a2c544538aff03aa042c040873e873335ec6ba83990726368a1ccc0d71af60b34161839908d60a5444e8a9b01f2012c0268d511ade0a7c1258c16953735ec6ba82cd05860e645a78b270c362ce45ad489d88d6035c16682c30732227414c829b162e2a6c018489d8152227254dc0d71a1235ec54d8297191a06346a890ed1ac12a6e6ba82cd05860e6406b846b059e2a6c6c3807300ee03e41368b5f1a752a6e06b8d091aea35ec05a87630eb2017c16682c3073211ac14c8295153634ec03680f919be2d3c593803507ce021c30f8d2f04952c5e06b8d7b059a0b0c1cc846b05320a5c14a83af075a26cc45e89fd1436361c6bf80f906560f8c52c8a390c3e0264847493787c6306a06bc0d71ff644146ba846b162e24dc6b78d7f1b0e34ec225886f1ffa2f544068d9b0ca24c125eac04905320a5412385b103fd2e4632986511bdd24de02480a705860a5c14a806d01ce24dc49791ed0186108445c88b712e6473c45e8323172201ac6d692551b9d2e46818928d1b552c5e06b8ffb0092441405382cd05860a5c14a8b171afe2e4403680e7125e4a3445c88b7073222f41918dd307c610444604b919aea441406b8d7f1ff6361c69d844b10de3ff440693051673194c6d14b1781ae3fec8828d7f1aea11ac0358b171bc63534597c86f04b64f4258bc65118363f5c1f1825b1a91035e8828d7508d62ce458b8b2f0492035c6728ced1a0201ac3288cd91677096c7eb40d79aea441459c8b17165e092423580d71b5a36e41f4806b1721035e8828b391aea2c5c597824901ae0b0c16782371afe071c10f846b059e0b341f4806b263209b45ea8d4c965f2c5c06b82c3059e2ce411b91050cf219ac14a8b3b19ca2c4459181d9165e32042df4b3b962e035c16182cf1aea2ce411b9105254636b41f48c81167636e45c8cd4123ba19445c7c25b23112d561f48c1a962f35ec6ba8b3901ae337c16182cf046e0a5c14a8b551ade087c58a8323162d2d566ba8b3901ae337c16682c307320b3c11b829716aa2c64186821f278e359a06bccdf08d603dc06b80bd014e02ec6798b9104922e3c6b04b9188d644149ec4b8f9aea2ce406b80bd1ade087c16182cf046e0b341cc8d7b052e0a541868b91171e0cbc5f64cf3852e0a6c0be930701aa10a449740d788d603dc59c80a705320a6c6ea91570062035c6b79105167235d405382990536455c018807719e60b0c1678237043e2f4412e8d7499e7415c16182cf046e33b4679904504ba2f42822cce5038e112c822863f260a45244075045838e011c14a9045077a07649e18c18a2af0b0c1678d75167208dc8828295075e415c8ab8ce512f226d49ca85df0c96271a8abc979043e35ba6eac2cd05860a5c14a80b91baa0e645ca8d7a9bab0b341618297052a0e841ae4b3ba20a4f5259cd10508d60a6414a8053167203dc59d81ff0b624f5259dc24727a52ce68828d7f206211ac16782cd00d609b4053805327ae24bc818805f24de2ce41f48cde967335d4235806b059a0b0c1cc93db052e0a5459c8b3b167a0c8c6ea91571a894f6e12d8d3aa7af35d416682c324de0e64882846b059e0ebc01193d7048e4f649ea826d27b60ebc14b8295117222dc45e88b30646) (ReplayFast.packedGroup 6 0x14c05f49c181d601aa453c049017d20c634586cd05e61c5c418465f80d603d206ec37d06f60372218c8730d7d10be43c8873107a23c42cf865f0941107e3668311239a4fc2114c40b01f1073e5958b35164a2cb40f381cf166e220c2a593ee842b10ec063420b88a245820f3c72d0e3631320e7cb35164a2ccc34089c0839710c49224103885e10a401840918206056c0484093883e3032048c1cf0a3e14645db8429073e0d341a5809109de27b408193b709f6079c27c80930bea08540e5806d01c9072e1cf8349012213ec1a6834b09de040c4f681cf0852079c04981cb0afa147c28c8bb70a3a2bcc272822881270bec04982330416229c5de82b8839f0e7c1a5833b05f6073c15a8180839f02442bb839f069a0244277834b0a7e02445db8103073e0d341a584ef276e0bec0e783a100da0dec07241cf886e02441cf83490206072c07a8bb708320d341a584ef13da0bec0ad84f909f613949fb83a105720b4c1bf86690cce041c0e788a7045303d4114441f876e3022114cb3316162cac59b8b11228a2ca20f3c51f0a36041a0e5c0491731040e1cf809127f60bec0b084f9055a13ec2be830721dd02461cf834b069a0bec29d812102c20e7c1a5834d0a76474c1a4804d012208a40e54091873e0d2c1a6853b23a601340908349095613d42798103085e10a428f851d020e02445024103873e0d2c1a6853b024213cc27a84ab095e137c87291d327f60d2419d82950a7a105c20f8419083a10dc2b486e503ce060c0c0802b06fa070c081806b1b05079e026839f0692041c0f38a05a7c228120f3c419083e0246026809103cd4fee1cf834906960d349299377088613bc29e49e5809227929fcc0f5011e03929fbc23313ce3f929fac419085618a203ac07501bd4fce0c08140a62f0fa498b431186e20c429f8c32d1381032e49a80cb006104c643a813081bb01b406e53ef8fde46724b0c96127db0bcc102822497771cb438d8bba9c933de472483e71f8d4fae1be932ea7d3111c31053b7882e4eda9f3d37501ed025604a85f4a7cb15cc4434bbd8cce073a2c3c58707f2172a5dbc37d037d2ed63908bbc97672ecc5da8717176d4f8e0c68f388397072c0fd53e18d6e17d20aac55502a9451617981370aaa1e8a0ddc37d0375439635a837f21c908561bd86b7042a43920ddc1bb02fb45140be420f89ce0f6c26b420b841e082a9efc5eb090d238621c865511c14f7612381faa70719549c14c698a3e40e2443c451110e46f2630cc6118d21ca463653db8092039c06151fb84d6059a83fc1eb2511082e105803092171b6c38747118466490a0f1c5770a32242a03cc5770a321344254871123f601e483f41dd83c6000c0ee53d99f460c347a253d7861a3ce29e7c6650ce616fa864c13b217b157c0df484f88c6213c2445039875e117c219490f834242f21ccc2d3058a08da11cc2391c5e03b457342398bb63e6c0288f73121e2b9c94b904501d2091c7bf8edf1eca116c030825b038e087c01c901707321db43cb87ab03b60c8c11c490f8bb63e6c7b98f9d15ce03a476f845b00c24f3c7b2821f27ae00e47c4890f21920f847a181af20714f5e57380e91dbe01849e78f65034610ec259857d0a72142c10c53cfa4de3dfc584830921da4f028b9c6f50c1e1bec8b94a7da37e4f3a037c06f14f904a612480bd21be04a29eac43507fe47a29c9d393243d4f4e2bc846109014f0e231905292170ebc26884330bfa242a9beca8b21f74df43af40a3896243fa038c0a3013e01c487d50bd888e092485e528985f24a22152c2fd05494f061868f42a74b0df40e1539983d6437a669c46309012ff610f864b17f9333e86c8ccf19a632ba81bc06b26ea40da9c8c0f720614e2607391eca40f10ec90351dd8876477286cc70521b1328e3918ca2a5df0ea497749c588ba27129bac0e900d53b160808ec4941f016c5074cf38d2633ca9b7c43723d13c6e0208f1a9cab103c72a5139802644e26c6c0811b1937a60408de882e318040b850eb815643aa925c4592495281668d8a0481f7005c07d5119885a44629a0c6db08654c666378e43198d4c1e3af80b09ff315f47fc52ff84d61f4a903c45f01d2481c5c840d781ae49b2800c64320014ba622c92e89a1f0ea4687512b87e6196a57bc0032255250e1f1854087e301041f18fca87930fc403982330b6e250c57b83c9082e3fc2972cdc717214b260398fe4a42b104490a52a3881225b2942c06b01ce40c2932c039043e021a2d1c5a3278129ae02a8a6aa2c311c48b090c0a4bb1144328888708e148769d28606a3ff091c31251dd81da4dd28e7c0ed2439467e2128620a32f42944364b5988ba2d628b7c0e926d145761ff9284a2af03b488e4a19886e15f428f84af0a6e0ffc1e1869d075a02ac82986d51431452e9a081faa2932a8c137511599a6333c86dccd321b5436688a8ccf19a6436288ac71f0e4e1c6465850db8e663352669c7390e46334a86cc71f0e2e32b2669c72f19a5328e38b87211945311e6148c470e3a31221ccc25b0732405a864c4bd032d12661d780a7033a147c2be84990866469c88c858507b5423e07593909a2b00dc68a507b84b6221282bc52501560ebc964504584922e627ebc4b5233d21a62bc88688fc3066c3f04e77a6de06dc981807519ee038a6edc1b70ad93756325844f08e5)) (q (ReplayFast.packedGroup 6 0x31cc62e8c57040e0c9c3468d66941f0a5c14a872f1b363dfc1938c508daf2f845f38d9b17d118ce31982790dae09946a24633859a19dc8308297052a18cc6598c89196a32546548bfb05e61a044fac32b0e83081c6b346338c661d0431a8ca68e83081414b82950d7a321464982e50d1a0cac6b346bd8d024fb438b87a710fa1af2319c297052a2fbc5f98bf717f20cac512430780f6220c02693710c2e162c0e88d8d04864a9431f83071a9a073c8a88d04860f18fc1838d3122464e5a183c63f060e4d947c341e584ba09ac6a1414587261bbc633407b8c7e36342eb85e10bd617b432a8741254a0a5403d845f07b600748d181e51b820e9c0a2824314a505166e68d4308ba3dcc6c686790cee05146df847726b221343e6850b0bfe40e20f2c63f1b1a175c2f085eb0bda19543a0829500f6117c1ed91a300be08cc166867720c2086c16181ed19b2079423f89f5073618ca4fac2431a0a097481089568c67353c6a686770cd61c0c6a283930dde31ec65a87211961079616782cd04ea07920f6c26508ba49620f2c2cd0cee418412e828516922d145a687b70c66231c92c8d4d1a9e1c5c304407b8c7e36342eb85e10bd617b432a874104664a9416782cd04ea0b4414d807b13ea09740f688b3115e079459041ed8c7e086c6c68655059e0b3413a85ed0bae17842f58741254a08cc4fa8af708fe07b24fac2cf05a201ec14d8d431b8237146738a5307ca09ac05389dd03ca301a0f6c2cf059a09d4168807b0cee418412e81d104360b341618295050a1edc52588c70c1207b40538053125e0e844f789d51b36276a0f6ca0f03da2c2c58889f513ee24ba588c7170e3631c2585cd3712ae340a507c299052a07fc6088c1300661c5c0598d368e830b3433b906104360b3c13a82c3046e100c91b874101da0e841278a5304ba2bdc5078c051822304c3918dba94a7350c6e093651a31283e12e8b0b0b2a30323a0c2cf058608dc91b8403059a19dc830821b04ea294c5078af7161616546a087411b612c2e6a387411bad2bde6a687411bc5294e6d48dc11b9a1654507cb6b168618d45b64a0594a64ce24d3c61b0e2e29624c1c3e924652456227884d102e43a442b87bb1ffa09944e2912101a20a1c938836f277a154c03386cf2431229e6a091031a8d220e0268d1a908b15fc422882f0b3d21d61c9828690bb213480e926c906336a42ca8dc0904f162c0fa47ef93060a0a3dfc0bd01f11d06034845724b51b5e14b829510ba0a5c14a832706622fb2368c60711a2405a2b2c3931af505167b986770cd60b341618297052a0e6c3818dbf0dde05145a7452791c6125639188da88273fdc8ef4375816645fc0208dac841710dc10543078c0e083e4268857203a104c57b80b2841710342be848283eb014c68d41e988a249620e7cd47141e35020e5c45120f507261f380351f9505f657d839324e505165a9832316ad04c63ba91bc820f4f4443741038aca0e2c0a287130cea135a06ec3750266413205fc3e90415024616b83a0811f007c098839f06960d3417d853b02420582038c0410f7d007e00f808f05f60e7c18382ad026202441a5833b069a0e8416b837f00e214ec24a93eb020d01c60fa81e90396040c4d3401f873e04c4502834906960cec1a68321003e0dfc29d84df039d007e17d80dd073e0d2c1a48307017e083c156809103ea2c2c098833b069a0a54038817d003e0722038c53b09e601c43688d0c841f0e7c1a4834b160e0bec1cf8307041e02440fa81e902620d241a5834d011e149c0818581122a439a2c0c4190a79149e19d82ad0696125408393eb0741083e17d839f060e0ab404881f5026228141a4834b0676083c05388a7018e025c047841908360e8427f90e706fa4fca107c2fb073e0c1c1568131140a0244352834906960cec1a682950e82055404b808f09fe1ae41d0837d06fe24540e58141092e1b5c0c085270fde0c3c2c0820e839707d40f486a5052a439c0e5810303e11fbe04780f527f22d846e9842109ae125c8734741873e0d241a58b0681bb03741d0430781220bec0ad906883e31b944294131812204c493f815b012204c417d81f1060d1b466b281891aa5107e2d8865682c70eb420c86270b7d04c6502839f06920d2c1a682fb026205545c98b9d17360e841bf8b9f0e2e09747b9415586f60e82098c4ef140a0e7c1a4833b069a0c8417d813117ba312c61e8c230d0a0e8483b837d189e2f1c3688874826328141cf83490e8204c40aa84e518810556502839f06920bec19d8c210d9a41dc19082b5189a2f1418887d7104e0552098c741073e0d2419d82fb02c62f4c0989077184904c61cf83210e2e1b2409841638e821a2c1cf834906760c8417d86cd106241dc5ef8717083e3fbc44181390fde058a418c6cd0d160e7c190883110eb0c443eb887511130bcc35f4831873e0d2419082fb162220c415a8bc8826304c47f7474189de28141cf834906762f5c61d8c1f05e61b343a08c3f0e2e22223a0c4ef073e0cec1a48c1f051e281461d86ab06420bec87284e5056a080c61c8bc106e20c4409b8740911313bc1cf833b0692307c5028c3b0d024fc4098c1311111107e5e9841f177d2c4617d9076961702440ad927e82c7432c8ce81630a862eda10ac0f7042a03ba502c39f06960d3427a84fb0a7527b62348074817f) (q (ReplayFast.packedGroup 6 0x3b1a43fcf35240e2e4479e85d10b9a2ff23becf3510fe386c3be895690ff3cd451f864510fe344c2048f38947f0f8443f4a0f965e3b1a43fcf35141e3ce48bf876710aa40242c5887e944b162c6f54a0f807e4bb479a4a058812251a4fad3651cf1229e13590a523bd220e3298f42909f0ab40ea41cf886a073a41dcd1d016520c602980c0904f4fe407c480b8d0a122c41d43318d1a0cc415146d785fa1a6c55790de8cf7122c08984a682a704d40a9414b8106052a18bc69b24f905e60bc83168cf31a6c17e82b8828f051c8ea434b823e0d2c34d90f682a304d40a8466b826a122c08984c920da0542319c69103b22e0411245299216249c3134489a17611142de9071096a14d495b4415a052077c7e44403834e48121bac58b00e10c1e1f2920c85bf117440542d184d600fc442429ba1b2445465a429980ae4aea0e7c3ff078d05ee9d3917e80af363432a8057059a0b4416782c305bd01ee01a83e5151e472a02bc17b1a1201ec6c682cd059e09bc9178cdf00f636340e78477059a0b3c13786770cf217fc0bd805708c618fc4ab87670ebe21543dc86070b160b0c16683a101520b4459c821b053210cc28585190a3e343c0df8b611b0d0a6600d8a331a36093a0e7c07b059a0b3c1378d8d08c6038c33b86790bfe02a421b884f0a3e0b440e7417b9b1a01ec23180a90cf219dc16782cd05a210ec074826f0bfe1224071884f002646d40bd81ce83eb1c5c52e405780f6363416782cd0532363432a8d8d00f6015c68c81f519ce03a431f8dcd053636a401c83071b824e7454943079b1a01ec02b8d1901d210ec2318fc9080248042988482853703a421d8463015219e433b82cf059a014c92a826f0bfe46dc8da8dbf01c6213c6e281870a1605ec1d48455082a35a20fac0e90876118c05486790cee0b3c166858b0caa37340fa8ae3090637042ca8da900a609bc2ff91b50a52213a0fac58b0bda10040fa883080af01ec6c682cf059a015c14cc26f245d015e02b8d8d0c7e339c32a91551b9906861f98b9080af363402b86551b99015e03d8d8d00ae2c5472a883080af36347b9858b00f618fc67380350342015c6d485952426370202bc60108c602a433c8677059e0b341688d1b00ae004c00d8d5526ae3d9c21b930904de17fc0728433039f14640df41a199ce363403d82cf0586086c2eb85ed046e2e4451f8dc51b82051601a8a05016501ee6c6807b028a350c0d0829919ce073c14d88931a310a6e2c58dcd03ea36a42ca92b11b81073e0a28d430532339c03081a11b9a117431f81e5039d0a660f28145034237346a1845d00f60b346c6863f0cee418414c8dc5246e17042e6863b1106100c42d8da91b8216548ac42999ee6373414c8dc105362134303858b0b2a220c6d4429b9ffa205c0698ab30356498c6e5429980d2373422e84030b16073e8ac8fe8834319546c64145828a01ec16782cd1b1a18fc33c86770baa172c2e985cd0caa41840d08d4f1a9a0a6c66c81cf03ea2b8c3358d40839f0a6414a8d05006a255c49e87670ebe1bbc3dc8d45261234e41838d41039e07f41d3801314e641ac6a54307843e499c38e872f18010a6e7fd8883080634146a09329114d06866c682cf0cf2172c32a85cd0b8201ec31f81a11ff6220c201829b04b636e422e924c853718fc132845d0c76216c52588c706ea34448818d1e8343363432a85cd0baa170403d863f0342340c680826508ba18ec413885b19ae231c0fa8ae319ca440c67641a19b1a195403d863f034105166c6840b02890686030826503da1b5c4fa8286828b0c1c03d8d8d0c7e0b0c16886330536353c66c86551a9a05146828035016624f43b386e70dde21546a286070b1617d427a84fb0a7606940b04145859e0b3413a81e503420512335c7691a8d05166a68d4f0cee19ac16682c307361c0c0a28d44853709743198307059e0b3413a8d8d0c7e283c68186551a0219ec4138cd703430b0c16882950536058402881a10381209e41392a526ca33b2507c07b1b1a18fc32a86d7050e0a144fac21f10da1db43b88a4b118e20cc4ab8d6f13ea27145078d3713b207d2507c71d26a127d66f78d310726014c7be824326e118ce18386331a75209e672803f127a45fc3b387b910660a1c38e89c48cf7340468186770cd60b341618ceb07361c0c0a246339b1a0b3403d82cf04ea079466f8655059a19dc830863f0dae0a1c142838f043e21b43b68a4b118e18cc23f867b1bde36ec8048827161518ce3198b3e8daf419c3da467b98c219ec0418b7d16f21ca45bd467b97d62f8c3948be48c67020c5804307860e07946c68655246e0b3c16682750c7e18cc6a68d4f1a82352422a876924da351c80e87ab0806213442d858b0bba18f4559860d1a9615e4588463383ca363432a92370c7e11743198db11bc6379c3b4926d2246375c3d5884d0f6a100c42d82870b1618f438e860c8c67079416686771b1a418432a840f059e09d431f8afb0ee21ee4143863308fe03b41278c1318161ca45978dba8c6748dc33d82d116422cfc5a2824f079e10ec5a091e909ad0c1e03e807b009a220c9b88617060e074416782cd04ea19dc33582c3052e0a542ee839b0e0618cc36b8be318a6316c6318c6705ca1a344fa46d7852e0a5436b82eb141e316462f8c7918ea0c8c3438740941f0bac14b8295141e) (ReplayFast.packedGroup 6 0x4a1c8768185062e295439684bfa3c6291219bc42b08521b9452e88530e2e1a6c52a41f59da63b7c7688393073e27f437b848d0dde3b741d68ed5085210641d983b106121bf47318041066e061c0c7853f1d8612fc152904703e91bf612390df139a07d237bced31dbe3b441c9839f136507d60fa8a54891b3b7c7698ed1073e0e4c52c42918dee1bf442942418f56097487488010c7a1234367880505220a3c12048858d420ada441c1a726ed21fe36a897c8567047c15947b3886a0f0a3d4c57700f2469c835441388a209ac44280030002104c11d420f841e40223cec07307fa02823bac21f141d15462b893928a2f1ecc5d3446d8d9a0c421e4c46108ee10ca0e7c3ff2135035e55181be81270974926407b848e4a5a037c06f1e66073c0498f3b01ae386c79a803b07ca0f2473c80b31496203c5d38f3d01263cec06b8e1b079239e401d80b3081615f403d43c981263cec06b8e1b07ca01bc7998f3507923b1c2368f41206e01ac12184631e6e1154322825d0a2e21343fc88171a1e46ac31e850b09821c142a88f3f0af615a228bd3591e8511b61e48ec700de3ccc02980931e76035c70d83e500763cd42d88247206203a479e864b24622e9c10d880f03f61eac87843c980de3ccc02980931e76035c70d83e50076018c79a83c90eda1dbc3d58759010e086c2368f410b62091c87881fa88db035c236449f9caa01aa06bc06f1e66035c0498f3b1e6a127c72a80ed1fe63b1c818824307923d0479b876d0ee2191412e9143118e1ee48a78608893f4a8c79c8f351e7a4a141f18ec725960f264378f3481af024c79d8f351cf2035c7a090811e720104059875f1ffa21bc76392f71e7a220c1f840d780de3ccc73c80d7140a3ce206bc0931e763cd402080b30ebe3ff406b8f3d04ef19441f840d780de3ccc0498f3b1e6a39544378ec6812701bc79980d701264a9472a91931e7227d4763409381ae01bc799804d0466491c1fe8f351e7a192c22780931d8e039c5c88e790b8209dc4e083c91e7109de79a90831e7201048b240939e7a035c0378f33009a08cc92383fd00e6028479a80c904ca03d49518f3904ee3d042d88247217609c400c8c07231a024c97e8ff084ef3cd4132864b1abe26ac9a29123110e1ed414387351e85035e06b8277093e0fe470d8f351e7a3d04328806f1e6625b479c806b07d22c5c763449f84ee0fd424f8ec701d23a6a24fc0d71e8211b670d80611e6a1914436826502ce1db43b888c70f721824143871d1e8509de73c827707ea386c06b8f411e6a255c3b3883308da44ac5c88f3f0b82191422c86370e0e3d0a236ce791c363cd44ab875f1ffa21b476342779c36035c7a089571496203c0378f331e7a4aa41f481cfa75a3ce206bce1b01ae3cf40e78e7900de3ccc13b8f35259e255a13bc3e107d2426c79c41cf81ae3cf42278f350c96386c0378f33206229ac07b8f3907d22e9c409883307f24b9479a40d78caa4aba037c1cf1e823cd4037821f1c36420479c8d5f1ac649b43a3876701ae3b1c97b8f3d04ee45fc79d8e79071b0ff40738e9a81af3cd493687470ee2035c4378f3a81af073c7a08f3500de087c70d90811e720ff406b864b0eea3cf206bc45d1e6a49b43d5885b0e8e204c12e924d0c7a170491b92351e7a119479f90d30a9e3752037cf3500de3cf432580d684ef0f8c227864b008e0e9c12e926d249a33fc3d487ad0e8e1eac2e185970fe2204c42d83bb08da18f424685470d9e145a037c1cf1e82127c70d90811e72011c79a8d651ac2103c97b84390caa3b1c132879d1e761d8473c91cf009203b47f99203084a118494681bd1e6e09c493681c70f5a1e648af81db0b160a7c3108f01124e40f49b68277228e0e34037479d839e3d0424f8e1b25ee3b1c8408f390eeb464c4fa449f839e3d0424f86550eea4abc79d4775839e3d0424f8f350eea39e48458f390efb10e42d7840121311dd679a87750c923d0a3bac49f039e3d0494e8f3907ca21fc0318f3503da3b1c23192c2893f00e479a8f3d0c96127c9188f3a893f3cd479e864b24ae3b1c03e849f1cf203e43ce9024893f3cd40e78f4114d63ce41f4849e839f3cd43be8e79039e0f843ba8e1b0072087c4db8f3915c6162c8ae8f3d0ca2458a507c64524ad26de79a87751c36087c01c85951e86217632791628eeb1dd479e81cf07c21df473c8f351abe21740738ec71356440c99d913b1e7126ae1328651109a215c42a8915102e1eec40989c5050e1ca490f485d9e6a1dd479e86510efa39e402481cf0c02217479c83e3220601ac79d88571d8e491c3dd8265201521760e783e10efa39e479a8ae30b16217480447758efa39e402481cf07c23cd46b28d6123262b245078f3a839f3cd40e793431e7110266ff901a839f3cd43ba8f3b0812386c01c821f039e4f3479e41cf8eea3cec2048e1b00c63cd410f877d1cf2110402a8401039e21fc32281ed1d8e118c24285e1163521fe0318f35043e00e4074808715aa3b1a204c77d1cf211044d5858b081248043ba8f3b0752015479a8d651ac2191422a887f1d8e039c56489b700da3cf42f0809d225a4cec26f8469109a21548df8cb91e7e204c2a2846c90ff1dd479d8b2f1e691dd63be8e791e6a0fbc571858b10fe386c8c98f3d26761dd45d3487f8efa39e41f78ae31e6a087c322887f24ae)))) (q (q (ReplayFast.packedGroup 6 0x41823ecc0830acd1dfe3bf814e83231f643c781908ac70b9c94741938fb21e3c0c98a0503210f2608a811111dd00761cf801d04920d3c1a88657014e0dfc40390610dba1b6c1e445619226246c0ec8934803b201c1bf839f069e0d4480783a105fe0c0c2b1847d003a24442b0847f0a0d244690583c8803b007400a80a112210f2623f85810791158e1bf83a1058e158c07c80f5100e09bc6e948999e1a281474245678d2207646b3456386fe0e7c1a8834f100e41848f185670ac616022b3c6db0dba0dfc1d08899100e159c58a4b1b8d5e082406e4b178cae11f42fa4b1588660f2430e865687f7214c2da83fa90470ca4343810f1046466a52dc36b040a0bac86b49c18a1214043618a5a827704ec5db4761833241d21fbc43707ed1966436826508ba442a2cec3931b39090634793270afe166c41e82408907096c116d07b0006000411d8ff7202d077e2ce86590b41056610d822d0bae05647f981df2405056696d92370c7e05643b0848313824b6476a49c19f6e443c7744483807e120c9559365267a3bba3b0c7611f423e7c22a80410906498477047619eb6097424180411eba1d84767448380da27042319149245d056673f8e8d02b23a7c962825704d648bc732415984ba4b14742407f82b201fa187c4d7061e15b20a1c6b90285106e211841b090501e632d8078962309143114b0b84ba2aca580c1c51a5d2bde122939a95c7194490e4ad58ae6375246ac0b311aa46f255dc6471ee50dd624d83748f9b3ff43e6800b224127d632a848689574c8499184ab24d126de9ae932087af1ae435b83d68b13195422f83f5230512ee227864b0b82024a25acabb2425101625a840487b710f428d851d15760f0c25d8423085a2a1c2e3858900420f6a481cccb199a1cbc65247798c964c523a2c2c9058a070a246c1150e2910261908903172905660ac8c2d0e2e30aa0acc7230e3a312a03fcc4f185e1cbc626401f875a3b5400f81590b161d14768807f02b2162c00f83ad1daa1de476e848d0486102476741f5853e087c80c41599da20eb476a87791dba007c0ac8ecf20361fd402381f51a450fee17b82ff03f907d61d68ed50ef23b742ca8ecf02b301c40ac839f136e398c12189f482b301c4017801b03f60fec0fe401f8ef23b7403883ad1daa0ebc76b802f0036008c1f28e0303ea2b542ca8ecf158608cc0ac801f03f92b560fa87791dba3b441d78ed700e20e7c21483a5005a270c8a3833d126a060c5138455201201bc4268a3f82d21f320fac3af1dae0eb476a83e31db20f947018071073e0f840fa477980e20eb476a83af1dae10ac20c8d3f1a761de41f083e307ca3b64701839f0caa0a4431081f58b1607d23bcc3ad1daa1de47318041215e28fc32a8ad4947f0eb476a87791cc601041d78ed71db2112c51f938d15ab162c038842b083218943108a5386a20e7a51fc3ad1daa1de43a2c7451cc51de6038848d04920e7a246c01b173201fe1cf80718ef201c41d68ed500fe3b3c02383bd0fea1d1c0e39137091a401c13c8ed08fe70a4412493f48ef301c41d68ed500fe3b3c023848d075e3b5c69f8d3b0b16165476e87790c7e195476f8ed11db20e4c2258ed305224fd412493151cc51de603f8ecf075a3b542ca8edd0b16123421584191a7e34ec3108291147d01c603f8ecf091a0eb476a83af1dae10ac20c8d3f1a760f8c76c8ed11dbe0e4c76980710b16165476e865505221882038ced1091a3b7c1c98ed3075e3b5c1d68ed507ca380c1f18ed907c207d43bc80711cc51de61d78ed7075a3b541f28e0307c63b6407688ce83eb006c011842100e2398c07691dd0bc2027a038c3ad1daa10a420c83b3076234fc69d807080ff12341d68ed5075e3b5c214841907660ec469f8d3b03ea162c03f8ed10ef2398c3f983e31db23b7c1c98ed300e301c424d926920e51fce1d690651da91de65298ed080ff07d42c583ad1daa01fc7318041215e0eb476a83af1dae0f947018ed1046609c4519407f875a3b541d78ed700fe0f8c1f28ed91fe6380a03fc5b11dba01fc7018ff31db23b4432889b50bbe271a03fc01b08320eb476a80c7030e162c1d78ed7005e00ec03183bd0fe61fdc3bc875d010e086c0fb829d252e3b0c03f849b023a1f5407e806e80ff0eb476a803b075e3b5c031858b077a1fdc3ae808502921fc440887ed0ff226d42f1840b1db2112c03f91ab0ae24cd20fac48d03ea398c76889f514a7090c5294aafa25240f24fac3ad1daa0ebc76b8419005e006c06181fb0466380c07b83e5081626d20fac02f003627d44db81fd055e1a840fa49f587660ec469f8d3b0cfa27d45478a3f9da628fc7684a8f852209149fa49f593ea3b0c017801b1da226dc0fe82ad14a73b4c51fc3931dbd27d651f80ad13ea09424dbc3ad1daa0ebc4db8ed6947f0eb476a83af1dae00bc00d89b703f527d676889f508561064210835503d625740378189122609e41388916940b062403749f5875a3b541d78ed7005e006c0fe89b7843608cc0a28e0292fb102c51c46f789f60282246ced104e209744ed41f59da63b7c24686ef1dba3b441cf83930dee07d419a892112fa091c0d18ecf053e3b0a4beced31da20cac19a83ad1daa398c02080b70ece1d1c8a0480589ee28e20facedf1da612347688393073e07d450d8d3b1a7e27f419b8429005a) (ReplayFast.packedGroup 6 0x13ec29b47f1885610a41818c1707391f7e1008aed15d21cbc528475b8eb62af4560872b15711e564a0893b0e5624fa3adc75b15da1cdc57a475b8e621cb4574473f89062bc43918ae88a83281c3948a16893f0ecc01484211485120e24187270e722be2242c4850e4e1ccc57e448595e21c74576448394ba1c7c52a422981062422100c20114b21cac52a42018e721ccc57a41598e722af2086c8db0e56237a044c0f91159007e1d68f8902b20434100801f136a05640448229115905661d78f9102b2120c97b849e82b3120c24f840d08320eb400d8023084203ac72a81590909127e7b9801f04e209744d4448389063dfc0448e8f093e06340c78f4321a23c5a24fc0891d1e3e5c5b683ad1f12112c00f842b08322d3454590ab1dbe18fc2c5862500d5120e0448f970102007c215842908320ecc1d683b1005a3a3c6d38f89219e49a478b8483030e2d24262853e8907112c5a68a8b1dbe18fc93b806a85f30bfc0aa401f8112007c747427784ca059a121c4212575030e2148b38803f2dec85f875f1ffa0ebc7c880c3003e01a422b90171ee5030e6d18da7075e3e445bd801b048601ac06183e107ca2b2471740c3875e3e445bd90bf0ec61fc41218f9d01861d640208429083200bc00d91cb10ce0ef424d8f650b16127c71793390436452c3ef81fc8487030c5bd8f73217e1d9c3a3824524da3d9211cc455090508061f28e2e8187022474780c304720e7c7b9810d075a3e241008e2f07ca051413f897c840308041d68f89008203ac1214201875a3e2485f87630eb218fc20c8421090a22f41f0827f0402103471742399ee60224747810d01860eb411c88d71f1209dc0758e2f07ca102c5364277875a3e240208243a10e007a11cc0c30112195412842118422172a0fac8d30c5a238a086c3af1f21030e0618f9701120eb41d78e8f1f223e245b68541003d030e7cb808108560ecc1d6802908420ebc06480c31f22369c7c48b6d07e2010485f863f0ec61fc41de858b212609da061ce8f011325cc7cb842b0832006c0fa808905f20e7c1248c8f06a62e1204ec4190036030c8a380c0811307d404e8b7b074a0ebc121824704923dcc7bf8f911c5e08e47b2806300760f9410f829f038e076c3ca879b0e7e1d6c3fa8089021a0eea121c1f5013a106400d80c301d23dcc1218655138e09f413f89a912f208341cc826c85f326cc5ca81f50caa29445b58b8108563dcc55789fd05f22e4c4c242f9a5120be489793e8972b2e047bf89b3172a26145cdca2d143624843d8832920fe27f25cac1f51ee619545288b9384f622f44ed80e904e12e1632a8626970307d412489b2955f3dfc51684ab885200b44908335155e29620fac1f50487090c9378f7e84872dec7b9809d1c5e090c1d78f9107ca102c4604243875e3e4404e8e2f16f60f94214802d01d2007c8a1840b06124f044da80bd030507d604e8b7b075e090c7bf8f731f223e747178f65047200ec1f2859503e9090e7b9809d16f60ebc12184ab0ed23eb41f28e3c89573f741f28e60848702745bd801b0486011c9a18e61211a3bfc0d391b4848710641d98dbb1b7a069c2be84aa813b02747bf80ed1fe6090c00d928d075a008c210840f23ba05660ac809e813b027421091ce813b03b4011809d081e3f92159d0f31479027604e823984723c5a04ecb7b24063d9414f832101da006c0118421081e477404e809f0566178450485951f392dee1d68f8896f3068c1fb497392e63dca5abc9b3064626b24b9c46b075a3e245b68b79075a3e241d78f9108962dec31f841900361084982880d1ffa41147bf839f10de3b7c5ab8e2f01ce4f6c4b980c1117a186c0bc88df064e22e25abc3af1f22112c1d68f8916f618fc98288110eb22db401d80632026021c7b2821b16ad2dee3258b811dbe0eb47c483af1f22112c5bd88d7260a039c4088e2f0eb2404c5b58f6497030eb47c483af1f222df6225930510ee20325bdc46b075a2db47c48b799f3a01ac92e801e96db0eb41d78f9107c63e225b5c42b083216c48ff4b57805e006c2d893dc96a7192c9824b4f801a076a5a6c3e308ae4df40584b4988561064210818f140a25747bf42779ee601ac77e82771dfd2d161f2856e8f63248450d832d14b10b2616487b0968310f425791ea8cd319a49154b39805a05fc1a28184966f4b2c4374521898a148227fc6b309fd07b632281ed04ca00048114a6f8da629ba48ac34d05ee42ca416c38f0c7e09fc589481b9e1a063c74246338c8a24549a242bf93e61cbc4f742a78a4a11a46ed414b85ce1a440ec82a70c661f0c15f90510295129e34286be869704cc1b6904c82a3122c0a8881b094d023e61b82a1011e2e14181839f06a20d3c19e834919862ec464b8c8b021e158c3de813908da0ad45e742a186420e7a0abc2e7021e1a3419a82a0811f13ec4168c8b0696023c27a8157215a14ea416c82d16822ffc1728b39060613d41ce84e9196e0c8465d86930e2a233683e87c2905b2d045ff82e509f632f41bd837d06f231b45e78c97040a13d42748b37196e32ec46686b110592d062f58cc10606176465f83a106f618bc6364b3989ea32dc08a8bb1073e0d3c61b4b37826604dc5c284e919752cce1ab907e965b146429e4b2b895e14ea0c8c19125052ca610f806108a2496a58ac6b1058220ac2654911a682)) (q (ReplayFast.packedGroup 6 0x33bc10f8dae8c5f007c1d68bc71eea007c215841907660eb40148421072618ba13ecdc119da087c6d6422b805e006c2d881fc8403007c1d68421045608045b5827d0d8a13b42789185191a2e4a362c73f0d66222c362898b0bd617bc2ec8a8914be2a1439e83cf14fe138c53d473f8d2a1acc01782950522214c86f86d30b621cfc36b89a50c361c9c4cc473fa7322ec2362c6b311161b1434a83ad0e7e17ac2f785d917622f045e388530da6210c7da864915e229b456c8729079e2ae42718aa090870eb44214bc79b820e4c6e74bc1841a0eb41488245059a323411b826da5ee09b2445c3ad075e375c148888a8e7f1acc1d6801b005a25fc5e0899309f6239c09581130e7e0e4c78f4bc18e5246444d2473f875a3c946ab829085070c8c0898f2484fb0804115919104fa2dac100822b0506180400f842908320ecc0148421075e120c39f805715d62f044ce8add0bda29c48b983ad075e1ae46ec83cf15492f1606481b097830bbc3918ad715ca1a0c2bf91ef0b311cfe21584190c4a1fac574427d96d60804141801f0c2a1cfc100822b075a0ec435a83890da6461c13e88b496d70a0c5b589b2977b0bd48cc4b6b85062614100801f0c3629445b5848314ba17645dbc62d14992dae1418201130a2ccc4fe861f14921a44115860107660eb41d786b51fc60e243698a4d230e15fc2cc882f10e6466c52a869510a609f69c08c8c840308ac1418601003e09f45db8bbd0fbe17842f685d712fa2a2c1008a55134e292452c82b51c861a242bf872d12aa150c2cc8a45107215648208a41079e04dc2654201803e0a0c13e8bbd04022edc5b587eb17032be438e8af496d708ac5ca827c91170eb41d78fb707263f1a13ec22b0506180400f83b3075e26144d08aaf17021ccc39a8fe31332264c4cb85e90bba478c7218987132a25242a185590d1215fc4c78599079e04dc41c9041099508ae141801f075a008c210822b130a25ec13e89a117021cd44c991e3177d09f600f8283045626145e086b312f60eb434a888b13321c9c13e89a51b822daa445c22b11152f064bd8985075a008c2108aaf133a1cec3918993134a3ffc5dfc0e5147d2e4e359849e934f29542418a5d134e29423f5c72f0e462bf430d8af084570a0c00f822b0fd6276c5c98bbd16712e4e00f8b9313ee1ad414882cd20c52e4e393872313d617ac4f747eb84560a0c00f83ad0fd62efc5c986b3052209746e04bbf875a008c21086b513760a440728dc104b6351a5c9c483177e2e4c5284bbf89062efc3918ae90c36272a5dfcaf10c36274a4ddc38b20c51fae141801f075a008c2108bbd147e039415a84bf15ea1cec3918ac123c62bf225fc01f173e1cbc38e91e315f10ad600f8a5914aa1c5c39684bf14b908ae141801f075a10841d7822b056a1fac5db8bbd0fbe2ce432a85ed147e25f44dd8e4910862e6a5dec42b083217ac2f2862097370eb4011842114b2276c51f80e1017a1ec425586fd13f928fe135825d1dd11fae00f8283075a28fc14b89cd0fd61b6416b88530d2a120c3f7884314a2276c5c9ca5d0bae18d45264a3f84564a2400f8283056a0eb451f8f75075a2d5c4218a1a947f007c215841907660eb401484210fde28fc5cd47ef875a3dd215ac429075a008c210802d04962ec45db89b313964a2439d87230e7226fc4e989cd1ffe26bc0c280e516ae4f647da8ef125b23aa2115c2310b620a0c00f802f00360ad4115824703fe1a8494b82b684570ad43f7822a947f0e4c6e0862f9b86290a115c22b075a28fc3178b4d90863dd2317ca5113b618bc5264a3f87660ebc2e5484387263da23f7c2330caa186c3f780f311591fbe01184210fdd0ad611985b1085610640118421256e188432a85eb056a1fbe07c80e0856b03cc5a64283873e210c5c98bb7071e007c21483ad074a00b41d78245069e0cf40c182b51f3e3e947a282f90c92097422a828313ae245c51f87b4856b00b44218b93176e0cf4214834f03060bfc1d6802308420ebc3f78fb71e8e071c17c8bbd1dd20ad40724bbd88aa01a4135903313ae059448b47ef977a210c5c98bb7067a0bfc1c7842b085210641d883a1059a0dfc37288b50c4218fc936825d0fdd2ef642182ff01212ede21584190c4e17849fa4b9390860bfc5c983a0976310ac20c85eb0bca18925c9c2d7059a2c6a421c84311162ec44d28b9313320e841bd863112f52ec65c9884306fe0e6c1a889789727210c16582c316370a441cf488b8c3625e2421c01f07660ebc4d08843133a1c5c39689a513260dfc83091e30dbe25244c0828f20ee0b1c170830105ee172c473897f132e466c4388b1b04de25ea421c01f17622684300842b0832174c2ee8303132e18a44ca857f0d12166441e888b176e42cc4218b92976f0c8419e89810d9a1bca5d8c9a113321cac38c899d117e26925c2cbb1170a26825d8c99905fe29425cfc72f0e6a2af25cec9050e5e23ca5cac38913912e4e4bd863513492e16395899c9703268438e89a496f715ec3894b6d8d6a2dae369885286630b8c1984b4d91be236c39788bc969329c453a871714f12ce615f89da955f2abc4d041f78bca07da564c9eb13de1cac4f94a8b95162b82557c9850e5e2672545cadd0e5e29324beca3914e21cbc53a497389062bc4574872314a1127e2158419093d219e214841909ea) (q (ReplayFast.packedGroup 6 0xbc00d82a9139609f44e7872d0e2e26fc4e98337a0de195c23c93cf0be909f61d983b124d1038603a830f073e015c1d983b10046108413e80e101ca0df41d082cb058e0bfc19b89cb067e49a44e7433f80ae007c00d80230e5a26fc23f8db301f10cde1658057085610a4017801b067a0d4400e86e507f6093a13ec30f073e007c214802d04fa451c1a4833d06a2060c18a80f5003a11fc2d6430f861e0274011830302aa108407085eb0bba01d41d6802f00360e7c51f904b13510c3e18181550ba617a403a8429075a0ec40118421075e0b2483b83a106fa195c072847f147e15b418789dd129a27dc4f489e313be153c1e78fcc84fb0eb413e4315875a006c01688db11be227c38b889911c6049416dc30120ed09b62af89068403006c016812509de04b208fd39512f101d608f8271023e166416d826d00ea080400f83ad147e27544f989ef051a0b9434387170e5a27dc4f1837f20c2201c2ac91e30dbe277c4a689d7026e0dc41d086ab07660ebc16385cb13d2081c3e3411f8b320d0416d811f0caa015c03a8201043610641d6801b0762008c0168337067a0de419f93f5018e177c1d082cb060222d409280a1062a226407c8b06866f01d419b862986f628540aa4337805a10a41a0807505b610ac20c811f00ae09b42cc801f04021f2c19b8629069e060c124865504360eb400d802308420394070837d23c6403c07c812500fa22642b08941127e245c35e8944866f10ac21483b10046108419b83a105960b1c45a826f0dca478c07247cb8caa086c00d8023084216b41bf9077058e0c0413780e1003a4fd42ef80a10e7f2e6407c45ad8b5a1cfc562871715811cfe390872d15f916b657a8af90e362af22ccc34105b6047c02b807506920bdc9fa833707410d061cf8074866f10ac21483b105ae0dfc1bc86e511690b6e08f805700ea080410d842908320eb401484210c3618544e6928b272a36bc8b9426d823e015c03a86b3163609b213eca3f135109b608f86b300ae09b4361885284db047c03a85dd085610643148303085209f43f8411f80ea09b418185990856106408f86210b5a09b403a86b30c4e214c3f8830308560cda13ec33d04f909b62158419023e18842d680750e7e007c1d8826d0f960d0416d88b486830d041cf47cb80ea166616683a085b70b5c16d826f04ba2b221a0c42b0832189c19bc33d085209f683b86e484db10ac20c862700ea007c1d6801b084200b416582c306020bdc429839f069e09244ae812511321e5208fc11f138e1cfc324801e823f294c03ac73f023e007c5238201023e01d452a82f30d56007c51689a70c02186c30b8a5914920ad4396868112aa29141368aeb20de390c52686df0ab2081c2bf8a1b1482166414787ca84db0eb40118421177e276a03ac075145a0914190811f0402180400f83af0d6609b402b861b0c2e19542f485d314b2292451c8a4d040e15fc13e86890b3227f441c834106aa0cdc806813914362484910846d079e25540818a4084fb0eb41d782e50d1a07647d28fa707ce359a136c6b300ea28b4122873f023e08041d68a5104f6276c547829104fa0b34167826d19192a3e08f8a5100ea28b4122873f0402086c00f842b08320eb400d8023075e2964310873105f6178c522888b09f63e94050821f1c9928b608f89b280eb047c03a89b2939b00bc00d8abe80eb01d44e6824a8f970dc441e81370f95273608f8a8f14b228b403a82010c02007c215841903a207cc524862103be21043d38b6b13b622f44e68a550e5a4fb4522807d08fe03e24e6c42b151e106451681f30c42174c4e64b6b95d6273608f8a2d03e6292410081d10c02077c41c900d149a4884417887310821e9c5478a590d1210ac20c86210caa27345b58b9b911229525b5c5e914720f9c1e7862b14820bc493a49cd83a2180408f8a2d03e629240ef883f103e273434d8317054a042415e8a3c939b2a3c08f801f08520eb401689a7056a27340c2817914352bae1d983af15d52a3e39f811f003e186c523c64914a128b6100821b045601d412546fd85f6178c479888b0142020c72640758e7e047c100801f085610641d683af048e01d4528827b13b622f405e89210dfa27f4516862114b20bec19a888b1f8d28b621483ad005a187c52391291492286c0ec93d88dfb007c21583b30052108414a90df0fbe120c30f86b5212501d608f8201003e01d437e89fc82f34e847bc40758c2e292430d8a59048e0eb421081d91f462e6c195833504e2286c4908cf7017a05e403a46fd823e186c52c8247003e437c37e82b5143610a41d6802d12aa061451687b1124228ce0b28f4c9117296400f87df14a2173c3988a4d148a1fce1e784e314811cfe1d68f6885f728e417d85e30fbd18be17d87df0bc629b217dc5df0bba25f208fc3ad023e3da2114c22914e9047e317838f0402086c00f83b3075a006c1d8802304f20e4c13f8f751b061cfc3f985b10b5a3d6c823821f1c4a047c3ef8aed0bc61cd405084fb1571047e2d685b10036008c2ef861701420d7c1b182fb023e0ae23f9c3ad1afe1fca39fc3ad1afe0e4c7ba84850e7e2e042ee87f38fe62a3c742918f1eb5210e4218afd0e522b02421c7350e3a2b123f5cb9f15ea1cec560473f8e461fac4e946c584de28ca317c3ad0c5e360c6bf829084fb0eb413e82911b86) (ReplayFast.packedGroup 6 0x1d42d0828282a307bc1418075003e0eb40a8825513960d145a6425582a209542c586fd0506007c0f787eb0a621aa407083b307621cbc3918afd208e1e044d3835e8dfb05440f78283003e14cc37e81598e9e056455c474f8e7a1cec57446fd803e07bc0a882830a660fec35a83b3075a0ec4250c05724d22d321fdc3fb158a1c8c55e43fb8e761ca457c415183de0a0c03a801f02a214cc250867b14de0fec2f589930e5226921fdc0750cf629bc141853303de007c1d684210dda4aec1fd46ed95e21ca455c467b8d660ecc1d683b108421506934829985323232250c1510d2a0a0c29982550b1607bc03a801f075a128433b8dad0e060d6c9ca44a18d2a1acc1d983ad076249a44298a6f0db215040ec8fa30646288c3948a3482a3095433d8a1302a20eb437689a082a31a440f782e30506007c1d983b102a214c454885eb090a138c554848b094220843a886c310ce411c4848a310646094a0a8c01f02a22b0233dc67b00ea095414186fd135a257445b46fd875a1bb60ec8f5a8cf7095434481ef003e1cd439982830cf6283455c84e30a622a84544848b094220843a8919509f6240233dc2550d1207bc00f8735050601d41d68f870dd217ac4bf8993051a14c4271898b131e1ac424584a11032208443287510b1e0cc212ac1ef0506038403a801f075a006c01683af0dda095437e85e315a628244ca87330e6a2b2c55885d70a6213dc2718ac709f62a0c5338a9d11fa04ac33d46fd8fbe2abc2f08ad30e5e2b3a376c3b3075a14cc37692170de72ac439d8ace8ddb0ecc1d886b30bc62ac439e87291596245c56b425583de0a0c03a801f04aa2b4c504872f0e6a1a345678ab10a62138c5418a9d0916233c250895d10424e543a8833084ab0a0c03a85e304aa16864e5895d11b5095600f81ef05061cbc4d389ce83df03844d981ef050601d412a8345834e093a12ac1ef0506038403a8255117907be141802f003607bc1a286ed0b420d641ad81fe8ddb0a0c0f783450642038452485b513fa1a4437689d714a916d61aa89b2868b03840f78a4903a20a0c03a801f075a0d1452c86890b423e1c37789b30b6a29543968a450a6228f437681eb130a10bc44446ed94920744017801b13fa07f494085d70f82293441e86038afe167a2dac3450b4207bc2148419005e006c2da85370d320a944ea45b5875a0ebc00f80e1068a296403a85a11f0e1bbc7e385d30bd229343f98a388b4303840f78a4914b21a240e88283003e29443ef87310c0629142718531148228f424585a10e9e20fa1a2c1ef0506038403a801f0a6614d45228a3d068a2944392873714ba29bc52a434581c2292434781d100ea007c1a28a550e42297421786d323361c0c35089fc868b292434781d1005e006c2f585d303fa293418b857f0212167c87182bc83df0a0c0708075003e07bc1a285330d3a1c0c52286d314ba1c943908a510bba29521a2c0e1003e0eb400d8023075e0d143ef85e510ce1bf44c2434581c2296403a801f07660eb41d883af1f0e1bbc3768fc71ba216d417d85e10bba17344c28a55149a1c5c39682f3040e0f3c52e8a451482411c08184e513b6286a0f7c1d10506038419089df06b60d541a281ef14b227f450d89850d1a1b3417282a320b61d44439888f0de628544eb8b9a942b038400f83ad075e294432782fb11163eda4efc0e11365276e4aa8dab11e5275e017801b0bba17ac8a549d58bd607f24e6c3cf09c62a7219bc3ad15d60cda4d4c0230842478c06f49a780ea237c4aec0bd049d25361aa8781875a2d3233dc113079e3caa2f1c3b3075a25320a6c01f075a006c011814d0bca26842ee85e315da1cf413f8ac109f608a40508e3e829b0744017801b15a6053450981fd0d221e0456084ed152213ec4848cf30f86207c271867b15511e0600f81518e7a17ac576414d83a2007c1aa81eb062e49044d08109024624241758a910d1e0544560873d15da17a42e9822915c205343c0862a82a3242427b84e304520544554494d8d2e16fa45ac3b3075a16fc2f2930085070384490801f08520ecc1d683b1005a22d4141893f0e761c8c39c8931128a24ec35a8fff0da6015c0bf926910a60c6c350891d12360c8c7ba428381c2248445a8075003e0ecc1d886b3050624c439e87291276251448bc05724d229ba141c0e1124222d434a86b307660eb400d83b1005a14bc27d8127125223942be8c8d24d2214c18b86d912360a0c48e48b5803e10a420c853d128214fc39784ed127d1f2e5748af10e2e2bb235ec72115d1160621485808c5b355c934459988164f4a1fdc6410c8e3f421b8c4ed0a7d03860708075003e0eb41cf8371228e0d241a883fb07420c0c18087951ed216643278f868b33006c0168125075a2404506810f1e190fee1d6802308420dec1bf837d01ca28fc4f589f70e3227ca1b8c0e107660eb40118421075e0dc41d082d306f60dfc1be80e5147e172c4f589f70c5a27a21b8c39f01c2007c16582c3060609f4187c9cf13961cac4e340e1803603841cf8b9901c202741cf830f00ea007c1a8801d0b5a0d0623f8656867f15dc0df431592de0aa60b2806e81c30c3c1d6801f0852006c016839f01c2055418082f70552451c19e83510306049444c8941127e1c5c4a2801d06290aa6070815505fe0b2c5758075061e0e7c02b801f075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c5084157803e1fac1c781f706660b8c94787c30f1e007c39787eb030e05440e08195075e15dc26c8157270a3c4c2618aa4857f10a420c853e855b01d400f826d14fe1774155c3b715610a6656583b7151102260c380890556007c3978283830e007c3f58151038210a420c83b3076214fc3539047145e01bc0b291e312dd07de2778b9c8113061c00f873503ee022409884fb140e045453f41f78e5e0e3c3f58a11021e04545ce84ef151904c61e48a03021e23da044c4ed0b0101d60448187026201d415540e19086297452c871b148901d615f82ad053204c43598089030e038403a801f085210641d983ad005e006c1d8802d0d2a0cdc0fb828310a649a436c81830662031c1a085eb0bba47c21a1ca5d143627f44798a410652043c2a584c68683053452e872514a10a0e02b814d05050cde09886b307660eb41d884210a8214bc09884fb057e0ab4044818701c2007c1d68f0d169a2dca198c331140a3aa40c58e7c86633c94781818d1ce507de15f82ad053204c43598089030e038400f842908320ecc1d683b10a72291450384f5029a0cbc47d8057021e07da15fc2ad026202240c3801b005a0afa156c2ad02621a6c14a86b30112061c21484190766006c1d8802d24d20c5c1528127063713ec29c42bfa52a04b214cc29905590ac60c382aa853304c41d684210d2a0a645b642ad8112061c09882ab885210641b8853c84db09b4576873d158109b63998735157108363508b6c82d30fec51d41318112061c070801f026205a452a8a590e2e1cb452e8a4503820fac044818701c205a400f813114b229543968a450e2e29740e08075075a3e1c37486ef041a095615a8954841b286c0c9c16503260c420b4c075003e038409887df0112061c20c801b0fd605a41a080c083df1a9c29f41698112061c00f81310fd605440e083eb02d204c4044818701c20d840f741698112061c00f81310fd605440e080e10fbe01d40b481eb03de0ab415591e304aa0cdc1c4820d0cae09d44de823684ab0eb40118421177e0afa0f9c419030e10a429f41ef8112061c00f81310fd605440e091e3075a07bc3978a2f066225ba0f7c3ad14620cc44b841eb87660ec418d82b1208d0706214802d030609b40bf415197021cbc3918afc826302240c38075003e10a41d6802d02a207040f78183026207ac44c818708320eb400d80c706ae2d320f5c2950d422db4044818701c2007c20c801b14ba1c8452281eb018e2ccc1ab898505760bcc29781d103e628f452484a70d0a10ba0f5c02d0112061c214807503de060c0b4c3ad113104c603a81ef0112038400f82950d422db4241802d030e10a40c186e7075a07ac52e8a1b0e423e1c0988357136504c65228a51030e10641d683af04aa40d423f817902d23d3c7a3844b026218220b4c3ad074a0ebc0b493d71f8e112c4c84255875a1fbc9f18e8483d70a543508b6d075a1c8c51a83251eea0a543508b6d06ae274a0e0c089030e006c01681c103d507fe35a86d300ae214a0f5c0e103fe27f400f807501c202241418187075a095452e8721148a14bc51e811503d63c9419484ab14350a0e1d680571bba29443278d7484ab1b4c35a8187085210641d983ad076200b493488530d3e28f429c81151ffe3c940bf83290636286a0ffc01f07661cec391873903fe14bc1fd8ab90d6a1b4c02b84c483ff02240c3842908320eb429c82551e1a061c21483ad005a07fc7ff817f06360a0c19889f9022a287a198c32514650a0e4a8811512b509562148419030e14e41d983ad076200b437f81eb03fe1ad47ff904724d205fc02b8d6b12d6059451541ff952a045450b41eb87660eb41d88d590c590546044818701c2007c1d983ad00360ec40168a5502a214bc54681eb142204b419781151ab2355c0fb41eb8112038452a807503de07aa0fbd2691e4907be35086d906861c0a0f5c3ad145e0c947ba8357139505460c3842908320fec55e86b50da61d3c02b88530d3e14e2044c0e100ea007c1d983ad07620a0c0f78151011207ac0fb853307f61ad40ff8abd09421d3a0ffc01f00ea038414181ef02a202240f581f70a660fec36986b50a6a07441d983b105de1cec39c8ab914fe015c342926911b21bcc21786be83ef07441d6802f00361f7c3f58f870a6207dc55781fd26020bac2e68a8b040e07fc3978a9114261a1463f839303ad07fe3ef8a11151a2bd434586ef1ace01f446d847f0f7d07de3ef85e10bae2a2c0fb8841105e1d4443981ff14220cc457a41ff8e5e466c50941f783ee1cbc5488ad30afe1a142cf41f7959e2bd4344860283d707dc03a801f01120a0c0f7834502a207ac0ff41f780ea007c044828303de0d140a881f703e607fe4e7872f139507de017801b22961e02044c08903de1e0400f414d8dda1cf43938ac4811307fc0f7801f050619ec0a8808903ee0534399832103a20384017801b2296173c43389d70c5e2404506899915b2020c176868d0e8107fe0a8828313ae17940f7801f050619ec0a8808903ee053439a873303a2283455c8acb0d220cc429884e30f862a24550881f1fcd07de017801b03ee07fa044c67b0506069c0a8802308420d5443389d725762b0c04441518506054412a90df034a19e212ac15103de0a0c03a801f04aa1cbc1a2894d139d0d1600f853306b21a844bb83fa84ab) (ReplayFast.packedGroup 6 0x7ac570415189da0a540a841f3803e1c64091819509da06c403a8a0d09c613dc27d8aa114da240414c82e70bca173c4cc8ad903d7020c1e7866a83632a4438c8a88832b065438c871b1571065657687251581048e2f485dd02462b4c38280750852006c0118421075e29d41db8a91032a174c2f584f509ba2b0457089a1014208a455485690a960f3c72b41238bba015c0708705003e1c6c0918ab109da054427d85dd141213dc53384ed1506006c011802d075e23f409581130ba617ac56380a1132a020c4e68e18824717a400f871b0e0a1ab4214801b004610841d7812302ca065453f84f509ba23ec2f58a990ad2174c4c980a1026a2ad404182f1079e081c9108cf11cae212c38587d0832b015c070870509da054427d84ed140606540ec81b0832b13b42718a7b0bba06540d8c5eb1315065647b802f0036008c1d7821b010607f40508e35079e174c542416594ca13b452f4123803e1c6c02b80e106061c1403a849b076e29942e985eb14d2261c0a889ff0246138c530412383b20b9403a83b70d121b2424581230ea2054e15082a282a31acc2158429003600b427d869b10a61b941bc833b0922049c18b41238afe1ab43308635051a0a3c4ee89ff143a0cec85940e18e0a01c403a801f14b2038438c84ed14a228f4081c5dd09ee292404bc3b7147101c603a801f071e01c4382871d01c2054424284f709da177453a8a91076e2b4a038c07115fa007c04b87eb071e2bd4177810315a6048c4be84e115521a0c35591e3070a25c4518836d051e04dc3e3801f0fbe032c2f68aae82472bd403a83b715224664438887d2082478c4b883851462048c26c8aa882471aac09b92230243007c1d983af0406172c5458209079e2ce426585431c85040e00f838f012e01c43ef87eb139e185c32b847f11bd032e103820515162bac59c409780e22bf400f83b30762025c2f286970b9e17744d0904715c209b457682eb04fe081c51886af09c613ec14783691552242409a904d0f3e089c27b8228812f01c403a801f15a6025c13684f714ea0edc2768a90812f01c457e85d315c22b4c03a83b3076217ac2f489a114ea0edc5488699208e28c410386af06d20a3c27a890905da020c26e8aa9026a3bcc0a940898d32040a038c01f07660ebc39a808900e2025c0658931108609b47f1906f0bba2ad433286df156217ac5118993064e0bac10385e914ca0ab427a88fb0106159c503810385fa048c15b89d70571032e04b808900e201d42768103019613dc575812d09c60e2483791e3152e1b1c36f854309f617ac0b2812106da06c44c58a8511ee29ec0ca8a1e83630edc4ca8ac711fa2a74513819585d6081c09a83cf051e2c520b2c98714be299c47a8a61143a29a417582070d1604d4358848b051e0da48fa40cb8206007c39980750532032a081c01f0e660e3c1d983b10bca1a5c2e784fb0bba1214544899912022b64271904705d61abc1038aa11456122c09a828f06d20b0441584c9079e18ba04bc08900e2007c03a8097020613b48f1848509ee1774096ca7915ae0edc54a4103803e1cd41d7884304da278c0818a990bd6007c136899305d6081413c85d30bba17a455a8ab114ca0ab41e784f50b8a23ec42587a72525025e0448071003e1cd404b826d13c6258c2f5899304f2007c136884307660ec42e985e9156a299435782ad09ea1a6447d90470266020c511828f14b5025e044809700e2007c39983b3076212144f5896b09da138c1b58a8915421ac40968acb0bca1a5c4cc84fb208e0bac1028279120228ac147832706961f8a096c01f0e6601d41db80cb89ee29b204bc08900e201d4017801b004600b427b8097124a177406583b709da24a204bc08900e213dc011842101ca025c2f5812c812f26d404b88c0825b13b403a812d118a0edc2ee88ce825b13dc23f812c829f270c1db89b8825b006c01186f701ed04864b383b712b501c600f872f071e008c210893f0fbe1fac0a884bf00e228bc36f906f01ca272c46d809788fe02f407a4071897e007c1c7872f00e22e7400f87eb071e05443ef83b3075e04847f18389139601d4011842104e2272406f847f017a01ac07c8617012e17d2090c7eb071e1f7c21088db08fe272c05e882680e30a3c1c7801f0e5e1fac0a88121097e25bc1b682ed026601c43e48203003e0ecc1d785cb151608241038b39172a2aba090c01f07660ebc35786b115162a942e5855905a62a5a038c01f0e5e12fc4b7813305da0c9c1b681510f261f9c1ca80711c8609c42a18bc480e30e3c01184211672039412d80708113007c39a872f003600b40c38333011204240a787eb02a207040908125120a07ac1768a2f025a12fc4b7412d826611b43bf87d68243061c00f8735029e1fac0a881c1071e0424199872f032a25bc096836d0242137c50881f3154a0a34171928f145e1ac409b87bd20b61b7c483904d0f221f94837854303620e5412f8b38825b04241998187003600b409681eb145e0da40b28190829f053c27a84fb09fa0ab4532414f8212061c00f83b300360ec401690b5024e13b427884dd108609b447d88c31532411c2e982ed13261ac409a8a23156a081c0a7828f06d23bca0f9c1090666061c00d802d14220494171928f0f7a04e4236896f032b0e2c864415787163faa044c089056207cc00f872f02ae)) (q (ReplayFast.packedGroup 6 0x7ae19088b7115a158c1a7810f113d064e475801d1135054683b82c706fe09ba090c097011e02240708af9134a1a041798121142e05444fb8155073e0c04190890d0d7e21cc4e9905b069e158c087894482a3038404b808f134a2be4340808900ea08140a8830107420bcc355837d06f225d451a84e5155a222409b922310f9054600d80230142238c4e9847f01f2185c9f3412180ae022417b86a50325025e02b808f0112038403a801f012e2be40968ad716922694090815513ee054450b86a7032706541d0415183b205440c2c4ef121905465de808312c1048656b8af9134a0c0417b890d142e2ef404181d910f217d484e8aeb27da27da04bc01b0046022404790770602028403a8097003a11fc07c93f527cd025e1cf832120ee0bdc46d88a9119e4e1c45b408f812e13dc04b84ed0112038403a812102a2023c0968a95142e17942e784e309f626945728aad121a0b940f54121917e0222081c8cf11820edc462409781120c0c00f80e1012e06141bf85811d6e064a065c2ab14fd025e04480e10852106404b88bf0206023a04bc08906060f8404b80cb0bba015c359808901c201d42158429025a285c34c81f703e1032e83b8088812f0f8404483030bba038403a809709ea41dc096409781120c0c07080cb012e41dc48640cb87c2177402b86b300ea0ecc3328699025a2704579409781120c0c0aa85dd00ae1acc07085eb10a6174c3f883210196025c83b8ad6819741dc4d2409785ce020c2b38205040e27a2044c0e100e201d400f83b30762297404489fd012e032c522873114a217742e982031492293447982e702420edc51e8699208e17ac50d89850656081c3ec412180e2025c0658429083228e4081c4f10a6d032e04b8071011227f440280710196138c52084ed147a01d41db8a490bca222c4c284fb05ca23cc041866a819713b451e810300e9025e03880e114ba0ec41d780970196290426b82d5152d032e03882b5024201c452a801f01c2297404489fd0d1a1f7c174872d148a025c4838a1b0656032c4be807512aa13bc51e83b71492173454583cf10c61d3435f4121803e01c40708a5d011227f43468a5505d21cb45228097120e286c19580cb12fa01d447990b9024228f20a9c1af00dd04864fe83af0afa14c4259892106c2043c79383e31ef1032e2708a4109f213ac4798a3d02262334129409780e2007c52a872d148a02244fe868d01c229742a185590abe29044aa81370196286c195809711e604844be81ef106e054a0f7c07114aa0ba4412905b04a6054e2758a3c824301c452a82e90196286c090882b10f6466a090c07114aa04dc35580e114ba04846d540cb80e203841c28a5c812f01c40708a5d003e29543968a450ab229042af8955026e150c04489fd05d213bc3d18a3c811301c4044825507620ecc070807114ba032c823808914aa1a0400f872d148a025c0d58152819701c40448a550d02007c3968a45012e10a420c81ee812f01c452a801f01c229742988a3d012e25f42708a41019619940ab8955026e13e447982f50f46150c38740cb94aa25f42708a410d561f7c14a86b507660ec442990470d8e286c14782fb0bda17545248aaf151615fc179880b0861025e0388531147a01c40708a5d00ea0ecc1d883b714921a948238a1b012e23cc2da88fe812f007c3ef85e1155e032c0388a5505e61aac6d58254811301c403a801f03e602245288731148a13b427184fb09ee28f452088f314720edc2458135149217942e7888b130a293426482f1040e20a484e86492525022603a85dd0bd2022404b8a4883e701c400f81f3148a1cc452885e9147201c403a84290832177452483b7147a13b429e4097812e28f2101c5dd149201d427a8a3d076e13f451c414b8106052a0f9c4ed057d064e4df8731138d061657887311589054e0168429030a01c44aa8a1b0d9a24843d8819282470dfc84a40e180e2007c38280e10b5a048c3e581530e2e29540f9801f0e2e080c1cf833d1395080e00f871714221b243568429005a28bc1b9839f04060d3c49f81830452267417f85d702aa2b7431a89ee84530b2419582e504be27bc102822907420df418a4229851a0b141808905021e4a3c3de80dd0452413212fc2e506560a341bd8aeb02aa2b741808207120a043c94787bd027241341888229826a25bc552855b037d080e00f8717139507ce0708071003e054c38b8a5512320bdc0fb801f0e2e28bc214802d127e060c1d0837d03e625ba0fbc2f706f20cec1ce41f38d920cb40c9415380e229640a98919057e1c1400f80e102461f2c02b807114b2054c353819505ee0e820cac42b08520b5c1bc81f082a703840388a59003e1c1409187cb02a60bfc2eb81f715c1054e4d080e1142601c452c819513422b4c0ec8af50d0e0ba48cc887320b6054a0cac1951522038457a8a130d0e0ba4146801f0e0a048c3e585ad0b9a2b8410386ad09de136435f8909155221c409a87092099065650981f3032a26820fbc1550c6a27ca0f9c01f01c21c1409187cb00ea17842f68ad3076e2d220d8c2d3117506560708af50d0e2224439905b05d201c452c89cf032a0a8438a419580e2296408a91471281048e38f871915e90386382801f01c2048c0ca84ed036205440f98a1300ea138c27b84fb155229d448483b705ce2b4c2f285cf1342) (ReplayFast.packedGroup 6 0x13ec00f84ed02ca0a4c53c872714720c0c0aa863113b90a4e00f88f50d2a29b420c801b16da0a541668d75261627fc8c38653022616646ae425582221aec2fc811114da007c04487390e3e29d451c8a790d3a0dfc5b6820d85860e82088c08f08fe02240888a7483eb023c23f841900360e7c07c835303df0d440634111936a040e30d865681830444546408f818207bc0fa8103118a030402b808f0d3e2db41498527003d07d627682aa822329c41db8ace8207126c03a811103de083427d81f50205083608881ef041a138c12a81f509360a4c03a801f119e04b41db872314e109560f7808f07620ebc369875283eb0a4c00f84950182023c34e81f4841b044424d80c103de0aac2824111852607bc27b84e109f2044417682ef120904460478111041a1a74467420d8526030400f820d0e46177c567420d8182015c0478b6d0bbe2b5a08ac69d0d422822088c1ef011e09540888115022614cc472411184aa07bc047820d120a0444299893e841b0a4c00f8723056e030402b808f11de083448642b783de023c0888533113d09560608057011e095446d82e5056e2db2172c01f05261c8c471425591b61a3c14981ef011e1afc439905b11e2259419782550a6624b2060c01f03de0304047801b005a0bac45e88d7116e0b9439c88db09da1a5427d88c516da226c09581131aa10bae04782950d422db4172c01f018222f446b872711c50b8e14a86a10cf90b862ca8f5685b71acc9c742c78e7a007a160c73b003d0afe524872915ad07be0f7801e84ff0dbc1b48a3483ff0ecc1d686150b7d07be06081ff117a07bc465415982b2291452a873714a107fe047869503fe232a0a6c27f029a291215bc6a1116d0a4e06088bc83ff030445e808f0e7a1ca446b81f583fe238a0f7c73b11b503060fa808f03de231414984190036030421583b3005e00a40118421005a14bc46482b705ae0b34521825111590ade0fa808f03de231434f801f07360b0c1818b6d11b61c8447141f583ea023a15ac2b50e4a1c7c55e42b58d7a2ae2158c69516d90ab6392801e854b1a7c5b642a187ca3972149c08f03de14d44624273a08220da112c71f0e6e2b120f7c08f04e607ba0fac351115907be03a801f0936238c15288cb03de235c38f88db09ee040c2e781f483df126c15288cb0542023c1d983ad0556236c17982930d3a18542df85df0b9a074446088d303de081c43c909d044a020c44d863506020554459429389360a94465807502060a4c45986350baa234a149c49b0556236c15086850436023c1bd8915201e22dc149889b19e6421499242ab80ea177427b8102854b01d400f87210e4a236c46b85dd0bd2040a150c49b011e22a413988e30542235c00f80750e3e236c2f785e502050a862f080750bda040a149c8a9116e0764467421187660ebc108407180e2022452c40e18112038457e428d8a9a2ab20a8c51b02a10a0e216917a84ff15c41a0426d8d2e22d212fc03b23f1095634284a484a7092444142298d261232113c2e704a50826953848884071a9c15240c38e4e030a04ec519013907de01e935483e7169c85041f18b6e128a0f7c685111107ae1098586837f15dc8d041bb886e28da044c6e7011106ce1f9849881ab03540d940078002001a0cac03d0cdd03fe14980fe832711643c641858a364bea0a8c675275d04e601e93568247107488c410da6e629da061c63f21b5027621b8868812f1164960408f91be0226044801f011e025c4e5872d137d02260448097085210648a3853c812f0224070810d012e274c1cf81ab228e0cf40618945055228d204bc10d03560274044839f012e451c00e833d018622e4154889e812f025c04e84790bbe4fd432b410d8112043409181c1033e0e7a091c097013a023c04480e115f225d41be839f07420c8417f82f7134a285c2ef81d703b22b5a090d2e100d5043604480e1021a25d41be82c9067d0436044810d06fe0b248a390bd12950436044809d024641dc1cf82f706ca00744d48891114502760a88089003e023c04b8ae9013a2b241cf812100fa04e4187810d049211ec07c4139812e023c03a801f00fa043423d80d980d603da04ec08f0112007c070809d06fe0e8417b8a11060224141cf832105922ba4016830f228e0cf449f8a2f021e1b342b187bd02720c444b7810d01b206ea04bc08f01120384038801f07660ebc04b809d06fe061453883a105fe0c045c289050106048444e89ee8243023c044801f01c202741bf83a105ee2844180890500e20bfc5c282e1073e0c84574827b040a089c18787a1228e416c090893e830b025c0a8c01f0e560224070808f013a0dfc1cf83a106420c0417b8901141a466c1878873069e416c3ca8121821e158a04ecaf90e562bc204bc08f0112038403a8057012e0bfc49985d702aa0e8457c8ae513ee0df41bc81950d561a041048975146a178409686a7142e0ba46d58184812f023c04480970242173404e899d132e1a04355837f20ee0b241cf815105c20c0417b832112f6239c4bf8209051a1afc438887301ba416c4a485630abe043c0df819f1225027604e88c1003a26d204ec2db0326241417880830b9a2b741039077073e0bdc1908a110d1a359c4e581d1003a185c04e824e8327006c01180a10d020bcc83b839f05ee064c35f887320b607ac00e847f0e7d))) (q (q (ReplayFast.packedGroup 6 0x86c1d782c3059e02046ef8cfb046e091c0a28d288053008c0148411004613cc1528081075e377c35a86d3041a08ac0968d7507660ec434f9047011e33ec0b184f12116087c08f8d29130225fc473899d017a0b9c41185608053008c21484210052139c27c8927137615aa0b1c2ad0c3e35d40408cfb043e25e2014c6b50da6083400d802d025600a4156861f010235744dc89ad022623aa014c6b5085610641d980290842058c0408a4282c71ad4369820d02c6047c30d802d003604ac21583b300521084849870105860b346ba8d5d003e3de41cd829f072627f20b1c6b50da60834115842b08320ecc0148421025a290a09bc411004504b60408db48047024409b80230142008c0ab8091085610640cd81630da6059431285350259058e0cd802302c614d4011419b804602442ee819b0d2a36345b6419b8336007a0abc01f01220d6c1cf853502ae187c2ee8a6f033714cc0a6415786b60e7c0488695003e0444159815716da058e299810c82af15946ba413b82760f8c1f48e5682770a847ea412d803e0244359811100e2059434a820d16da09b46ba8de90c9e0a62086c0e1003e044409680cb0e520acc050c353073d008e6c6809102761a5435983b3076219f437c839f0276024434a8b6d02ae007c00d8023021a053427d84ed02b2058c2f280a082c70364047415982220acc14c87270259043609d815701221a540868111005e006c2f585dd03fa0564126840882b30ebc7bc83e31eed055e6c68091172604ee09b8090821b0244086813781c222fc038410d81220a5435983b300360ec4016810d24d20c5c1018126821b0244214841909ea0c6a081c9ab0c1102560cd8c8e81230244081808f07660eb400d80230842007c070869d012a25cc0ab810d05f20bfc1d0839f05ae0df41a983510522039410a82330b7d0436081801f012a25cc0ab8091003e25cc07083af26e604dc816810c826f1a741d983ad005e006c1a8834d0522416204ac0910206038434e8095083e07fa060c945127e1c8c49040958122040c070869d0bc207fc02b801f011e11fc0b4813705960b5c1cd8351069a4c02048c421012a106408180c10276120402b801f026e05a41658090827714bc07041378206007c0b480e107660ec409b4095820602540b1813a812b02540ac80c10a6a075e047801b01f203dc64c839e83630ad457c822515e1055602b8137a4d20e7a04ac0c102b204dc2978095011d04de0818163026e04ee0b4801e826f058c0ac80c10d3e0ecc1d881370cfa1b64081808f0852106400d8421005a06c426f8535060215a40c1813b02aa209c0f7839e8363058c0ac83b3076204dc08184290036008c21083af0142141c934878505aa0df42b684d682c703042978158826f015c09b40958d6e02540a14115822a2b141468974822b04544b1854b12bd04562a785551531030608180e1003e045402b8103025a0304088808f07660ebc39187210566032c23f81b103ea195c2e5839f0bea08d4048829082b3040c07041378bf208442f8411581820444081812d05260a62081c115020604dc038907700e20bfc2fc413782b214bc00f8137022a040c08882990e7203020acc137071e040c0ac801e826f1ad4369820d022a040c0888163026e28241db8a030a5e075c00f420d87660ec417141d7941a1cdc5034163822a030452a82a506fe083209bc6d3022a040c0888137054a0a64159837f003e1cdc065877b201e141209bc2e9059a0b0c081801f074204da08ac115055a040c36982cd083210840b18b7b0901058e6c682ac826f0b3436981590e263ffc2ac854312aa290409b87a30a5e28f20abc2cd041904560818115055601c40448af5073e02241bf829d0856106419081c10c4e075c579815702c625c20ebc3ad279e4c0411883a082c70ba421583b30a861564554813703ae1e8c0e88a910d46058a0e0c08906fe451c19e82c91282070451882a9217a25c2155c10304531d6c00f41158112284c03882f706fe040c00f839d06920c3a081c103022a015c156808f003a053e04489ce822b040c044808f003a273c0478103003a015c08882a5029d040e02b8111011e0aac23f807116da0a9415680c10566045408189b8822b044416382ef0cfe0edc08a86bf10e6416c11482b0858f1a8417583b7058e280a175c115058f0cbc158c53305610b06898902f26590ade1aa8ba0856324a41db89348557015c15582ad00e10aae158811100ae29241db82ab14790ac602b8111003e1fac5b682a50d3a1bcc1db8a7f0e762a32156c69d16d90aae152807082cb015c15841118556015c0b28111055a0adc158c2b100e10ade0888165147229941608a70855b28e45328a790e52007a155c1651472044453282c714d905960888a6505560ab41bf900f056e29b41068164856f015c5b6869f0d2a1422156c2ab0222299453c82ad003e1c8453883030ba60adc1a889b4856f29a453c90b3056d0ab653c811114ca0ab45364255818e197a0b2cb6d003e1a5439b8a7082230444536816514e2095453c82938e3e007a12ac11114da09540b2829314e10b96366836911410a4e00f8739126628e20b2c1110ae20b9453c808909da059453a84fb05250b9612a85d914d20444536801f0e4e28e417c82b78c6a277212ac2550557022453a425584aa29c40888a6d0ae2) (ReplayFast.packedGroup 6 0x2947b883e7072d025e008807b0142025c052d1051ed1025e7b8846b019501ee03d86510022366203dc0a1256a02840e4801100f6025c9d68e7e812f0284008910500f7025c08f807a812f0f9c23581111f963a34742918b00d6203443b8e6280f7112c1f3807b012e3e1c6c08d7d1eb6462c9378c1b101e20347ba85c3118e1fe430391ab27761a24375859f107221942479134812f11ac0358765101a3ff44378ede80f701ec7c38f5b231649bc4078f75118e4d6203dc46b00d61d94409880d0f723ff4089886f24de3b4c1c9899e802301ec05080111576025c740803924d5025e04b90271ed1025e55d80630072074422583e70752029460d923111da46a440688110b86162c2cb81d903a6126c3fc875904a646ac04284c10292025c281812721be30645a88d1502523c2204bcd771ae615dc7b78d15012e3492093c5010bd2140a066c393051501ee008811f01410046050801100f63a0455d81c880f735e47ab8053048e082494b87d51ed201ec784806f01fa2aec031844b07ce0ea4052923111da203c10d858b22d9004600880a1019a049c01a80371cfe430c73741278142004406681270ca62adc7b2412787ce3f2c55b8e7e819b1804325811100c6112c1f380a5183648c4409880d10221abc10e822110661fe43ac91ab010a04d47e58d071d0a23b48d4857f0d1e03342cd8839024e3a3a008c0a1204e01ec325801080f700ec01b8f5b00f63c32008c0a5101e180403183a92462086c0968053048e49bc94b87d500de091c02987ab0b6207ec0e2801101fa3724785412d9836170c1f3844b014a20343fc91ab00c620443ac8085026a48c4110821d102620cc3578d6d1eb6033447691a90d1e166c7b28839024f2acc131904c824b190c98a412180d63e1a08fc039043e192c91840cb80d63b44321803b1aee35cc1f380cb014904563288d9882273d6c035886f1d9d044601a803b1d09043e3bc8e84821b194c7b240e18c962aea066c44b07ce1d9447691a918362034408868f0afe1fe43ac859b261e097c41c813504e502860508f5d1ed602fe325809881434eb47c0803b07d2028405f40cb80c2114440688111ffa1d6406780cd238a4304060c26904ce04cc45540bf9f1e4eb47c083e908d63dac035925d1dad02862278601074e07446c48d851ed62e9c325880f102623b48d488330d1e097499381771001026612e924e81233ee40358eec811f191432c40898982102c7fc40518036066428f810122523b144b48ae7088a0144875853d227a15743a290a7038501d622190c50e0233f2038c7070ae625646ea85c1249500be19a8b34805b006c1098217006100a64d58606803b1ae427f401b80ea006c00e8070804700ec05f401f901a1d9200ec01b003e0074011814e803b00a400d801d045100a645f801e803b007c047801d0112006c4e7402383820e7a00fc0e10037008c00d840b0121006e1d983b10d66006c0aa82430045006e01184210036059495d401b822600a4011808f003e006c0a6847b09f613b4271811102b2173c2f285e303a200bc0168bb714a100b6356872704fe28ac4808aa115b22664147802c805f297451a8aad121a2694572827f051e1ac4016c08305da04d410388a50c55006e00d86b302c5006e014801f14de044c01186e7011e10a420c857d029a102c31f85eb0bba044404c82bf077200bc00d80e9014214e427a84dd085200b40c184210ad206f408a8f7b025a0d0c49040a18a6a043200dc2510036066c49e8f7c805f008c2058429005e0c5c36b815707ed006e017801b03fa094408f819b1d250266011802914de007c2058111029a17742f5899301962ac427a82030a6a23ec5038931021e052a014c023011e00a423d80910d66127c011808f005211ec04884ed003e11fc16182cd059e35d49c083a1230e05642f2861f0d8900a6011842111c1008e011802901320284060801e82270a5c36c81f48143028408980990052008c2148419003e45d40d84113804617a401180990052007c0b4841103ad031e69a83ba818305342f481688133026401180c106ae13ac27c801b005a031c4428533024d031e00f8099004613dc0608b330052023c17b89730bbe186c2ea8b16818302640168533004613e400d84eb024e42b4014802f003e13dc4b980c10bbe17b40fd40c18d420a541d983b105760ae41659268813314cc01184f9005207bc06381130db213ac494891b124223943498099044e416c43984f7127e030488f4113804600b400d812509d604c406386d903de00a427b801f03fe044c09686f91e15044e52a89fd143623cc34282e906521f1411340c78046006c01680c71aea13e409284eb022604c40408d5c822700b400d812500ae24a448d893b11ca192c0898d5c818f031c0f780290046023c0fa801f018225cc09b84f909d608042f685df0262048430d80d882430d7409041ff952a2a343918a3c824300bc00d81fd0336047c78c40c7852e031c1d983b1063e0c7416b9268818f10a40168183018e0d1c89440c78832006c0638429005a023c01180f5024244a20fac6b30d2a214a0f7ca5303de1c041cf41ef811e106400d825483372d5c4d7416380ae09f2096c09912360c944fc4099865e0c8c48e40298046104404780d90046023c2158419005202642f385ed0c4a04b435a849e825b)) (q (ReplayFast.packedGroup 6 0x223441a8574823f3da48bf876710aa4cec2c5860108d6194401f893d08962354419810f9f12195c38d90f90be5001632883210896472498a8a9f101e000c01e87ab118e1824002823b047e09640c840cd821e047c1f18f751f1219343778139127a3c3400190d1019a4f8c86a411f88960ea40898f751ed219448e48a9f101e061c9f18f071035044e300846b00d60fc432889431da1043e2258e2507c6010471080d58ca24c5204dc01f005e11ac474809b1d090336184830d21da01ba04dc46b0c0201ac0968e62805f0334235802f1f0e048485f83e307e243ec76e402f8022007c01780cd013603541f18f691c8a3d6c122804d046616c40fd89e7093a07147869011200a453206ac701021e03547b4410f88960fc48e588dd08de18fc24d857126210436122920881ab112c087803f007a3d6c4278f0c8137388471283e30082026a066c02f003e3a3400f80111be6033473f8e811d0a112c5a988131066192c1228d0d010208cc0ea85b1055e4de484f8af704ba17f42fd8e8f0a422acc74540cd9d020434742402f803e004401780cd1c4a3e1c7ba8f691d0a035411c8ed481ab3a147b4864b1b06112c040806d02260f847f282330b6204bc561881b1e1a05240af825d016a00f48eb87670ec6459403787470eee170428f914101f603549d141139ed23a145d3880f01c3292c3d5883a819b0334070410b8466040e05080f52485033602080cc8137026c7e540e1805e007c0708e6f002237cc7418e81008a112c08f864b16a6398c407881300da02343d587b91586052412e9141133e08ec19183251a6504066e49141072201ba070c01f002237cc23580e101ea1c42070c011003e37cc050c06d025d00be017801f01423da47428f5b1eea206c82440a1805e007c0508f1b019b0f8c0708fca814339fc0868e80805f007c12580a10206042c06681130a3e04040cc90ed1d8a2c1c8948319005e2cd43328b2306664b544f8411380de0c34592831d207a0e8c1bc8665166a0b1459389f12699033600f810b08d603d40368121088604c4037811307c20f8c4748f6922fe1e943b38f8904361ee432980cc8227112c08981248263006c40a80db12d104967428f69007e4c543298f888227071c08692291d01043632583d10ec9042e7418f6702163dd2081c44b1eae39fc7ad804107c6043498a40a1803e112c0088e211c4a387c6f983e3008e4c5404dc6531c5d007e00f8a630022389c04d8e0300d2007c9da8e210c962e3a00fc445003e04948f681a701423e040818f6a81430284222801f024a47b40d3809b02263b4409b8f688253096c09940a1888a007c09291ed034e026c0898ed102620282092c09b0022380c7138e211c4a04a4717411f88a2047a00fc125013611ac07b801f14c63da200fc12501363b4400f8f6a826f0f8c096d04322ce4aa200fd0431ffa2aec00f4125813611ac07b8049024a49bc8228a63025a3e0476b8f5d1f1e194459d412d826e2cbc09641379daa3b3c49b8edc824b026c23580f714c60492099c30d0a2206bc85b876d0f0e1eac9cf8174824b04947c0809b08d603dc081c09b1dae09943258451074e3ddc6c48d85088a012413891251baa15c4033806f033a147c3ea90d122f214f425886e70266040c7c741339e1e3ddc85d8f5d0c360aec14f8c5480cf09946e48747203a1eac3b887cf0f6a216c5ac9121216e145414392710c7a06b403383932431049604d846b022603da08ac9230a79044e225809b024a044c0998115026e096c43791430eda1dc446387b9229e4d1209bc11516fa3e1a099c1130136112c092804910de1db43d58131025a091c3ea80a4826301a4453412d966e0f8c7ad41138136112c0928ed507c604b40898edc825b112c76a8b53101e1eac09280491b9249b40378ecf048e1f52094c44b07c6194c8ed886e824b3b4c7ba811f90de459c5a940cb8dc60c7204dc11f14c6032c08f8fc9030e0154220809b0c0200447108e2707522b9c88d8415034e385c037896d0b6e388c07e83cb1b920c340c9852d0a621ebc715813110d5047e235809b0c0201ac06580111f023da4712806d00920ea42228ae7223647b4786806f030e069c07e8f7527ae064c6e481331f09026e065809b00aa3f2488d81a700de298c0088e211c4637249da85168137032c2278011088a2b9c04d8e271ed63e3c7c08f0f009244748f69031251a011403781871eba04b47bb80fd053e1eb409487770f322e9c08e83b703c1026e235811f024a11148f681a7030e4474037806d00920ea4573809b01423c247b380fd061a064c8b48f6f02671ebc91281318f124d6a04dc25d0c9604b43d68747203a1ddc40987b516a60a147ad8f0d1eea086c021829f01fa282c04d412da4da37247ac4129861a071c407880d0f2e1f7411e92e703b5049681892851f0d047e7108e2d1c4a40c45a983d11c3d032e00880e701964dd48828e24822709743258ba702e2203c46387ab13624d12065c01101ce3884713844f088e032c70f926d0e8e204c5a98e2500aa16bc97883c68197039c6718053048e032c1048e2481972d4c40787ab208a1f5471180a59b9201ba050cf7120623d5a04bc039101e203440887830eb20ef41dd808703a6345203dd2d11db50046050844b07ce004403d8f71012e3a0401a8124812f004403d80a1012e) (q (ReplayFast.packedGroup 6 0x67400b80c522e22bbc3a281c305b208dc126833d252208920e1c1c3274a0e64146429184661e72147c595268e44c2146c38704490026368884d00124cfa13dd32b1ba909a643691671ba906d61d381b510d9003e007825b0eda0342109c27b0f9900e6109803904d2057c7ee41d983b22fd2109d3cb14c600e47608039255a484c2c58e6104263eca01cd10500710a2e0a981bd161d09ee4e2855316b100e6531803881ab200442d8636807309a406a827b1c023a7410f803902be3ae43288b410b16458a13dc0d504d2057c13d817b1f5909ee06a82690ca209b471e917f0ece21544ec8b4084db255c3b3885527722d0206ac26901aa057c9568eb881ab09a47cd815f089a4ab472d803527620352134d105275a298c909858b1cbe3afc7d88213843e23e2015c02b042509561fe92c8805319442ca8028847f0994800420f87fa0f7427485f6840f1d9c3af87b910663ff403241ed87de3a6a032c64504ca117410781ed224227144378b5924e218ec103922100ca0ddc42442298c8a0262106c21b229507ee5ac81b58ee60b7a045c2292536119c7eb407180e23e4c06180711ede191c0458f7b073e0e4c0da851f033a42ec7b080511e2607348fe41b59ef641e412e8c9124f23192061c07101863e4a086c25d01c22622061c08100e23a2c7b78f851b2e0014020844f0c8e02cc11f87670ae21d1c221810d1ef60e7c1c98b5b149e30a406180f50e0a1c6c233895903f632b42e385cf0c26424a086c701021a49b47b0412180760fa447640cd833a147c22189e5018a247c07b8aef036a036c066408b8e02320409086b30115030e3248caf152e241c485820c81170b2c16b86b50742030a038c0710e0e11647b6864904aa06bc0454255888609741218269048a3d7a038c26d0ca615cc002827b0e0e01c413686530ae609540c2828b07263b4c13292f91ba90a2e1cf8caf120e390c8f1933119223194132928684ab111c12a8cc726320e4c294826504923b4a038c07104d909fe38390c680e309fc002865300e109fe329844d0ae603d413f8473101e292c85f8e630e0e09945b78e43168d09fe7428ed504ca2a6c6ea427b84ae3752136c27b0c8e3a041368ed104fe091c0988f5684ff110c29487071891061620181a70492279407b4121814e110c0e48701034e092421281850242188a12bc46700ee1c1c226857304ad09b6383844d0ae6001403b846708e6095e406826d2496202412b85c116c2155c1ef427b8c8e09ec7b4427d84d6092a13dc44d0ae608fa0c6cf7b031a02dc3b387471b91099e3948286841b249c162820d225e1882045c25d04ce390c045427984ba090a045ccaf205a09740458c7684e7038442d426d8c8e4be2134c5291891099e63b880718c9098e32484590e0e0994121c24324d909661388b46826309ac0988f2c84ab331c4038c9e84974be42394243a47218f211fd09708e507ee66d81fb047e1cec3948cd0847f07ec66d8caf0e4232aa112cb13047e20b4112423f96b609e45a341e183c20e8c055809a847b105c8cf422b87f208aa109c017042500fe221803e82ef16ac0bb423985b6270211ac443148508c602b91728367117c0d9422b8cb61ea2114c3ef07b5089e324859c844b09ec59e4217800a3e2a10acfbb0ae63ef2106c3930419084e24b8125824a135a108ca2916ce2da439d8b70804f009c081420d9922320c1958cac84132eb45d587171751080e5d78ba3174908066228c430e5e309a0ffcbb317762ed45dc41fd9206328c664871d194107ee66d903b198a1c8c64f40c3a1b20a6c66780c30e5632ca0fac1f5063e07d4162837920d20d9a0fac36506c60bdc83441ef80c2116c8e2876b019d0786371831883b3162c47c40df8c2e2d0206bc0d701bd075e3dc905483ab0a7c0c78b4f0239074e2c583be839b110c15d86a70df614fa0e4c24924ed0706502818d1e0906c6221862106ea14da0d7cf7913c23db20d6c44727b5064e2de8192833715cc729402d805a172a0ccc1ab0295064e3808b108323110c975418b8b7609149bc41518bfa05420bbc5fb039905d607e818b023905c6387890b0a3a026a0b4c0172251059628d853682c72344304415f879a00120acc1a72711055e3288a0082ab15cc7b941518a46026a0a7c469276504fe234813e829b091496f411b8006046a0a5ce7b12d239c20a3d2a11d3d04fe2bb851912a6110c04d801f888600fc00f4139888a029c09bc51908d2026a021c0430e8504c691c8ab28147086c68b403f8df6028a00fc151215100463258f72800b007c0028e871ed600447138a631f0242fc525880f0ece20cc3dc844f0c9637547c8825d247a0a1a017c18b00dd00160028a63000a4eb4002802f0022387c01f80b30ece215409892130b164d9c3034131a54238b200dc01b122104be00d887e825b006c09f41258036051a090c01b0b45047e00d931c8227006c851410f803624ba081c01b0da9033600d90ea8137006c2194031803600c2017c011003e37cc53180058022007c017809b019a044c712846b1ed200141f083210896047c7ad8233021e00f40818f0c821f08cc7b486510c0211ac46a80b3127a1d9c42a88332676162c087411f9ed219446be8d81089600fc8bf88d5127a1d9c3af88550f72343c99d86cb0b26163c08f821b05161cd495c86f10a1a) (ReplayFast.packedGroup 6 0x1464910823105121c745a541e3889e22c445790911642142c308861d0135060e030908923bd05a6227864b04822d7a09cc1390046015488b844f12b21704993885b1066204c0708eaf15aa3aca09cc0230c96015205fc0bf041e3a52090c02300aa192c04c8f5a81bb494c29b40d9817e2d7c74a40c38132255c74a4091a52e1f540a04023824211ac0618023012204e406c8169088a03740ce911b1062005c57781ab052a387a0b4c46b024201ac0b4405f89523fb402f85c12242442411f40dd8306008c09083a700de38ac288821501b9060e13680c282d3008c7014139824238b4011c0c3089e04841f4803b00462e9c325880f2352231c24d8139088a30cc061846b0046048403583e9174e203c3d58b1d02d249bc052c0a51da505a6061846b00460484035813916aa0fa45d3880d02be2c741d382251d9208ac5398ee6827311ac0358b1d1db9030e09c8df3024211ac048806b0c9604e42278041018602cc3b3883321d2380c66e820681870484235806b018604e6227812108d60fa40118b1d0c96057c07c806b262e198c734412182420012028c19d21760142090c46b027205a420180f7027205a4048926f02420a320b4c139024211ac04881e301ee40c40f5851f033a05a488d8571002e37540c1880f04460c243d5916883d702440f181210c96113c1d38e2300de338466e80671c05078e2338d5b0272111c053808108d6078c28f80cd0136184c2fd85fd098a48ea0f1c091089e04841d381e304ba01bc0f58e2283c704840f18e2a851b387c325844f012649b42e087471722204c978425384ba33fc121855321a509061f092e4844744947024139824237cc048846b01f2048496983e11d3604e210ac5731c5d08161c9828c82430fa40118ba7102620cc325844f024200ec8d4880f074e18043d5926d048106663098c2882af11442268e1082734d9470140dd94fa38b2061d3651c2503067f0933a812f111c053846902a206dc3f0930321ea038a048ce21004701541f483b5012e03040488f7100ca04842388595101a3ff409c8e81018601843a4815700462fc48c4820505e2088c3cf8d7701b9030e1da809107d211ac7b8806508e2203c46381210b2a3dcc03580c2827301541da8097018202447b88065262d030e770926f266e3d9a060c055012e030402a80971ee6113c323931701850306115846b00d6057c7df80c11dd5030e235806b1d4e0304732409780aa00ec1f483b508d6110c09c844f012e3dcc038863f2352048424d858b04a6030c066861b2475030e061846b00aa04e407b83e903320fe40024199837a2c3476881531edd051e1ef85d507b1030e002813908d601541da8f7300e20fa4227863f08e2095c7b740978272015410a846b089e18041f483b5074e06647b980c30c7e11c44068ffd053639c4732806102ae2fc48ef8097040a051a14dc3e90c7e0a6a0ccc46b089e0fa41da81091ee6030c31f8471101a3ff41588ea51cca479c0cc8bf085630fa414dc03b0e95085609c815f00aa0a6c750846b02be113c7b9821527890a6e09c805507d23dcc323921b101e2a9c14d413984da04e474088931da104e60f18004812311ac228844d0121007e28c813908d2007a0b4c4450a3e067488d81690a790a66539806e84db08ac00241eb8a2246b20bdc44308ca14641fc801f20ae01e20a3c45100760fa40ab80230e9204848d482f10d1e088c8bb879f0cba0372060c643089e0fa49548813106643a44068ffd072e01840ab80230e9246240608bf0825b1fec8d540d780ee225c14c80d707b20f7c0f5812c8117071c82790be80ab051c71f808b00aa057c8838e408117051c0af8e411c7e4ab40a3826d02be39040548e3f19d235d4718817b0116391a0bdc1471bee05ec71f426d828e057c7208e3f255a051c70384511bee0b4471841479ed244140a3826d03da057c9508fbe84db057c0f682b11d41051e88281471cca09b49508eee84db057c1368eea828f0b1c1648893028e3a9a164c41302be0aac75042c782be0b1c42c8eea858f057c20988591d410b0e0af8e4c852f0a5c6fc42bfa056033a15dc8a71eb50ad6257843d095a4ea425a41e38886119c05481e2803f15dc4a9801e856715dc92442b1a426162c156d3bf12ad0aae5a0858b054a4e4a00ec5a90b7212bc21f801d2302444a154c15316310a9674585731d1d0a861c081e08537095c75241ed88d603e40f6406588d618fc326806483c30c6437081e08533119c03b84d509a2035a14bc4131c150a5688188d116b10a4e249853685230e4c3838c9c849715cc125428f8e0e09e2146c03d031e407a145c451089a39aa12cca3f04b109362b991bc845f011c147422d846608ba107cee30387099422e822c80cb3dcc01cc06500723e220abc03b130501967ce8f971f36019410781c30ca2113403583a71c2a00ec1f4815708e246a4288880f09363b344638d2c844b38345aa8ee48387083c0328f970ca23e6c03580d903860a2a107c06b1dbe3e6c0358f970ca201941268049088a0a3411280bd082208cc9b98081000a3684148820f110e171c2b886330dce4c82146cf971b4200a47b2424da23a0a2a112c0490faa06f40a98bc280cb3e5c0358f9b1d1e113402080b311aa1d9c3af807b0f7220cc7fe8da11b4a01920e1c06b01b2446c02984452236))))) (q (q (q (ReplayFast.packedGroup 6 0x37e0028fae8103001471b407b800a3d7a039c0051e39019e0028e9680cb0014751405f800a3b6202ac0051c1d00a629e892719790066711926f1c3d00468dc91d8801f26ec2b4400b9eda001600c80110016113c0028121001e42fc525880f157611ca007c011000a002c0908155001e004400283fd0016048432d8f6e8033004400580df00c9004600580ad08d6003c07a801100aa3b54002801904aa09740458ece80470974045400b8052008c002800f00160e3422780111dbe09740334029801e0014893800b071a004476d402380160044014400b9d02192c0078411000a008c5c885c1089e002c040817b054a09ea011c0111cc50066768801180160044064846b001e008c07a82472176111c00280730b622b0c1198019231a482492992fd028e137c27285368047003c0028255002300449b2801108a201541688f5a8023002c235805500be18fc01180710021017e011805f00f60e9c079813902621144129413182623dca09cc4511eae09940338f6481e7002c0078049208a3dbc7b08f7b038e089c7cd407b80aa3d6c7c281311f11017e01184511d163a0413280671d1d002e007846b00be01ac0058edd000a11448938f9904d63e74033c6470495017e02a8f870017003c0058067000a0104235806b00be449c22786430166292c407807b08e5019e005806500be019c06fc1210009019e02a8ed480cb01547b4405f8826002e005802300ca03cc02f8005001e0e342278edb04ba019c8de92f91dbd019e007838d00f5017e0798029001703cc005926f00be1144011806500ce037c0ab91bd074e15c4891884d0c121b9c04980c182a601bc28881fa812711140494067888a114402a8f851b2a364c7bd83a71356221c03386090ae204e202fc0f3001649bc7b3826b00be21349ac8f728053003c002838d1da1002e01180f300ca002c0078055000a0e347688ed51d9e3b6c1d382c10b2a440c24d884d261a01bc2a89178801700a4228802300ca002c06080df243e15cc0af8f6481830e9c2288f570b2a434c06085492725002e22880551ed23d6c15d800b04a5057e14a8549043104e6373813882af01547b48d7d1eea26ac9ac8f88827301bc049c51f012500a601181391ede364c0148f60827301547c240f3804611ac079806b05163a2c7318643054a09f474740f380aa3a1205fc12900dd024e0ce853c812318146b883c08047008c002405f9ffa407444091de80ab298c0074023a24e003e011800f01260b0c011800f0126024402a844f00be393c05f8e0b01be066c0ef40bf8046024c007805f1c9e024402a80f31ca5017e01180550126003c88b8e0b04ca024432881bf00be06ac1f091d0812702fc01180550126057c048800f027233c467a8e0d040e45fc8a68e3522d6386209cc02300aa024c0489107168200cc51240bf82be003c7138093015a07b2049c005001e024401180550ca2024c42c8157279637c405f8b4081bf204c406883301873ff410940bf8b16002612d80090c0d024e1f68b910b82003c048802300aa1944882844f255a024c6fa400f800a003c05f80910272037c155400f801e44140b4818300c205a422781d1220a008c02a815f0122194451f80cf0eda231c0f4821d011e40249a286890185060e0118ed4801f037c0b491050386060c048802300aa1944030844f147e09a40b3854f0a8e003a0e1c169220a008c02a80910ca2026477141838122008c02a86511dea2ca47d4416982be11ac10b910501be05a40118055012203cc7c4416980463e1206fc00504da037a09cc0ad006a02cc05f876710aa02440118ae300a9037e42c80be81b313742fa40bf8122008c02a815f01be3ab405f81d112ae292c4078767106621540af8651089e0ab406c91bb1baa098434480c30c6e1c6c7e740df80460154048813901be399c0b48eaf27ca3aca0b4d25d07c2017a06fc1390046015401a81cb1da9036615689570ece21548dd868910661ee40af865120020a1410e80c3908a171205fc02300aa057c048865101be008c02a80910ca2030c3b38833089e03641f092e5017d03ce227865104ae0932048c0910009037e04c8fa48123037c0488e2c81bf05a404880df03864f2c0118e0b1c6603cc727802300aa192c1328451030503ce011805508d6192c7058265014e110c232851904e2026c07b8b470c222c8206fc09102d2078c235802300aa03cc3258e0304ca09c45a380df1641078e011829683bf008c6ea805482d3077c04880231ca205a422081f103be024471d80230122077c728805507de12ec5c841df82d229ac04880231c49060e12187071ca505a604881ed004601546fc812184e605a2048c0912796060c09080910046015423580f3255a093c138825d1641060e9508090824302449e581ed0123008c090818301223e1c0e1c46b272102460118f870242060c01180550c96008c02a825d089e091c03b8053014e25641fc85c123e64c9c42d87ab0122379401841838046015409c81c31d623bdc12d8182838711ac0118055027203cc1388a3f1162192c0ef81c31cce3abc03081670e0e3aca0e1c64b089e03840e19091101e216c77a84730a8e431a0efc02300aa04e423580f30c96096451f827102420f3423281e31cce01848ef865902ce1dc43dc8d21115e07442d88b431d66077c41c900d0886) (ReplayFast.packedGroup 6 0x480c12c80d1018608f68ae8f6883df0344061915d030e069c0ce8f6903a7030c06880c104ca0c248c9806f0fa63e02099c0530b2a0e9c8be849b0c0e40bc89840c380a604cc06881d3001606bc06141d3a4de01ec3b4800a830b01bc017816e82670344091d10503bd034606780d100a6000413581170c8a3a1c03481670e0e3a3a08bc0011d01034622d80c9241e4abc31f80ef246e1704068815304d64432068c0530192483c0778117099e48dc2e0845f255e015c31f83f307ae15f421b845b0c020a2c2c28123033e09ac12882710bfe18ec36d88610ee6302c609854f01a1041e1d3845b207e0eec2a28802818300047378f090182018402982650c8a059c3838f16818306fc70b915d2326455c18180c08187014c322893901861ed206ec42d0bf617f430791a4810f4c8437a8613046a131442f405384d6014c22e8133010e0374710408780a6021c2be8133020e49b43a3877110da16245978e268267021c09980ed2706041e0998087020e464c7168053010e041c7b892af0c7e497a083cf71020e061409980871cb209940769203159a447457381871fb63d4c8e08f2e830b014c0c291971f7d06167b88087026645740298e6d07ca3e1a099c13300023a32083c265020e014a0b2c655257504ce043938100023a047458e8f04c6014a094c649051d021e04380ce81ef0004030806905dd021e0298087040d03760309014810f03240c2800b0486071c113817a80a707bc043820700a6033e000821480a740c4064805300fa03da029d26f0486091c02987d501e6002c0378dc902521d1c0f58771224e21bc10b408783de033c043857d056902fe2628165098a16ec06e40879ee202fc0438f7c817f49bc0674087817e021c09980ce80a3014422f83f307ad04ce0378d9f00a23e3a05fc25b010e033c7c7822b02663e62043c0cf0876021c07692551efa03b457391572406061c56680bf1e963c8c97f8fc2817f02fc7cc40879c5a021c31f80cf24de3dc47ce826516fe470a043d2a50afa102c0e98f870ede1ff4034845707ca0f548d785c10982021a0e9cafb04ca3dc2043c03b0eda1dbc3c187592182021c0a481d2824f0524260849b024d033e0008e8d00023a0432a826704ca033c206857d0872032414b93d304e221bc3b887b905ea31bc18785b1047a249c49c872918ed0c3e0008e8e85eb00043248e8e84cf000432a92af1d0d033e32a8001019e03241388df704ca15f4700864927020bd46fe8927061d033e2be80cf05e9098626282d0819f0324000845d00c215f40e7826b04e2102c9c086550b12249c06787710ede1ee43fe82611d663ae41f2830726c231aa130c2610c9231dc1338c6e84c33a7c7528ea10e0e0f9463641ef83de01ec9c08f6283df01ec0008e7f1ec64a740f74089829202220f7cf5704c211742be82651eb63d8470f803b10da1db43b7840b0caa16243c187590ffa3d7412f8307235e0f940a485c1098207bc0e9c5010436126c0e985f28637102c4fa42618afa03b413042b5848e0ad2141c283062e15a218cc2650c8a2f3218bc5230db6026a18acf731eca1dd471743118c920c3e3838c768613095c7b44303874e0ea47c042a58cca0a92180d13f00dd0bf631f857b08c215a438291fa85f7444443642b588160ad217cc3930c924cca17ac40b0caa16c411e918485e701ec10b800b2026077a178c26b2216410a032c00100ca21b443782ef8432449c0a3427780c209da176c3f31fd90bae1fb8a21030e1b9c174c0b51fea46ea171c40b05290b6e077841a85b34db4206857d27be478216acf0923663da2168c4370a6d0b260cf857d131900562bc84610a32254c1ff8014807f00fc85442c78c822aca15ac439230a19542d8905c802b4b7402b843708c212bc52b90ff002a040c15a42c38dce24f2160c43725ba43fc31f8922850f1914143870d0c790ac605a82b10ecd06b612481ac857f11a473b42bba4da01ea158c25d0c8a21543dc874720120a14808858b16010ab622c8cfe8557191449542a58cce12e411c429b89660272063c3e5007645e4049849b0dce031a14bc40d20a5032e3f480cb013502ae055851f01350a56077936e851b1edc142428b815631a2061c8170185000e07b8ae680031174135927b0006000415f4289960a2e1c23f8b8c84d309a48984261881e27d201cc63f0c9200e206bc46701ad06ce2308260818711740614051a78e06ca015c90f00a10096012802a83ab00f40ea42318c3208c20d9c445036509f6493870f0dba14da13dc1ab12d2054a139c8550c1509b62bc8b2c84d34f243fa42618af206ec0978b2c84b338947c387751eb5095e7c4864904ca38947c4886d169a49ca12ac21f00f5094e70f82c11c59070624d86e70c8a031a007c00f0ad5001600281c0835f00140d74179800a05e2126c005263d092e00289fa848700147bc4241800a349a11fc0051a5508960028d8a844700146c74219800a37ea10ac0051d11084e0028dec841f00146c84207800a3e520f8c0051d7507b60028fde83d700147c941e9800a39720f1c0051fa5077e0028f828397001473a41c3800a3cc20dfc0051e21066e0028f20830700147e0417b800a3e5a0b4c0051ea1057e0028f5482af00147a44155800a3eaa0a3c0051d6904e60028de0826300147ec4121800a397a079c0051c51)) (q (ReplayFast.packedGroup 6 0x476740798002385203ac0011a7901a60008d3e80ab000402a40498002353a018c0011a75007e0058049009a007c531805f00da02a412e806903c60e9c0358041217e03843b3875f0ec61edc3a3877720220714018807903da29cc0af819100ea06bc12681c30502086c56185b1029203ea03cc05f00da02a4024804d003e01a453181e3217e1d9c3a39011038a00c48a0806b0886084c08f84690a32026c03c82430496041401f407980be298c0f1806b08864eaa034c64904ba007c531805f03be01ac22180e1021a216c0d78ab30e0243fc0f54049803e298c0ef802300f5007e00f8214808f1164094401f80d201ec02f807900d606b4121804901ce011c9a4911b003e066c0ab89d10305011e02f8079038e49b43d68799269206fc023805f00d606b4121829f0146076a00fc06d01520124087801e80f3298c0ef40699d22017a033c215140a06fa02fc00100bd0196223809503c1014e0008e6301da4b5a016c0011dfd00a6847800280230b0c75e4009853a08b2001ced1000301fc0008009005203241714001801201fc0298079005a00a40088003000208fc12080f7043219141328167224200ec0da808f0e0a1b3c3b6876f05661e0c3ac87fd028e0f9412f91af0b860eec1de8135091616444cd400980fe014c03c802d0052004400080c900d203d4032845d0c8a09943b688c7011a1eac881841100ce042c119804d242a072c0a48271001208ec59f858b076e046a034c029002201fc893840d08c2414c31f800104b6448c3da828504363a1c03f805300221184829863f2246213430486e719f21174004858b0a3201a417882fd0b82036203fc003000200a474540798052004400180530002298c03c81f11bfa4a943ba8e9880f3298c014801100a6000400a82190eea4eb4033402d80023a14014c01100a618040168079017201fc8ae8acd005102e603f80b900f200b48ae8acd1c4902e61908079002201f405c915d04ad02e6008826500a6191443687710f7221d40bd407980220994029864508ba00b428c8577000601fc230807910da023c13b8a0f05f61db43b8876f0e0a231c3dc88330ffa15a430484c1050e46bc44a8847244101e603c801100a600b403f8acd04ca19141158e2702fa38ba03cc02d00a601fc56680110c8a11742bb8445017a02e43ba9343220604cc1f0884d033a069c7fe807910de392a05ec02d00a601fc23080110c8a14642bb926f017a21b404782770ede170438287fd05da15a426091af1eed02f6937802d159a388a05cc02d00fe2b3470f802d00a601fc23080110c8a14642bb886d04ee1dbc382822b0ffa15a426091af1eb901fe03f802d0456085a03fc07f04860044029806904ca191422e91c322462c2442683270c1101fe00880530c8a00b42bb8445034e2cb443786e702c500b603f84450022000c029845d0c8a00b48ae857d01723dec0d3926f240638e40998e4e817300b48ae80031f0a00b403f80031c5603b40088053005a01fc0018e2b22ae01bc1d3826508ba2b9c9078f8d1e2600bc7cd935906721bbc4268aab1ffa05ac069407f80220994029800300fe3dec322886d0ee21ee443a80031f3501fe93781a7088a004400180530c8a21b43ba876d01be231c8ae857d1f5206d42858114802300440018f6e805b000c0f54019898240fa008cd750022002c08b8445081600642cc40118172002c016849b00fe00ec1f2801080ff045c222800b08c214642bb849b00a600b403480b9159a029c300826b04d2102c2cc8e3126de18fc7b9806124de059c26e81b3025e0e7c38280bd00fd02e6005823d022d0186141809a805b045c1158f6a8033118408b844526de014c11585190aee176c053860119f206ec9899179001e040c05c87030282134c46c86670d8608e401683050be9000e00c80d10186000c03081090a86014c06481a309661d842be8b7904f60aa40de853b0a161db437388c70c8a09943ba808f036a18342bf827117960af434792b31039018608b80190212030403082d4818300640308091a266077a030c0190966065c0018061074e0c02001c0910006002a048c0910006006422d8053087646cc0d187610afa12cc9018e1d1c7e0e9c89f917d238e18fc9574091819e000c00c8761000246cc0848543019206f40a58e9f0a220e9c16f877304d642da001c019000202448d9800314c60862001c4b72366032480180028123024400c827b00a600041328b590ee220cc1638e8e8123006406480910006006413d801921a2150c06481bd00a61804064865704e20c62048c09102a603041d3801916f2142c0fd40c18032068c9018e2481231d8400c40299eea49bc12c4019818207440228053074e030c068845b0afa00647b986410052054c037818502de29cc7b38187109a1fb493782e1012100a600c8f730e0e030c2be80c103a20114068843b0a8606748ab851f00a245e471091c71ed6126c1f28107081600a200cc05303a20e9c06180d108b6191413280c70e0e2acc13b885b118e200488193590a2201bc8ab8018818f07441d380c301a2030422d81d31efe031c0a98184818f014c32280c30afa0744068915700a238bc0638f9083a7014c93781a724060c520e8c1d1018603448ae8f5b24de0c247b4920322ae061c0e941d1818603448ae81d101860344029860103de) (q (ReplayFast.packedGroup 6 0x11c02f857d012d0006000805f002a031a000c0df000203ec06c805f0af211842068009230a03d2004c04500be10dc85f87630eee1d9c42a875f224e023423082970c7e103403a85790a32150c05d8607265a182468783b70b1616442c6807f0dce1b2c07f823305a209b406480f1030e018408e84df0011000602f8047000203d206cc05f01b24e0407a40d98816000414a40d58a3e0b2450c40d397062dd41448b8b073e0d4c38b8b8881a330a43148c0e80e3064c03840cf8e0e30ba066c0a908c6026a062c57d04c1030612e80e1051902f6118819881774d7c49e40b988164dba05ac6690525029e3b38833218d029622a83e501c204b2051d303070a0a9a049c43919a6121c02380ee80b702e407980cf08c6016c0499184803b12bc00e83c2812715f4079405b9c5a03cc02d80a326d2033a02dc0f3019e118c0548cdd19c202ec0748e211be610dc28c857900b6389402090bf0ece1d8c42a8777014e38b4322893d2206402437386890b1a33e4136849b030e38bc03093590dd21304711819f034a01bc70b80fd023a046417382a30f7a219428983aa80b703cc067857908c6016c94f8e2c80b703cc06780bb01d237cc21b8e210c8a016c0dd826d097a1b9c0498e1680b703cc0678e210c8a03a46f9810d04ba061c1749049016a387c3b3805b014a1d1c7118327228102ee07980bb1be64dbc1f0936b0c7e10dc2bc8519017a061c0608e2500820314716934f084d031607980bb1be64dbc1f0936b0af214640678437020a183c21340c1a7aa03ca05ec0f326de15e428c80cf086e118c0dd826d10d606e483184da817703cc067843b017603144188fc91c4a04149b581bb0c7e184424d82528177061c07980cf017601bc05e81ab034e388c18681a31c2e03f40b6878b0e8e450471040bd81e6033c23180e313da09bc1c49262817710ec23181b726061f8415080e28173102c07940a7a70203ca03cd061037201e2051ce2f014e38947108e2b08b21c1c0798645254a028a053c0f3019e38840748df30c8a38ac22c90bf0ece20cc13f8e2e814709e470f404980ae012404cc4370b3101266ba8057257a012416682cf04ea03dc33b871300ae1c1c32481e518ed025e077831a812700f449e4043801600ae023801f005601bc00b8dc9203a1ed419081a32176010c9a480f28087097403281af0501007e0df802b00de005c18680fd008e007c85d818716ba029c0058dc90f5e1e240b98511027e07aa00fc02b204e005c0df81df00de01ec01783a7008a4dfc14f80430f5a1ddc3cc8175000e126c00f80f2811f002c03d82ad03d5019612a800a8057005c1909027019a0194015861b00ab01c40bd402b808e005c19080cd00ca00ac0ce90bb0a3e0734963902703be494402a809280cb011c89c851f033a11a404b81b7029e02ec0c0838100c9015619084eb09da13640d7839f23e601541c28c15265d015602a808f18fa321c6448c850e2e4d8a047c335193632d49b1870702750156101820926c5005e8138016806711a40a84017802e17f433986650cee19d43368047088e029c28e86f50226118c121824902b22e6493781a703924de4019853f0c7e126c005858b008e118c0ef846700aa023c1f2809902a9023e0ef83bf0fee1d741794053813201ca00bc047088e029c04782430492243c5cc840324de069c38080170146108c21292fd00a607d2051c08f048609245cc8013002e011c2238701034e49bc640890f014602ac9289171062617ec1218701017a0d9c35380b9057102f61d080b985961312051c2430e02028c90880b906ca0d8c35382f7057102e691f831f07060392051c2430e0207d2047d16f008d01e61c480e280a7026c06d817e808f028c03f808f0006017c03c8053008e087c01d926d0f5a1e648af86550b164bca03cc0530006023c0518079018609c412e80df00fe087c14f8bd1244e300a051c0530146017a047c05301aa033a023c0b90006017c94e938101a2011c04740b98006014c02f843b014e09c40e78a3f0caa16c49c0905f011e05c418880c0814719542d8905f257501e694b805380be01e40568655081e014a03cc003014609240e380b901a6089c03c40b98146026432480c88147091c03f40518002017a023c04701810006000915d018d000600180a3007615f4028926f018600049ac80c88003030c426885110ae40743bb87bb2022450400081011b6e00348bc80df06460c945ea405180a201fa051c0ed019d014602880ed22ba02e411480bc80a30e9c07680a3257618fc067800315b64cb4046884d0456014414c8094814703b4067845f08c215f400183a70c8a08bc9a1932d09360f944269179014629cc06c40ed94c6017c90181a70186017c90180ed04161124566819d030e464c03783032696025206acff300bd020622c870701a9015602a846903d249bc0818080821f12bc4a7410b9ab604e2083c4b7003d041605481368207011c09040af864205a40bc80ae814b02d43b387470476071442a8607245a162c10640018002029207dc0011cc503de0008d4a81eb000476e40df80023b0a06cc0011d95034e0008e0881a3000477140cf8002380a064c0011dbd031e0008ed48187000476940c180023be205ec0011c1502e60008ee88147000477d409580023b6a047c0011de902360008ed680ff) (ReplayFast.packedGroup 6 0x16e03581de809b013403a809f0136016a03ec07d02c1017603e805c814301f407c406d80fa08da02dc06d00b5027e119805a813b101c02d409b881e016a027c04f00b501d603a805a809b013402d40978c8a02ea049c443017d000e216800280a700ac02940878886021a004c00900d5007621f801c812301240624089883a0372007c04b001d011e02380c8805b10dc016403984ba00e2042c32705c9019e0158066800b00ac0024081808a4aea03cc649001501b6036809e80e7012c06940658096254a031c02b0385017e01581be80b300ac039405180a2018c7844051801601640228f7300be3d9c0288e8103ee05947b84063801600441fa80ad0b8201140b2876100c5017e005804502ca004400583f5015a170402f806380de3dc401c83a71ee619040318f6f0a220202031c00b001200e202fc00b00220fd405685c7033e002c1f980951aea10dc2be89b680b30044907800a808f034c03c4011801602e40088f6b1e12002c01c80511d022a9c005803907ca018c0238f6f08a600ec3ab87fb010a02241e9404780160144740843700b200e2008c00b007200447b583e500c610dc02380511d023dbc02cc5790a322b7c02c87fb21c202d202cc00b007201569c08008802300447b540478172002a008cf73008e002c01c803b008a4aec0b2863f001615f421b80391d023dc40fb8f6700aa0044037405583124bbc98340478052002a01ccf69002a002a01bc04502c900ae01b802b042d00de01c81df00d600dc0218046806f024c013803903be01ac01b805b093a175c02a404787f2017a01cc039006e011c01580d707de016405680a90b9244048998bf500b603e42e885cd014a2c7c5b1815d01062c0a01cc0390015017e03e80f9012d00e601c863f21ba009c02a403980d6077c1f7809b09a200e2015c02b03be017c10a809100b6027403d806503b10276015916b03bd0246015810703bd017e048802b801601ac02f802b0429017e02f805b07ca01ac22a82230016089484592bf12ae05148e5807b0b161a3c3b3875f0ec6086c110821d0e8e1fe43ac814d261e0c1c12f824322820c2c24581350b8607e202fc00b013a017c10a90bf0ece1d1c05082ba8003028c000407980f2000206bc10b000103560d08000819b033400040bd820a0002001c003017900ce00180330001034e0018316810f000c04340cb8002000c06b40c9800605c2050c0a10001031e15380008187000c11a401b8006006a05cd369000102de6698000816b456c00040ad97220002054caff000102965518000813b2a04000409ba3e6000204bce9b000101ae0358000812b356c000409392b20002046d2f5000101fe8d8800080ef000c04d407581d60002036c06d000101a60db800080c306e4000405f81ce0002028c0e90001012e2348000808f119c000404588c6000201bc077000100560008ad100b6005402380e9236639bc01b8e8f1d0201142c592a50b5e39fc746821f10b9011e000840125c5005600a877d006a01142c580470c7e012c8a98f708097000421a92a5008e18fc3be91b307fe00d4231804b1e2a3e647b180d5095e087c0378a05078a1b0405b801303561d9c0eb80e48097011c31f80450b164552023c00107fe4f0a017c031008e0e3c017404797b22f743968bda808b0ffc25787b2806307f4018872d0e421cec65a403180621ca439a8cd4806332c438d8cb2805f00bc0f38c3501062dda017cc310106034a016c0010006118c2bc851900c1009e88b800080330afc00040098002000c21b857908d21464004908f00b600ec01480270032126c67c81bb0dce061c03084c1005a3dcc74093531ee100b6000908f00b644ac0168e8d014a3e3a016c0010376061c67c86e7211e016c01d912b086e102c2cc82c10c7e213449587f923ee3a1a013c4b3004d00a68b780008033000489580290002000c01d912b08d200b4743806307ca115400c8060805b000401d806f12ae1d8c8e5877707c20f946698f0f270a18fc07e80c101060462014ce811ed63c245028b44804f33e404e81bb0dce3a0c7be8f67030e010415540098006000421b806f08d20c8418680cb004a0024084802f004209440d48b968043008400040258002423c02d4009800215e421b851900120f841f291b101d200940138e871ed60bac7874027a2560002012c00122563e3a004c30d064200040048251004303a405c400988163072001c0a90003002402f840b004e00840018009015a017c2be800105b60baa010c60100be102c00084b30afa10dc025815b23c200a47fc86c3005a008411985eb255e4dec01281a5216204aa010c15b00961e9486687ff0f3a00840d281250a3602d2016c00100be1464175402780be102c00084b30afa10dc024803108c24e0406c829b21fe00b40ad8027054a1c0a018c00100be46cc01880c700be000416c80f502ca195403a403180be15f420580f50caa024a004c0fb008e0112000c00100be10dc03480310afa4a948ae84af07fe01fc07d91e50b164a642d985a501ea2a1c8bf853704e61d9a000c0c700060024000805101ea0254064808d154e216a046c64516150146004804581f6014407a40098012000402f8655008a4e0c03ac05f084a108c02380fb0006025423a81b101921c0449380c3073e0be2022c16500bd00a6014805e8013)))) (q (q (ReplayFast.packedGroup 5 0x3244d1813d060e14ac0ff8130803b001c020803f0a3a108c00b80570112030c0438092800f4a84019801f0016003c01f851f001a090c002801d03be001c03d401d8066007c75587670f72007400b400d8016003c01f851b0a3a005c02b80890c7e062c02980410e0214ec24d8b2b001e00fc0ef851f0066007c502800b006a005c31f80b10ade1d9c3b187470eee010c08c800d2021010e005808301810106019801f001e00ac01f851f0a36147400b8057011200dc0c392a103be02c43b187590082062c050805d01960bca020c033007e00ac966401d801618fc02c92670726018a007c02b007e147c28d851d0a16005c02b80890066003c0d4818b0082077c04e801c808300dc1d3808e801f003c019801f00be00dc0f5851f00de2cac0ef83a70329003e01b800e807f005c02b8089006e110c066803f008214f4007c927001d0106019801f095e110c06681df00ee00dc0f580170892002c31f818701621d9c419827f02f500fe01b84430a6e09f4007c701002e186c0bd800f035e0e7c0674037802e015c22180bd0a3215dc0328088806700dc021401f802e195410a4017806e05ec005864904ba005c00f87010886091403880d1181e00cc1c7906f188d005e03d801f001609746c6820f0642005c10a87012092022c03381df080a0642011c01500323a12003c18f1d561d8c3bb87590ece1e6c14f821f000e07740ea83b724c9003e2218d8d041e07ac05e8519001e133401f401f806e090c015801f001605ec10a805f0c9209741024003801215f421b8049008a365c7b7804d1f32000c0378055019a147428d80410316008c7b04041808a10dc2be804d1f32000c0378f6f0082063202acf6f008210b421387010319000e7b78d970a3e02ac9c584271ef63e6c1cf86490726000a026cf6f1b2e15f421b80410092011432293431ec22a4c026858b12ae472c49e80970ebe126c373842d0a16343c7c683f503e602b405b8a870ba63e6c06486a900620abc1cf403b886e42fc3af857d00820e9c04b845921f9006600c80371d190066040843700a2191402a80091d163a1c22983e500760e9c05c847d08fe01a400c806f033e3af40e0917c80d30f9401d83a70a2229cc89a87550fda1fec12f83bb0afa049c98740559a0e00247458d0b074e01441fa80ad08b209742e080371d1a19149748f291f8a216c430850f0a1a231c3d587bb0c1240248a08db70b2216343ed808480333a0c7458045086e0324747839f0521002602a80190af64e0400480c701321494034804508ee006c1c2931b011901fe39a810c80fb0b74165807d028500a6014806b024501d603a809b00fd) (ReplayFast.packedGroup 4 0x5429b84dd0b0a17d4036808d0026061c0138011004600241588f86801f006400084370102002c28c804b00360dfc0168027001a15dc00b853709ba18fc00380110402008c03f800e803300042bb80810a3210dc00b853d030e002c016853709ba137c31f80070816498c0188061228e0e8417f802e802f1b9c007c001010218fc003800d002a00140118111001224f47c34001801a15dc28c804b0016001c002802b00f2195c050805b00022d9421e84af131a06a402390ff06a62dbc3948b5a801b0014882802100b5002e005801502f5002e0028f8900520014035800700a2002400c90bf0ece20cc7ce8f9b010218fc005845907ca3e446e380d4801700ec0014007800a00a4012821500be00f405980050052009410a805f007a01ac0ef804f087a081c0058767013a0f1c4a3858b1a4601ea002c0170c7e00cc00f8037000a15f400592a103be05ec0f584590e0e029c85f4005888600140038075041d001e00286b50d660b5c1658033002e0e84003800d04221954109400d88fa0282003c005012a1acc338803700fa12cc09e4005802e195401f851f0066007c0078035001a090c9508005007202ba002c007003a05dc2e08033003e003c01f851f001a090c0028eab0ebe1fe4020851b0846005c02b8089006e110c0f985d50ba6)) (q (ReplayFast.packedGroup 2 0x4e004800d001e42fc3b388331616002a008c001001600148dd8b0b1f31003e00a80051f0e003400a80010016001c4ab8767106609741638f84801b00140148023000d002631f8080800315dc28c8001086e005c29e800d0172001400782b70096006400d82c505a6001c066806500e602442c1840b005a) (q (ReplayFast.packedGroup 1 0x4002800b0cae01e4014810f049e028459840018012003400790bf0ece215441980110002002c003801300060f9412e810d1f1a1c7406a85c10c71) (ReplayFast.packedGroup 0 0x380510002001421e8002800b001402d4003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32892 : (runProg 6 (evenMask 217) (s32892,get4 s32892 0) p32892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h80 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,Z4434,Z935,Z935⟩,⟨(R u116 Z1856 116),Z5416,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2753,(R Z6730 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z150,Z3868,Z150,Z150⟩,⟨(R (R Z1222 u8 8) u22 22),Z4598,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2058,Z5601,Z2058,Z2058⟩,⟨(R u57 Z2947 57),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1426 91),(R Z4737 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),Z6018,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 Z3204 110),(R (R Z7173 u16 16) u80 80),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z668,Z4268,Z668,Z668⟩,⟨(R u91 Z1590 91),Z5003,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R (R Z6311 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3436,(R (R Z7444 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z4486,Z1006,Z1006⟩,⟨(R u101 Z1894 101),(R Z5451 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2800,Z2800⟩⟩,⟨⟨Z191,(R Z3982 u8 8),Z191,Z191⟩,⟨Z1328,Z4636,Z1328,Z1328⟩,⟨(R (R Z2138 u44 44) u46 46),Z5735,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),(R Z6973 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z501,Z4148,Z501,Z501⟩,⟨Z1500,(R (R Z4799 u8 8) u22 22),Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z6064,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3270,(R Z7230 u88 88),Z3270,Z3270⟩⟩,⟨⟨Z714,Z4308,Z714,Z714⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5116,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2567 u52 52),(R (R (R Z6345 u16 16) u80 80) u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3509,(R Z7503 u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4524,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1938 101),(R Z5485 u22 22),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u55 Z2861 55),(R Z6820 u88 88),(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z295,(R Z4012 u8 8),Z295,Z295⟩,⟨(R u27 Z1377 27),Z4668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z5785,Z2170,Z2170⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7035 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1531,(R Z4818 u8 8),Z1531,Z1531⟩,⟨(R u110 Z2381 110),Z6114,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3319,(R (R Z7304 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z774 u80 80),(R Z4346 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1737 u38 38),(R Z5213 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R Z6454 u88 88),Z2594,Z2594⟩,⟨Z3568,(R Z7662 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u55 Z1155 55),Z4560,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1986 101),Z5532,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2929 57),(R Z6882 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z349,(R Z4046 u8 8),Z349,Z349⟩,⟨Z1394,Z4704,Z1394,Z1394⟩,⟨(R u108 Z2254 108),(R (R Z5971 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3149 121),(R Z7083 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4226,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1549,(R Z4858 u8 8),Z1549,Z1549⟩,⟨Z2420,(R (R Z6234 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3373,(R (R Z7406 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z908 u22 22),Z4394,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1818,Z5327,Z1818,Z1818⟩,⟨(R u116 Z2686 116),Z6572,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z4448,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1860 116),(R Z5422 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z6737,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z165,Z3876,Z165,Z165⟩,⟨(R Z1226 u8 8),Z4608,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2063,Z5607,Z2063,Z2063⟩,⟨(R u57 Z2951 57),(R (R Z6938 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨Z1447,(R Z4757 u8 8),Z1447,Z1447⟩,⟨(R u108 Z2275 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u55 Z3220 55),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u55 Z3220 55),(R u55 Z3220 55)⟩⟩,⟨⟨Z676,Z4278,Z676,Z676⟩,⟨(R u91 Z1597 91),Z5040,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R (R Z6315 u16 16) u80 80),Z2537,Z2537⟩,⟨Z3446,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z4498,Z1018,Z1018⟩,⟨(R u101 Z1898 101),(R Z5460 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,(R (R Z6785 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3988 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1344,Z4644,Z1344,Z1344⟩,⟨(R (R Z2143 u44 44) u46 46),Z5746,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z2998,Z6982,Z2998,Z2998⟩⟩,⟨⟨Z508,Z4156,Z508,Z508⟩,⟨Z1506,(R (R Z4804 u8 8) u22 22),Z1506,Z1506⟩,⟨(R u110 Z2359 110),Z6070,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3274,Z7243,Z3274,Z3274⟩⟩,⟨⟨(R Z718 u80 80),(R Z4316 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5145,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2573,(R Z6354 u88 88),Z2573,Z2573⟩,⟨Z3517,Z7526,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,Z4532,Z1141,Z1141⟩,⟨Z1958,(R Z5505 u22 22),Z1958,Z1958⟩,⟨(R u55 Z2868 55),Z6829,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z300,(R Z4022 u8 8),Z300,Z300⟩,⟨(R u91 Z1381 91),Z4678,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z5850,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3106 57),Z7054,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨Z1537,(R Z4823 u8 8),Z1537,Z1537⟩,⟨Z2386,Z6134,Z2386,Z2386⟩,⟨Z3327,(R Z7335 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4358 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1762,(R Z5221 u22 22),Z1762,Z1762⟩,⟨(R u116 Z2630 116),(R Z6464 u88 88),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3574,Z7697,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z4572,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),Z5544,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z383,(R Z4062 u22 22),Z383,Z383⟩,⟨(R u27 Z1398 27),Z4712,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R Z5984 u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3160,(R Z7108 u88 88),Z3160,Z3160⟩⟩,⟨⟨Z628,Z4238,Z628,Z628⟩,⟨(R u27 Z1554 27),(R Z4888 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R Z6246 u88 88),Z2429,Z2429⟩,⟨Z3380,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z918,Z4404,Z918,Z918⟩,⟨Z1831,Z5338,Z1831,Z1831⟩,⟨(R u116 Z2690 116),Z6618,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3691,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5428 u22 22),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2783,Z6743,Z2783,Z2783⟩⟩,⟨⟨Z175,Z3880,Z175,Z175⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4616,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2086,Z5659,Z2086,Z2086⟩,⟨(R u57 Z2955 57),(R Z6947 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,⟨Z1470,(R (R Z4784 u8 8) u22 22),Z1470,Z1470⟩,⟨(R u37 Z2291 37),Z6046,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7194 u16 16) u80 80),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4286,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1608,Z5077,Z1608,Z1608⟩,⟨Z2558,(R (R Z6320 u16 16) u80 80),Z2558,Z2558⟩,⟨Z3460,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1030 116),Z4508,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1903 101),(R Z5466 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u55 Z2815 55),(R Z6794 u88 88),(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3995 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1352,Z4652,Z1352,Z1352⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5750,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6998,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,⟨Z1513,(R (R Z4809 u8 8) u22 22),Z1513,Z1513⟩,⟨(R u110 Z2368 110),Z6090,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3278,(R Z7271 u128 128),Z3278,Z3278⟩⟩,⟨⟨(R Z749 u16 16),(R Z4326 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5156,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2580 116),Z6366,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3524,(R Z7545 u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4540,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1962 37),Z5509,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2875,Z6845,Z2875,Z2875⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4030 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z4686,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),Z5870,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4204,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1541,(R Z4834 u8 8),Z1541,Z1541⟩,⟨Z2394,(R (R Z6174 u16 16) u80 80),Z2394,Z2394⟩,⟨Z3339,Z7354,Z3339,Z3339⟩⟩,⟨⟨Z883,(R Z4366 u22 22),Z883,Z883⟩,⟨Z1786,(R Z5313 u22 22),Z1786,Z1786⟩,⟨(R u116 Z2677 116),Z6495,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3579,Z7745,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z4580,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5569,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2937 121),(R Z6905 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z401 u80 80),Z4078,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 Z1402 27),Z4720,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),Z5993,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3181 u46 46),Z7118,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z642 u5 5),Z4248,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R Z4902 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,(R (R Z6295 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3388,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z924,Z4414,Z924,Z924⟩,⟨Z1848,Z5350,Z1848,Z1848⟩,⟨(R u116 Z2694 116),Z6713,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z5439 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2793,Z6755,Z2793,Z2793⟩⟩,⟨⟨Z186,(R Z3974 u8 8),Z186,Z186⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4624,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z5691,Z2112,Z2112⟩,⟨(R u121 Z2975 121),Z6954,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,⟨(R Z1495 u85 85),(R Z4788 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6054 u88 88),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3266,Z7204,Z3266,Z3266⟩⟩,⟨⟨(R u110 Z704 110),Z4300,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5091 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2562 u52 52),(R (R Z6337 u16 16) u80 80),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3491,(R (R Z7480 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4516,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1934 101),(R Z5473 u22 22),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z6801,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨Z284,(R Z4004 u8 8),Z284,Z284⟩,⟨Z1357,Z4660,Z1357,Z1357⟩,⟨(R u108 Z2159 108),Z5764,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7008 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4174,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1524 u22 22),(R Z4813 u8 8),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 Z2377 110),Z6106,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3282,(R (R Z7297 u16 16) u80 80),Z3282,Z3282⟩⟩,⟨⟨Z770,(R Z4336 u22 22),Z770,Z770⟩,⟨Z1728,Z5190,Z1728,Z1728⟩,⟨Z2584,Z6390,Z2584,Z2584⟩,⟨Z3550,(R Z7647 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1150 21),Z4548,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5519,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u57 Z2916 57),Z6853,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R Z4038 u8 8),Z334,Z334⟩,⟨(R u91 Z1390 91),Z4696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2250 108),Z5958,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3138 121),(R (R Z7074 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4218,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1545,(R Z4852 u8 8),Z1545,Z1545⟩,⟨Z2414,Z6196,Z2414,Z2414⟩,⟨Z3353,(R (R Z7400 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z898,Z4378,Z898,Z898⟩,⟨Z1813,(R Z5320 u22 22),Z1813,Z1813⟩,⟨(R u116 Z2682 116),Z6536,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3595,(R Z7775 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z4588,Z1206,Z1206⟩,⟨Z2054,Z5584,Z2054,Z2054⟩,⟨(R u121 Z2943 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4094,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1422 91),Z4728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),Z5997,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u110 Z3194 110),(R Z7136 u128 128),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z647,(R Z4256 u22 22),Z647,Z647⟩,⟨(R u91 Z1580 91),Z4968,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u110 Z2463 110),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3417,(R (R Z7436 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z931,Z4424,Z931,Z931⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5371,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2699 116),Z6721,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z936,Z4436,Z936,Z936⟩,⟨Z1857,(R Z5418 u22 22),Z1857,Z1857⟩,⟨Z2764,(R (R Z6733 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z161,Z3873,Z161,Z161⟩,⟨(R Z1223 u22 22),Z4600,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2059,Z5604,Z2059,Z2059⟩,⟨(R u57 Z2948 57),(R (R Z6935 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),(R Z4747 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R Z6026 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3206 u128 128),Z7178,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z669,Z4270,Z669,Z669⟩,⟨(R u91 Z1591 91),Z5005,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),(R (R Z6312 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3437,(R (R Z7445 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u52 52),Z4488,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1895 101),(R Z5452 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R (R Z6782 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z192,(R Z3984 u8 8),Z192,Z192⟩,⟨Z1329,Z4638,Z1329,Z1329⟩,⟨(R (R Z2139 u44 44) u46 46),Z5736,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),(R Z6974 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,⟨Z1501,(R (R Z4800 u8 8) u22 22),Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z6066,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3271,(R Z7235 u88 88),Z3271,Z3271⟩⟩,⟨⟨(R u110 Z715 110),Z4310,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5117,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2568 116),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3512,Z7512,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,Z4526,Z1138,Z1138⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5491 u22 22),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u55 Z2862 55),(R Z6821 u88 88),(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z296,(R Z4014 u8 8),Z296,Z296⟩,⟨(R u91 Z1378 91),Z4670,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2188,Z5788,Z2188,Z2188⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7038 u16 16) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4186,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1533,(R Z4820 u8 8),Z1533,Z1533⟩,⟨Z2382,(R Z6122 u88 88),Z2382,Z2382⟩,⟨Z3321,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z775 u80 80),(R Z4348 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1759,(R Z5218 u22 22),Z1759,Z1759⟩,⟨(R u55 Z2606 55),(R Z6456 u88 88),(R u55 Z2606 55),(R u55 Z2606 55)⟩,⟨Z3569,(R Z7679 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u55 Z1157 55),Z4562,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1988 101),Z5537,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2930 121),(R (R Z6886 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z350,(R Z4048 u8 8),Z350,Z350⟩,⟨(R u27 Z1395 27),Z4706,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2255 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3150 121),Z7085,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1550,(R Z4864 u8 8),Z1550,Z1550⟩,⟨Z2424,(R (R Z6235 u16 16) u80 80),Z2424,Z2424⟩,⟨Z3375,(R (R Z7408 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z909 u22 22),Z4396,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1819,Z5329,Z1819,Z1819⟩,⟨(R u116 Z2687 116),Z6590,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),Z4454,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5424 u22 22),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z6738,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R Z166 u8 8),Z3877,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4610,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u57 Z2067 57),Z5616,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z462,Z4118,Z462,Z462⟩,⟨(R u21 Z1449 21),(R (R Z4769 u8 8) u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2276,(R (R Z6043 u16 16) u80 80),Z2276,Z2276⟩,⟨Z3221,(R (R Z7191 u16 16) u80 80),Z3221,Z3221⟩⟩,⟨⟨Z677,Z4280,Z677,Z677⟩,⟨(R u91 Z1598 91),Z5041,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R (R Z6317 u16 16) u80 80),Z2541,Z2541⟩,⟨Z3447,(R (R Z7453 u16 16) u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1019 116),Z4500,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1899 101),(R Z5461 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,(R (R Z6788 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3990 u8 8) u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1345,Z4646,Z1345,Z1345⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5747,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6983,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z509,Z4158,Z509,Z509⟩,⟨Z1507,(R (R Z4805 u8 8) u22 22),Z1507,Z1507⟩,⟨(R u110 Z2361 110),Z6071,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3275,Z7248,Z3275,Z3275⟩⟩,⟨⟨Z724,(R Z4318 u22 22),Z724,Z724⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5146,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2574,Z6358,Z2574,Z2574⟩,⟨Z3519,Z7531,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4534,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),(R Z5506 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2869 55),Z6830,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z320,(R Z4024 u8 8),Z320,Z320⟩,⟨(R u91 Z1382 91),Z4680,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z5851,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3111 57),Z7059,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4196 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1538,(R Z4824 u8 8),Z1538,Z1538⟩,⟨Z2388,Z6150,Z2388,Z2388⟩,⟨Z3331,(R Z7340 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z859 65),(R Z4360 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1763,Z5226,Z1763,Z1763⟩,⟨(R Z2646 u119 119),(R Z6474 u88 88),(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3575,Z7702,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3840,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4574,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2011,Z5547,Z2011,Z2011⟩,⟨(R u121 Z2934 121),Z6896,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z386,(R Z4064 u22 22),Z386,Z386⟩,⟨(R u27 Z1399 27),Z4714,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),Z5986,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3167,(R Z7109 u88 88),Z3167,Z3167⟩⟩,⟨⟨Z634,Z4240,Z634,Z634⟩,⟨(R u27 Z1558 27),(R Z4889 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,Z6254,Z2430,Z2430⟩,⟨Z3382,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z920,Z4408,Z920,Z920⟩,⟨(R (R Z1843 u44 44) u52 52),Z5339,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2691 116),Z6620,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4464,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z5430 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z6745,Z2788,Z2788⟩⟩,⟨⟨Z181,Z3881,Z181,Z181⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4618,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5660,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),Z6948,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,⟨Z1476,(R Z4785 u8 8),Z1476,Z1476⟩,⟨(R u37 Z2294 37),Z6047,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3260 u128 128),(R (R Z7197 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4288,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1621,(R Z5088 u22 22),Z1621,Z1621⟩,⟨Z2559,(R (R Z6329 u16 16) u80 80),Z2559,Z2559⟩,⟨Z3463,(R (R Z7463 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u116 Z1031 116),Z4510,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1904 101),(R Z5469 u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u55 Z2823 55),Z6796,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z3996 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1354,Z4654,Z1354,Z1354⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5751,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7000 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4166,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1516,(R (R Z4810 u8 8) u22 22),Z1516,Z1516⟩,⟨(R u110 Z2371 110),Z6091,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3279,(R (R Z7293 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨Z761,(R Z4328 u22 22),Z761,Z761⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5175,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2581 116),Z6368,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3525,(R Z7565 u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u85 85),Z4542,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1969 37),Z5510,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2879,(R Z6847 u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z326 u5 5),(R Z4032 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1387 91),Z4688,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z5871,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R (R Z7071 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4210,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1542,(R Z4836 u8 8),Z1542,Z1542⟩,⟨Z2398,(R (R Z6176 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨Z887,(R Z4368 u22 22),Z887,Z887⟩,⟨Z1787,(R Z5315 u22 22),Z1787,Z1787⟩,⟨(R u116 Z2678 116),Z6498,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3589,(R Z7747 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z4582,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5578,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z6907,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z402 u88 88),Z4080,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1403 27),Z4722,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z5994,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3183 u46 46),Z7128,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z643 u5 5),Z4250,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),Z4910,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2443,Z2443⟩,⟨Z3390,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z927,Z4416,Z927,Z927⟩,⟨(R u108 Z1849 108),Z5352,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2696 116),(R (R Z6716 u16 16) u80 80),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨(R u101 Z1891 101),(R Z5443 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,(R (R Z6764 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z188,(R Z3976 u8 8),Z188,Z188⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4626,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z5715,Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z6956,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z483,Z4140,Z483,Z483⟩,⟨Z1496,(R Z4789 u8 8),Z1496,Z1496⟩,⟨(R u110 (R u101 Z2307 101) 110),(R Z6055 u88 88),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3267,Z7205,Z3267,Z3267⟩⟩,⟨⟨Z705,Z4302,Z705,Z705⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5099 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2563 u52 52),(R (R Z6338 u16 16) u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3495,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4518,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1935 101),(R Z5478 u22 22),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6803,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z285,(R Z4006 u8 8),Z285,Z285⟩,⟨Z1358,Z4662,Z1358,Z1358⟩,⟨(R u110 Z2160 110),Z5767,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨Z3052,Z7011,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),Z4176,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,(R Z4814 u8 8),Z1527,Z1527⟩,⟨(R u110 Z2378 110),(R (R Z6110 u16 16) u80 80),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3283,(R (R Z7298 u16 16) u80 80),Z3283,Z3283⟩⟩,⟨⟨(R Z771 u80 80),(R Z4338 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1734 u38 38),Z5191,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2585,(R Z6398 u128 128),Z2585,Z2585⟩,⟨Z3551,(R Z7652 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1151 21),Z4550,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1973 37),Z5521,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2917 57),(R Z6855 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z335,(R Z4040 u8 8),Z335,Z335⟩,⟨(R u91 Z1391 91),Z4698,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2251 108),Z5962,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3142 121),(R (R Z7077 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4220,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1546,(R Z4855 u8 8),Z1546,Z1546⟩,⟨Z2415,Z6200,Z2415,Z2415⟩,⟨Z3357,(R (R Z7401 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z904 u22 22),Z4380,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1814,(R Z5324 u22 22),Z1814,Z1814⟩,⟨(R u116 Z2683 116),Z6538,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3596,Z7788,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1208,Z4592,Z1208,Z1208⟩,⟨Z2055,Z5591,Z2055,Z2055⟩,⟨(R u121 Z2944 121),(R Z6920 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,⟨(R u91 Z1423 91),Z4730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),Z5998,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u110 Z3201 110),Z7140,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z648,Z4260,Z648,Z648⟩,⟨(R u91 Z1584 91),Z4972,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2466 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3432,(R (R Z7439 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z932,Z4426,Z932,Z932⟩,⟨(R u108 Z1853 108),Z5372,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2732 101),Z6723,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),Z4442,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5420 u22 22),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2774 u38 38) u53 53),Z6734,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨(R Z163 u8 8),Z3874,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4604,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2060,Z5605,Z2060,Z2060⟩,⟨(R u57 Z2949 57),(R (R Z6936 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),(R Z4748 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z6030,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3211,Z7180,Z3211,Z3211⟩⟩,⟨⟨Z670,Z4272,Z670,Z670⟩,⟨(R u91 Z1592 91),Z5020,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),(R (R Z6313 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3441,(R (R Z7448 u16 16) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1013 u52 52),Z4490,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1896 101),(R Z5453 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R (R Z6783 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z193,(R Z3986 u8 8),Z193,Z193⟩,⟨Z1330,Z4640,Z1330,Z1330⟩,⟨(R (R Z2140 u44 44) u46 46),Z5737,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2981 121),(R Z6977 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z506,Z4152,Z506,Z506⟩,⟨Z1503,(R (R Z4801 u8 8) u22 22),Z1503,Z1503⟩,⟨(R u101 Z2317 101),Z6068,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3272,Z7238,Z3272,Z3272⟩⟩,⟨⟨(R u110 Z716 110),Z4312,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1659,Z5138,Z1659,Z1659⟩,⟨(R u116 Z2570 116),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3514,Z7522,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,Z4528,Z1139,Z1139⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z5492 u22 22),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u55 Z2863 55),(R Z6824 u88 88),(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z297,(R Z4016 u8 8),Z297,Z297⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2191 u44 44),Z5847,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7043,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1534,(R Z4821 u8 8),Z1534,Z1534⟩,⟨Z2383,Z6126,Z2383,Z2383⟩,⟨Z3322,Z7310,Z3322,Z3322⟩⟩,⟨⟨Z830,(R Z4354 u22 22),Z830,Z830⟩,⟨Z1760,(R Z5219 u22 22),Z1760,Z1760⟩,⟨(R Z2618 u52 52),(R Z6458 u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3570,(R (R Z7686 u88 88) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u55 Z1158 55),Z4564,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1995 101),Z5538,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R Z6889 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z352,Z4052,Z352,Z352⟩,⟨(R u27 Z1396 27),Z4708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2256 108),Z5974,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3155,Z7086,Z3155,Z3155⟩⟩,⟨⟨Z621,Z4230,Z621,Z621⟩,⟨Z1551,(R Z4885 u8 8),Z1551,Z1551⟩,⟨Z2427,(R (R Z6236 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3376,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z910,Z4398,Z910,Z910⟩,⟨Z1822,Z5333,Z1822,Z1822⟩,⟨(R u116 Z2688 116),Z6592,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4456,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1862 108),(R Z5425 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6739,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z167 u8 8),Z3878,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4612,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2070 57),Z5636,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2953 57),(R (R Z6943 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z463,Z4120,Z463,Z463⟩,⟨(R u21 Z1455 21),(R Z4774 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2287 37),(R (R Z6044 u16 16) u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3234,(R (R Z7192 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z679,Z4282,Z679,Z679⟩,⟨Z1603,Z5051,Z1603,Z1603⟩,⟨Z2547,(R (R Z6318 u16 16) u80 80),Z2547,Z2547⟩,⟨Z3449,(R (R Z7456 u16 16) u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1025 116),Z4502,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1901 101),(R Z5462 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 Z2811 55),(R (R Z6790 u16 16) u80 80),(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z247,(R (R Z3992 u8 8) u22 22),Z247,Z247⟩,⟨Z1350,Z4648,Z1350,Z1350⟩,⟨(R u108 Z2145 108),Z5748,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6992,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z510,Z4160,Z510,Z510⟩,⟨Z1510,(R (R Z4806 u8 8) u22 22),Z1510,Z1510⟩,⟨(R u110 Z2362 110),Z6072,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3276,Z7252,Z3276,Z3276⟩⟩,⟨⟨Z738,(R Z4320 u22 22),Z738,Z738⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5147,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2578 116),Z6362,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3521,(R Z7538 u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4536,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),(R Z5507 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2873,Z6839,Z2873,Z2873⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4026 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z4682,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),Z5852,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),(R Z7067 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4200,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1539,(R Z4825 u8 8),Z1539,Z1539⟩,⟨Z2389,Z6158,Z2389,Z2389⟩,⟨Z3335,Z7343,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z866 65),(R Z4362 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5231,Z1765,Z1765⟩,⟨(R u116 Z2674 116),(R Z6482 u88 88),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3577,Z7736,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3841,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4576,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2032 u38 38),Z5550,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2935 121),(R Z6900 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z392,Z4070,Z392,Z392⟩,⟨(R u27 Z1400 27),Z4716,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),Z5990,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3169,(R Z7113 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1559 27),(R Z4893 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2432,(R (R Z6293 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3384,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z921,Z4410,Z921,Z921⟩,⟨(R u108 Z1846 108),Z5340,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2692 116),(R Z6628 u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4466,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R Z5431 u22 22),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,⟨Z2790,(R Z6747 u128 128),Z2790,Z2790⟩⟩,⟨⟨Z184,Z3883,Z184,Z184⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4620,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z5662,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),Z6949,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z478,(R Z4130 u22 22),Z478,Z478⟩,⟨Z1483,(R Z4786 u8 8),Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z6048,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z7199 u16 16) u80 80),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4292,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨(R Z1627 u16 16),(R Z5089 u22 22),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2560,(R (R Z6331 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3488,(R (R Z7465 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1035 116),Z4512,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1932 101),(R Z5471 u22 22),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u55 Z2824 55),Z6797,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3998 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1355,Z4656,Z1355,Z1355⟩,⟨(R u108 Z2157 108),Z5752,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7001,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4168,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1519,(R (R Z4811 u8 8) u22 22),Z1519,Z1519⟩,⟨(R u110 Z2374 110),Z6092,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3280,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3280,Z3280⟩⟩,⟨⟨Z764,(R Z4332 u22 22),Z764,Z764⟩,⟨Z1712,Z5176,Z1712,Z1712⟩,⟨(R u116 Z2582 116),Z6370,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3545,(R Z7633 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z4544,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5517,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u116 Z2897 116),Z6848,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z331,(R Z4034 u8 8),Z331,Z331⟩,⟨(R u91 Z1388 91),Z4690,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z5872,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),(R (R Z7072 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4212,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1543,(R Z4838 u8 8),Z1543,Z1543⟩,⟨Z2401,(R Z6186 u88 88),Z2401,Z2401⟩,⟨Z3351,(R Z7376 u128 128),Z3351,Z3351⟩⟩,⟨⟨Z892,Z4372,Z892,Z892⟩,⟨Z1788,(R Z5316 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2679 116),Z6522,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3591,Z7771,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1199 u88 88) u119 119),Z4584,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2046,Z5579,Z2046,Z2046⟩,⟨(R u121 Z2940 121),Z6909,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4084,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u27 Z1404 27),Z4724,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),Z5995,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u110 Z3192 110),Z7132,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z644 u5 5),Z4252,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1570 27),Z4914,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3413,(R (R Z7434 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z929,Z4418,Z929,Z929⟩,⟨(R u116 Z1850 116),Z5361,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2697 116),Z6717,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,Z4476,Z995,Z995⟩,⟨(R u101 Z1892 101),(R Z5444 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,(R Z6767 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z189,(R Z3978 u8 8),Z189,Z189⟩,⟨Z1307,Z4628,Z1307,Z1307⟩,⟨Z2126,Z5716,Z2126,Z2126⟩,⟨(R u121 Z2977 121),(R Z6958 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z484,Z4144,Z484,Z484⟩,⟨(R Z1498 u85 85),(R Z4793 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6056 u88 88),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3268,Z7207,Z3268,Z3268⟩⟩,⟨⟨(R u110 Z706 110),Z4304,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5100 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2564 u52 52),(R (R Z6339 u16 16) u80 80),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3496,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4520,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5479 u22 22),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u55 (R Z2830 u53 53) 55),(R Z6805 u128 128),(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z287,(R Z4008 u8 8),Z287,Z287⟩,⟨(R u27 Z1365 27),Z4664,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2161 110),Z5773,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R Z3074 u52 52),Z7013,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z4178,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1528,(R Z4815 u8 8),Z1528,Z1528⟩,⟨(R u110 Z2379 110),(R (R Z6111 u16 16) u80 80),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3284,(R (R Z7299 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R Z772 u80 80),(R Z4342 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1735 u38 38),Z5192,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2586,(R Z6400 u128 128),Z2586,Z2586⟩,⟨Z3563,(R Z7655 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4552,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5529,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2920 57),Z6858,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z347,(R Z4042 u8 8),Z347,Z347⟩,⟨(R u91 Z1392 91),Z4700,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2252 108),(R (R Z5969 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),(R (R Z7079 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4222,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1547,(R Z4856 u8 8),Z1547,Z1547⟩,⟨Z2417,Z6202,Z2417,Z2417⟩,⟨Z3359,(R (R Z7402 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z905 u22 22),Z4384,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1815,(R Z5325 u22 22),Z1815,Z1815⟩,⟨(R u116 Z2684 116),Z6558,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3599,(R Z7795 u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1210,Z4594,Z1210,Z1210⟩,⟨Z2056,Z5598,Z2056,Z2056⟩,⟨(R u121 Z2945 121),Z6922,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),Z4732,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),Z5999,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3202,(R Z7144 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z665,Z4262,Z665,Z665⟩,⟨(R u91 Z1585 91),Z4978,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R (R Z6309 u16 16) u80 80),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3433,(R (R Z7441 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z933,Z4428,Z933,Z933⟩,⟨(R u116 Z1854 116),Z5378,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),Z6726,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z4444,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1859 108),(R Z5421 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),(R Z6736 u88 88),(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R Z164 u8 8),Z3875,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4606,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2062,Z5606,Z2062,Z2062⟩,⟨(R u57 Z2950 57),(R (R Z6937 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨(R u91 Z1429 91),(R (R Z4753 u8 8) u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),(R (R Z6041 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u55 Z3219 55),(R (R Z7188 u16 16) u80 80),(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨Z671,Z4276,Z671,Z671⟩,⟨(R u91 Z1596 91),Z5039,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R (R Z6314 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3443,(R (R Z7450 u16 16) u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u52 52),Z4492,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1897 101),(R Z5457 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2803,(R (R Z6784 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3987 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1331,Z4642,Z1331,Z1331⟩,⟨(R Z2141 u44 44),Z5745,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2982 121),(R Z6979 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,⟨Z1504,(R (R Z4802 u8 8) u22 22),Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z6069,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3273,Z7239,Z3273,Z3273⟩⟩,⟨⟨(R u110 Z717 110),(R Z4314 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5139,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2571 116),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3515,Z7523,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z4530,Z1140,Z1140⟩,⟨(R u101 Z1941 101),(R Z5504 u22 22),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 Z2867 55),(R Z6826 u88 88),(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z298,(R Z4018 u8 8),Z298,Z298⟩,⟨(R u91 Z1380 91),Z4676,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z5849,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3105,(R (R Z7053 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),Z4190,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1535,(R Z4822 u8 8),Z1535,Z1535⟩,⟨Z2385,Z6130,Z2385,Z2385⟩,⟨Z3326,(R Z7333 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4356 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1761,(R Z5220 u22 22),Z1761,Z1761⟩,⟨(R u116 Z2623 116),(R Z6460 u88 88),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),Z4568,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),Z5540,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),Z6891,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z380,Z4060,Z380,Z380⟩,⟨(R u27 Z1397 27),Z4710,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R Z5982 u88 88),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3158,Z7090,Z3158,Z3158⟩⟩,⟨⟨Z622,Z4232,Z622,Z622⟩,⟨Z1552,(R Z4886 u8 8),Z1552,Z1552⟩,⟨Z2428,Z6238,Z2428,Z2428⟩,⟨Z3378,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z911,Z4402,Z911,Z911⟩,⟨Z1825,Z5337,Z1825,Z1825⟩,⟨(R u116 Z2689 116),(R Z6598 u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),Z4458,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 Z1863 116),(R Z5427 u22 22),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2781,Z6740,Z2781,Z2781⟩⟩,⟨⟨Z172,Z3879,Z172,Z172⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4614,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),Z5656,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2954 57),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z471,Z4122,Z471,Z471⟩,⟨(R u21 Z1456 21),(R Z4780 u8 8),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z2290 37),Z6045,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z7193 u16 16) u80 80),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z688,Z4284,Z688,Z688⟩,⟨Z1606,Z5076,Z1606,Z1606⟩,⟨Z2548,(R (R Z6319 u16 16) u80 80),Z2548,Z2548⟩,⟨Z3456,(R (R Z7458 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,Z4504,Z1029,Z1029⟩,⟨(R u101 Z1902 101),(R Z5463 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u55 Z2813 55),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z3994 u8 8),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨Z1351,Z4650,Z1351,Z1351⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5749,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6996,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z511,Z4162,Z511,Z511⟩,⟨Z1512,(R (R Z4807 u8 8) u22 22),Z1512,Z1512⟩,⟨(R u110 Z2367 110),Z6089,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3277,Z7262,Z3277,Z3277⟩⟩,⟨⟨Z739,(R Z4324 u22 22),Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5155,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2579 116),Z6364,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3522,Z7541,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4538,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R Z5508 u22 22),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2874,Z6843,Z2874,Z2874⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4028 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),Z4684,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z5869,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3117 57),(R (R Z7068 u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4202,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1540,(R Z4827 u8 8),Z1540,Z1540⟩,⟨Z2392,(R Z6166 u128 128),Z2392,Z2392⟩,⟨Z3337,Z7353,Z3337,Z3337⟩⟩,⟨⟨(R Z878 u85 85),(R Z4364 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1773,Z5276,Z1773,Z1773⟩,⟨(R u116 Z2675 116),Z6494,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3578,(R Z7740 u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z4578,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5568,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),(R (R Z6902 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4072,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1401 27),Z4718,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),Z5992,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3173,(R Z7115 u88 88),Z3173,Z3173⟩⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1560 27),(R Z4900 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,(R (R Z6294 u16 16) u80 80),Z2434,Z2434⟩,⟨Z3385,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z922,Z4412,Z922,Z922⟩,⟨(R u116 Z1847 116),Z5341,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2693 116),(R Z6706 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4468,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z5432 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R Z6749 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨Z185,(R Z3915 u22 22),Z185,Z185⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4622,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5671,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z6951,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z480,Z4136,Z480,Z480⟩,⟨(R Z1494 u85 85),(R Z4787 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2299 u46 46),(R Z6053 u88 88),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3265,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z702,Z4296,Z702,Z702⟩,⟨(R Z1629 u16 16),(R Z5090 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2561,(R (R Z6332 u16 16) u80 80),Z2561,Z2561⟩,⟨Z3489,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z4514,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z5472 u22 22),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6798,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4000 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1356,Z4658,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z5760,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7006,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4170,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1521 u22 22),(R (R Z4812 u8 8) u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 Z2376 110),(R Z6098 u128 128),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3281,(R (R Z7296 u16 16) u80 80),Z3281,Z3281⟩⟩,⟨⟨Z765,(R Z4334 u22 22),Z765,Z765⟩,⟨Z1726,Z5177,Z1726,Z1726⟩,⟨(R u116 Z2583 116),Z6372,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3546,(R Z7643 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z5518,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R (R Z2909 u88 88) u119 119) u128 128),Z6851,(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩⟩,⟨⟨Z332,(R Z4036 u8 8),Z332,Z332⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨(R u121 Z3137 121),(R (R Z7073 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4214,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1544,(R Z4847 u8 8),Z1544,Z1544⟩,⟨Z2407,Z6194,Z2407,Z2407⟩,⟨Z3352,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z897,Z4376,Z897,Z897⟩,⟨Z1812,(R Z5318 u22 22),Z1812,Z1812⟩,⟨(R u116 Z2680 116),Z6534,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3593,Z7773,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4586,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2053,Z5583,Z2053,Z2053⟩,⟨(R u121 Z2941 121),Z6914,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4088,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1421 91),Z4726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),Z5996,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3193,Z7134,Z3193,Z3193⟩⟩,⟨⟨Z645,(R Z4254 u22 22),Z645,Z645⟩,⟨(R u27 Z1572 27),(R Z4964 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3415,(R (R Z7435 u16 16) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z930,Z4420,Z930,Z930⟩,⟨Z1851,Z5370,Z1851,Z1851⟩,⟨(R u116 Z2698 116),(R Z6719 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4480,Z1001,Z1001⟩,⟨(R u101 Z1893 101),(R Z5445 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,(R (R Z6779 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z190,(R Z3980 u8 8),Z190,Z190⟩,⟨Z1324,Z4634,Z1324,Z1324⟩,⟨Z2137,Z5734,Z2137,Z2137⟩,⟨(R u121 Z2978 121),(R Z6972 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,⟨(R Z1499 u85 85),(R Z4795 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6062,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3269,(R Z7228 u88 88),Z3269,Z3269⟩⟩,⟨⟨(R u110 Z707 110),Z4306,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5101 u22 22),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2565 u52 52),(R (R Z6340 u16 16) u80 80),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3508,(R Z7502 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z4522,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1937 101),(R Z5480 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2859,(R Z6819 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z294,(R Z4010 u8 8),Z294,Z294⟩,⟨(R u27 Z1374 27),Z4666,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2162 110),Z5782,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7015 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1529,(R Z4816 u8 8),Z1529,Z1529⟩,⟨(R u110 Z2380 110),(R (R Z6112 u16 16) u80 80),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3317,(R (R Z7302 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z773 u80 80),(R Z4344 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1736,(R Z5193 u22 22),Z1736,Z1736⟩,⟨Z2592,(R Z6450 u88 88),Z2592,Z2592⟩,⟨Z3564,(R Z7657 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨Z1154,Z4556,Z1154,Z1154⟩,⟨(R u101 Z1985 101),Z5530,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2926 57),(R Z6862 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z348,(R Z4044 u8 8),Z348,Z348⟩,⟨(R u91 Z1393 91),Z4702,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4224,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1548,(R Z4857 u8 8),Z1548,Z1548⟩,⟨Z2418,(R (R Z6233 u16 16) u80 80),Z2418,Z2418⟩,⟨Z3372,(R (R Z7403 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z906 u22 22),Z4392,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1817,(R Z5326 u22 22),Z1817,Z1817⟩,⟨(R u116 Z2685 116),Z6570,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3602,(R Z7811 u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,⟨Z1219,Z4596,Z1219,Z1219⟩,⟨Z2057,Z5599,Z2057,Z2057⟩,⟨Z2946,(R (R Z6932 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z415 1),Z4106,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1425 91),(R Z4735 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),Z6000,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u110 Z3203 110),(R Z7171 u128 128),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z666,Z4264,Z666,Z666⟩,⟨(R u91 Z1586 91),Z4980,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),(R (R Z6310 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3434,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z934,Z4432,Z934,Z934⟩,⟨(R u108 Z1855 108),Z5381,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6728,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32892 ok32892)
