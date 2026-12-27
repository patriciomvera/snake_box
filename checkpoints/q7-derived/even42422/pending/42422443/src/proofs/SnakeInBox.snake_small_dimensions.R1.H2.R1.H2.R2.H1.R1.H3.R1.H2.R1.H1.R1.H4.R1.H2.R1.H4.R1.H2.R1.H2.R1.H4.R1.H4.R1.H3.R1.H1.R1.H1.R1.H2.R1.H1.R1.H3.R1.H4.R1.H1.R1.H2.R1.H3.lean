import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s11880 : Store4 := (node (node (node (node (node (lf 286727) (lf 7896134315035445444742) (lf 70927023808609) (lf 9371810772940340330536)) (node (lf 1261038683667218440) (lf 999917328870719638) (lf 3359031) (lf 1008908578629353530)) (node (lf 792726454291169416) (lf 130307497435301) (lf 878307490654584856) (lf 129754184122416)) (node (lf 12953526453) (lf 8121131093) (lf 1026943873429831776) (lf 12953526453))) (node (node (lf 1613957) (lf 1794255) (lf 141304359002361) (lf 9297942734051098345516)) (node (lf 122608365592719) (lf 1117010369560772760) (lf 3227975) (lf 9298276011418640646208)) (node (lf 3288719375) (lf 909419) (lf 1008913530458210348) (lf 130853695766576)) (node (lf 16980074669) (lf 16443416757) (lf 1144050657881211000) (lf 16980074669))) (node (node (lf 1171471) (lf 1827023) (lf 3195139) (lf 9371900847131911159852)) (node (lf 55528357437477) (lf 1567320846489043028) (lf 3457381) (lf 1008922872280514644)) (node (lf 11216124826914795126824) (lf 1135037413930598604) (lf 900827140340645946) (lf 11216124826914795126824)) (node (lf 12953575583) (lf 16980598971) (lf 9298023787849274884120) (lf 12953575583))) (node (node (lf 12147957893) (lf 1744981) (lf 3195173) (lf 7379562416274619760686)) (node (lf 6912548903) (lf 1843423) (lf 3252619) (lf 122054918258696)) (node (lf 1564857) (lf 62129856946225) (lf 1008916280780783688) (lf 1564857)) (node (lf 1630403) (lf 70927023726687) (lf 1144001175227334686) (lf 1630403)))) (node (node (node (lf 1335429) (lf 1646791) (lf 70927023611969) (lf 1008898683024703528)) (node (lf 1523870) (lf 16711868569) (lf 3440955) (lf 900825486107148352)) (node (lf 1342130966965370924) (lf 9003074083391570215076) (lf 1144021517937393688) (lf 130855037943876)) (node (lf 12953526441) (lf 8389566517) (lf 1144037463741677664) (lf 12953526441))) (node (node (lf 4764852231) (lf 1925339) (lf 141304358969537) (lf 7822257251347178405932)) (node (lf 6509813785) (lf 778331) (lf 3342667) (lf 9371909869724328706120)) (node (lf 131403384938639) (lf 16846266603) (lf 1135014320024813612) (lf 130857722298476)) (node (lf 16980025517) (lf 206716776947768) (lf 6862963498122637312024) (lf 16980025517))) (node (node (lf 1216014783430770703) (lf 16040714439) (lf 3178761) (lf 9150593961442522431532)) (node (lf 88255274414894044026257412) (lf 105785658228184424664121374) (lf 3178861) (lf 1117015860944175200)) (node (lf 106114751783081) (lf 1135037413527748780) (lf 900827140743299136) (lf 106114751783081)) (node (lf 17114325151) (lf 9372081034554964132026) (lf 1008889886931681304) (lf 17114325151))) (node (node (lf 14228553880) (lf 1745093) (lf 3457321) (lf 900815590502498350)) (node (lf 11745419427) (lf 6913040483) (lf 3449251) (lf 8781541966586139164680)) (node (lf 1564823) (lf 1657395039200706608) (lf 1117002671837872200) (lf 1564823)) (node (lf 11953868501719538221060) (lf 141304358887615) (lf 774711502401011752) (lf 11953868501719538221060)))) (node (node (node (lf 1597603) (lf 13490495625) (lf 70926889525345) (lf 1026913081534218280)) (node (lf 14631256222) (lf 16711852233) (lf 3178821) (lf 954868681635692608)) (node (lf 7315234853) (lf 1612349146650951718) (lf 878307491728326696) (lf 1818718)) (node (lf 16711622825) (lf 16712114405) (lf 1144039662764933220) (lf 16711622825))) (node (node (lf 13355901063) (lf 15906480325) (lf 141304224555201) (lf 864785693971841068)) (node (lf 6510092313) (lf 16846151899) (lf 3195229) (lf 9371981927318366765128)) (node (lf 26941189365801) (lf 62129722662957) (lf 1135014320159031342) (lf 26941189365801)) (node (lf 8523358271) (lf 140754200461496) (lf 774702706307989528) (lf 8523358271))) (node (node (lf 11745353871) (lf 16040714383) (lf 3162383) (lf 9298194935630231552044)) (node (lf 6641602578041397330052) (lf 140202699612319) (lf 3211631) (lf 9372063005305799114848)) (node (lf 1482805) (lf 62129856897071) (lf 1026927930309902400) (lf 1482805)) (node (lf 12953575601) (lf 14020102025499227619436) (lf 1134990677303492632) (lf 12953575601))) (node (node (lf 5838675991) (lf 52232641372183) (lf 3326251) (lf 1008901981559586862)) (node (lf 15503515783) (lf 8634112179769926238370) (lf 3219847) (lf 122056797306916)) (node (lf 3825639465) (lf 2007267) (lf 1008922877850550356) (lf 3825639465)) (node (lf 8412634141899923931268) (lf 1153061709118423230) (lf 7379481348182792060968) (lf 8412634141899923931268)))) (node (node (node (lf 4630814725) (lf 1679555) (lf 70926621089857) (lf 9298275998224501112872)) (node (lf 12819095695) (lf 15101141145) (lf 3293509) (lf 9371954901322555981888)) (node (lf 15906250925) (lf 130857387704486) (lf 1135014319756378152) (lf 1949806)) (node (lf 12953542837) (lf 16980549845) (lf 136352529055856) (lf 12953542837))) (node (node (lf 9740205143286557491204) (lf 7449862223) (lf 9482770506747171569856) (lf 7896161321232462676012)) (node (lf 15235063971) (lf 8389402709) (lf 3318163) (lf 9298276015816687157320)) (node (lf 62126769446959) (lf 13429788193594314407980) (lf 1026927929504596020) (lf 62126769446959)) (node (lf 4228243487) (lf 8523833403) (lf 9371729699350954491928) (lf 4228243487))) (node (node (lf 1450127) (lf 123159128408264) (lf 3293455) (lf 9298276000423524368428)) (node (lf 8412526040113556504708) (lf 1843297) (lf 3482023) (lf 1144052852273938544)) (node (lf 1515701) (lf 1144045712696983726) (lf 1135014321366990912) (lf 1515701)) (node (lf 1153027620231119024) (lf 17249050861) (lf 7822194193255813709854) (lf 1153027620231119024))) (node (node (lf 14429708439) (lf 14430134471) (lf 3375413) (lf 9371846808334429126708)) (node (lf 10920724715757726105608) (lf 59930162274341) (lf 3383707) (lf 107763951239216)) (node (lf 4362543129) (lf 137455329886418) (lf 1144030866671910996) (lf 4362543129)) (node (lf 98530627489893313900199942) (lf 70927023841393) (lf 8412580081105698816040) (lf 98530627489893313900199942))))) (node (node (node (node (lf 548899) (lf 8486430125394151096454) (lf 70927023808577) (lf 8265042157312772997160)) (node (lf 1253527) (lf 16711950551) (lf 3408183) (lf 8265042170506912530496)) (node (lf 828759099802173576) (lf 1099008066820260036) (lf 900827138058944536) (lf 130853695766576)) (node (lf 12416622761) (lf 8121131061) (lf 123158389456992) (lf 12416622761))) (node (node (lf 13221798021) (lf 1925327) (lf 141304359002337) (lf 6862999537914772619308)) (node (lf 999903581552427150) (lf 1117015867253129368) (lf 3162443) (lf 9372062987713613070400)) (node (lf 7449485359) (lf 1007723) (lf 1026927928967725100) (lf 140749300564016)) (node (lf 12953493677) (lf 206716776947828) (lf 1144052856904466556) (lf 12953493677))) (node (node (lf 1215997190170861574) (lf 1958095) (lf 3318163) (lf 9298122878036193493036)) (node (lf 55528894308389) (lf 1826911) (lf 3359079) (lf 9298185950421209350228)) (node (lf 11216124835161333661736) (lf 1135037413930598572) (lf 107214866874426) (lf 11216124835161333661736)) (node (lf 17114341567) (lf 17114816747) (lf 9371810764144247308312) (lf 17114341567))) (node (node (lf 14295670937) (lf 5704933445) (lf 3227941) (lf 8265042160611307880494)) (node (lf 6912598055) (lf 17248821471) (lf 3375481) (lf 1114120)) (node (lf 1515687) (lf 70926084202545) (lf 1026930679290298440) (lf 1515687)) (node (lf 1728707) (lf 14093889002893577404478) (lf 7084324435803647606824) (lf 1728707)))) (node (node (node (lf 1597573) (lf 13490512009) (lf 70926889590897) (lf 9150593959243499175976)) (node (lf 1786014) (lf 15101239497) (lf 3350935) (lf 9150485886046581620800)) (node (lf 1417261) (lf 1099008066820014244) (lf 900827138461597726) (lf 140750642741316)) (node (lf 12953526425) (lf 7852564533) (lf 125357412712548) (lf 12953526425))) (node (node (lf 13355786375) (lf 1053962173398220994) (lf 141304358772929) (lf 9150422824656682041388)) (node (lf 6510092319) (lf 1007707) (lf 3359063) (lf 1008916275210747976)) (node (lf 131404458745999) (lf 16040943843) (lf 900827139535339566) (lf 131404458745999)) (node (lf 105565599989932) (lf 17249018101) (lf 7084324427007554584600) (lf 105565599989932))) (node (node (lf 9961593105864873598982) (lf 13893165199) (lf 3211529) (lf 9371954890327439704108)) (node (lf 99517413531813) (lf 140202833862875) (lf 3195245) (lf 1135030259722092640)) (node (lf 11879702697) (lf 1957999) (lf 954870336271843392) (lf 11879702697)) (node (lf 1581121) (lf 2072701) (lf 9150593950447406153752) (lf 1581121))) (node (node (lf 116560313385092) (lf 2007253) (lf 3162411) (lf 9150485876150976970798)) (node (lf 15503515811) (lf 7181475939) (lf 3473785) (lf 1163278)) (node (lf 104465954029718) (lf 1007715) (lf 1135017070347386952) (lf 104465954029718)) (node (lf 11953940559313576148996) (lf 140204578824415) (lf 9150359772062875484200) (lf 11953940559313576148996)))) (node (node (node (lf 106663500628100) (lf 1646729) (lf 70926889525313) (lf 1116985074618597416)) (node (lf 1302559) (lf 14295834777) (lf 3195205) (lf 1008911877164236864)) (node (lf 59926672416805) (lf 131407143526599) (lf 900827139132686376) (lf 129757271130206)) (node (lf 1531963) (lf 16712114389) (lf 126456924340326) (lf 1531963))) (node (node (lf 13356032135) (lf 6375989319) (lf 141303956119745) (lf 9150449846254446313516)) (node (lf 1335331) (lf 1827035) (lf 3277149) (lf 1117002666804641864)) (node (lf 62125695688749) (lf 68727060930605) (lf 878307492533633076) (lf 62125695688749)) (node (lf 4228341807) (lf 8523849851) (lf 7379481339386699038744) (lf 4228341807))) (node (node (lf 13892837519) (lf 1679561) (lf 3211535) (lf 1116987273641852972)) (node (lf 8412526040113757855906) (lf 140202699579551) (lf 3285391) (lf 9372081019704308629600)) (node (lf 1387172460663054372) (lf 110620845065368920025317422) (lf 1035935129564659776) (lf 1387172460663054372)) (node (lf 17248559295) (lf 17249050875) (lf 1143997876692451352) (lf 17248559295))) (node (node (lf 5838725143) (lf 1540282755446358038) (lf 3211569) (lf 9150593962542034059310)) (node (lf 1384489) (lf 1876069) (lf 3391869) (lf 1343524)) (node (lf 3825639449) (lf 2007251) (lf 116561319690324) (lf 3825639449)) (node (lf 8412670170696942895236) (lf 1153061708313116862) (lf 7379562412976084877352) (lf 8412670170696942895236)))) (node (node (node (lf 1122437) (lf 1794253) (lf 70926620958785) (lf 9372062974519473537064)) (node (lf 14966579343) (lf 16711950489) (lf 3342661) (lf 1116998268758130752)) (node (lf 15906218149) (lf 127008761233574) (lf 1144021519011135528) (lf 2097280)) (node (lf 12953542829) (lf 16980549813) (lf 138551552344176) (lf 12953542829))) (node (node (lf 9740205152082650513412) (lf 6375989263) (lf 1157564759124213952) (lf 8412670155297269645356)) (node (lf 124255955353763) (lf 794709) (lf 3342687) (lf 9372062992111659581512)) (node (lf 62126769446957) (lf 139104127639781) (lf 107214464221236) (lf 62126769446957)) (node (lf 8523341871) (lf 17114833147) (lf 7379562404179991855128) (lf 8523341871))) (node (node (lf 1450121) (lf 5839167571) (lf 3326223) (lf 9372062976718496792620)) (node (lf 8412526040113757855876) (lf 8657838175) (lf 3359091) (lf 9372081032898448162936)) (node (lf 1482917) (lf 1076488969238724782) (lf 1144021520621748288) (lf 1482917)) (node (lf 565315) (lf 16980549869) (lf 7379562407478526738462) (lf 565315))) (node (node (lf 963857191877664902) (lf 14967038151) (lf 3391797) (lf 1008905280094470196)) (node (lf 10920724719606218145800) (lf 13134604257418382426148) (lf 3473791) (lf 108863462883376)) (node (lf 8120705081) (lf 2007157) (lf 117660831318102) (lf 8120705081)) (node (lf 98531217785703672605851654) (lf 70927023841377) (lf 864783494948585512) (lf 98531217785703672605851654))))) (node (node (node (node (lf 9518817198302440767492) (lf 1646665) (lf 70927023743073) (lf 900812291967615016)) (node (lf 1253513) (lf 15101255833) (lf 3359035) (lf 8412616123096857378880)) (node (lf 828759099802157192) (lf 1062975421309026468) (lf 107212585173016) (lf 1605700)) (node (lf 12416622745) (lf 8389566565) (lf 1117015865977405536) (lf 12416622745))) (node (node (lf 1006706695) (lf 1794243) (lf 141304359002305) (lf 9150395803058917769260)) (node (lf 794655) (lf 1117015867118911640) (lf 3195211) (lf 9372081002112122585152)) (node (lf 61026184060943) (lf 16040960235) (lf 107213927350316) (lf 129755526299716)) (node (lf 16980123829) (lf 1693423836756607032) (lf 7379409281792660979736) (lf 16980123829))) (node (node (lf 1216014782356905990) (lf 1695887) (lf 3547567) (lf 8412724198492798189612)) (node (lf 55528894341157) (lf 69825364418591) (lf 3408231) (lf 1008923971792142422)) (node (lf 106114751783085) (lf 1067481769849749676) (lf 1135014320964337722) (lf 106114751783085)) (node (lf 17114325179) (lf 17114816731) (lf 8265042148516679974936) (lf 17114325179))) (node (node (lf 12080840836) (lf 7852433477) (lf 3309861) (lf 8412616113201252728878)) (node (lf 11745435815) (lf 2105569) (lf 3408249) (lf 129751499767816)) (node (lf 1515671) (lf 70926084186161) (lf 1035937878545055816) (lf 1515671)) (node (lf 1859779) (lf 14093889002893577273406) (lf 7379472340983537303592) (lf 1859779)))) (node (node (node (lf 1335431) (lf 13490512009) (lf 70926889590881) (lf 9298167911833444024360)) (node (lf 14631256222) (lf 16711950549) (lf 3522881) (lf 9298059838636526469184)) (node (lf 3288703013) (lf 1892455) (lf 878296496611885096) (lf 1622086)) (node (lf 16711688377) (lf 7852433461) (lf 1117018065000661092) (lf 16711688377))) (node (node (lf 10134610055) (lf 1679557) (lf 141304224751841) (lf 9297996777246626889772)) (node (lf 794649) (lf 8255168603) (lf 3408215) (lf 9371954905720602493000)) (node (lf 1071961176731410598) (lf 16846282987) (lf 107214061568046) (lf 1071961176731410598)) (node (lf 4362592315) (lf 16712114361) (lf 7822194189957278826520) (lf 4362592315))) (node (node (lf 10671480967) (lf 16040845519) (lf 3227913) (lf 9298185928430976794668)) (node (lf 125905692598437) (lf 140202833862871) (lf 3244397) (lf 1144037459111051360)) (node (lf 12953460911) (lf 62129856929895) (lf 963877535526600768) (lf 12953460911)) (node (lf 8657575985) (lf 8389615725) (lf 9298167903037351002136) (lf 8657575985))) (node (node (lf 14228553860) (lf 1761367) (lf 3195179) (lf 9298059828740921819182)) (node (lf 11745419399) (lf 15504023779) (lf 3539321) (lf 96768029491236)) (node (lf 1515577) (lf 1666398940121808978) (lf 1144024264971190339) (lf 1515577)) (node (lf 11953940565910645915652) (lf 1153061709118554334) (lf 9297933724652820332584) (lf 11953940565910645915652)))) (node (node (node (lf 2483101701) (lf 1486246157188972610) (lf 70926889394241) (lf 1134999473396514856)) (node (lf 6375596047) (lf 16711852185) (lf 3227973) (lf 9150593972437638709312)) (node (lf 11879686309) (lf 131407143297191) (lf 1026927928699289640) (lf 130856782774366)) (node (lf 172631513350203) (lf 16712114357) (lf 1135033563021803622) (lf 172631513350203))) (node (node (lf 1122313) (lf 7449731143) (lf 1157564759124410592) (lf 9371810775139363586092)) (node (lf 303139) (lf 1794259) (lf 3211615) (lf 1135017065582559304)) (node (lf 35737416622121) (lf 68726792429613) (lf 900827139937992756) (lf 35737416622121)) (node (lf 4228341791) (lf 8389615723) (lf 9150368770466037219352) (lf 4228341791))) (node (node (lf 927837191354310790) (lf 1843405) (lf 3244303) (lf 1135001672419770412)) (node (lf 8412490009117514285188) (lf 9371954918371161194702) (lf 3441009) (lf 1135043453861691504)) (node (lf 169332575764533) (lf 140203773452463) (lf 107215269527616) (lf 169332575764533)) (node (lf 17248559289) (lf 16980599021) (lf 9298275989428408090648) (lf 17248559289))) (node (node (lf 10671562903) (lf 1540278906820018198) (lf 3244337) (lf 9298167915131978907694)) (node (lf 26940786647049) (lf 59930162520133) (lf 3416479) (lf 129753378816036)) (node (lf 8120639541) (lf 2056419) (lf 1117009268907638868) (lf 8120639541)) (node (lf 1630279) (lf 2105473) (lf 7822284270745919422504) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 1925325) (lf 70926084087873) (lf 9372080988917983051816)) (node (lf 14966841503) (lf 16711753881) (lf 3162439) (lf 1135012667536048192)) (node (lf 129754184655012) (lf 7449976939) (lf 878300894926897196) (lf 130857722298476)) (node (lf 16980123835) (lf 16443547861) (lf 139651063988336) (lf 16980123835))) (node (node (lf 11342651529) (lf 7449731087) (lf 1157564758855778496) (lf 9150539918246993887276)) (node (lf 1351717) (lf 1024097) (lf 3514795) (lf 9372081006510169096264)) (node (lf 62126769446953) (lf 139104127590605) (lf 1135014320561684532) (lf 62126769446953)) (node (lf 8523341855) (lf 16980599019) (lf 8265006119719660945432) (lf 8523341855))) (node (node (lf 11812323464) (lf 14698586323) (lf 3522835) (lf 9372080991117006307372)) (node (lf 1368103) (lf 794719) (lf 3391859) (lf 96766150443016)) (node (lf 516135) (lf 1144045712696787118) (lf 954873085252239432) (lf 516135)) (node (lf 581699) (lf 1153060609606975724) (lf 8265042151815214858270) (lf 581699))) (node (node (lf 1253401) (lf 14967038103) (lf 3473717) (lf 1135006070466281524)) (node (lf 6789194545579406164104) (lf 130307497681061) (lf 3506559) (lf 122057602613296)) (node (lf 8120639529) (lf 8389599349) (lf 1135024766928781398) (lf 8120639529)) (node (lf 98531217821735768159698950) (lf 70927023841345) (lf 9150449844055423057960) (lf 98531217821735768159698950))))) (node (node (node (node (lf 1106053) (lf 40136939708425) (lf 70927023743041) (lf 9371846801737359360040)) (node (lf 1515673) (lf 14430052505) (lf 3391803) (lf 8486403099391829803072)) (node (lf 1342130966160048162) (lf 1099004218327990436) (lf 1135014318682636312) (lf 129755526299716)) (node (lf 16711622837) (lf 8389566549) (lf 1135030264486920288) (lf 16711622837))) (node (node (lf 4764803079) (lf 1925315) (lf 141304358969569) (lf 9371756731943835041836)) (node (lf 4362330137) (lf 1794139) (lf 3293515) (lf 9371900862525073948744)) (node (lf 7449468943) (lf 15906726115) (lf 1116999921515298860) (lf 129755660517446)) (node (lf 16980123821) (lf 206716307144760) (lf 6346436649659320827928) (lf 16980123821))) (node (node (lf 1216014783430647814) (lf 14966972615) (lf 3383707) (lf 1008900882047959084)) (node (lf 88255274378863047984037892) (lf 105784551419033653416149022) (lf 3457383) (lf 9298185957018279116896)) (node (lf 11879702701) (lf 1135037413930401964) (lf 1144021520219095098) (lf 11879702701)) (node (lf 17114325167) (lf 17114816699) (lf 9371846792941266337816) (lf 17114325167))) (node (node (lf 14228324484) (lf 1745107) (lf 3375401) (lf 8486403089496225153070)) (node (lf 15503532199) (lf 1859683) (lf 3424633) (lf 140746616209416)) (node (lf 1564839) (lf 1657395039200722992) (lf 109964249923656) (lf 1564839)) (node (lf 55531042054213) (lf 14093889002892771967038) (lf 7822194198753371848744) (lf 55531042054213)))) (node (node (node (lf 1597575) (lf 1646789) (lf 70926889590849) (lf 9371954888128416448552)) (node (lf 1786042) (lf 15101239449) (lf 3547567) (lf 9371846814931498893376)) (node (lf 7315267629) (lf 1612349146651181094) (lf 878300894658461736) (lf 129755660517446)) (node (lf 12416524441) (lf 16980582645) (lf 1135032463510175844) (lf 12416524441))) (node (node (lf 13355835527) (lf 1941709) (lf 141304224751809) (lf 7379562415175108132908)) (node (lf 794689) (lf 14967070931) (lf 3490135) (lf 9371972920119112007752)) (node (lf 1450033) (lf 68727060930661) (lf 1116999921649516590) (lf 1450033)) (node (lf 4362592303) (lf 17249018041) (lf 8412490000317058220056) (lf 4362592303))) (node (node (lf 11745222791) (lf 14966972559) (lf 3326217) (lf 9371972904725949218860)) (node (lf 125906229469349) (lf 140202833862815) (lf 3309933) (lf 9298276029010826690656)) (node (lf 12953460905) (lf 69826572574823) (lf 1008913531800387648) (lf 12953460905)) (node (lf 11806492703664705568816) (lf 8658067565) (lf 1116976278525575192) (lf 11806492703664705568816))) (node (node (lf 2080579607) (lf 52232641470535) (lf 3309867) (lf 9371846805035894243374)) (node (lf 15503581351) (lf 15504007331) (lf 3187075) (lf 107763145932836)) (node (lf 4362543157) (lf 2056437) (lf 1144024269602144328) (lf 4362543157)) (node (lf 7822338331541218279556) (lf 1153061709118554302) (lf 9371720700947792756776) (lf 7822338331541218279556)))) (node (node (node (lf 4630585349) (lf 1695949) (lf 70926621089889) (lf 1144006672785473576)) (node (lf 10671546511) (lf 16711950537) (lf 3260741) (lf 9298167925027583557696)) (node (lf 130304007577765) (lf 130857387704518) (lf 107213658914856) (lf 1933420)) (node (lf 2056379) (lf 16980549861) (lf 1144040762276560998) (lf 2056379))) (node (node (lf 40134926082057) (lf 5302181903) (lf 1157564759124410560) (lf 9298059827641410191404)) (node (lf 11208532131) (lf 2056411) (lf 3277151) (lf 1144024264971518024)) (node (lf 62125695688745) (lf 13429734148749317144620) (lf 1008913530995081268) (lf 62125695688745)) (node (lf 8523341883) (lf 8389615675) (lf 9297942723055982067736) (lf 8523341883))) (node (node (lf 1171593) (lf 1843401) (lf 3260687) (lf 1144008871808729132)) (node (lf 8412526037914533249156) (lf 8265145767599913156766) (lf 3457393) (lf 1144050653250650224)) (node (lf 12416622757) (lf 1144045712696983758) (lf 1116999922857476160) (lf 12416622757)) (node (lf 17248559281) (lf 17249050869) (lf 7379454321087469649950) (lf 17248559281))) (node (node (lf 14429659287) (lf 14967038163) (lf 3309873) (lf 7379562419573154644020)) (node (lf 10920724719606218145828) (lf 64328745918533) (lf 3359103) (lf 130852890460196)) (node (lf 4362543145) (lf 2056403) (lf 1135023667417153620) (lf 4362543145)) (node (lf 56630687899719) (lf 70927023841401) (lf 8265006128515753967656) (lf 56630687899719)))) (node (node (node (lf 1351813) (lf 1695939) (lf 116061638501487749844697152) (lf 7379481350381815316524)) (node (lf 122606218043535) (lf 1008923978503880856) (lf 3211591) (lf 1144019866925006912)) (node (lf 1433647) (lf 893035) (lf 900827139401121836) (lf 140753327095916)) (node (lf 12550840493) (lf 16443547829) (lf 1135043458626453624) (lf 12550840493))) (node (node (lf 7379454317793297612932) (lf 1695943) (lf 1157563659344150720) (lf 9298113870836938735660)) (node (lf 29140078370853) (lf 1024085) (lf 3375461) (lf 8412724220483030745172)) (node (lf 11215908654132681343016) (lf 139104127590573) (lf 1144021519816441908) (lf 11215908654132681343016)) (node (lf 12953575599) (lf 16980599003) (lf 864774698855563288) (lf 12953575599))) (node (node (lf 150638596112403) (lf 981902380739748034) (lf 3375385) (lf 7379508373079091216430)) (node (lf 3154452519) (lf 1056865) (lf 3539315) (lf 108860778528776)) (node (lf 1396149973103722518) (lf 1144045712428351662) (lf 963880284506996808) (lf 1396149973103722518)) (node (lf 1614019) (lf 2089087) (lf 1134993975838375966) (lf 1614019))) (node (node (lf 1677910025) (lf 14430036119) (lf 3522869) (lf 7379562422871689527354)) (node (lf 828759099802173604) (lf 134706081079461) (lf 3211649) (lf 1441840)) (node (lf 8120639513) (lf 8121131109) (lf 1144031966183538774) (lf 8120639513)) (node (lf 8486466157489772093634) (lf 70927023808625) (lf 9298023796645367906344) (lf 8486466157489772093634))))))
set_option maxRecDepth 524288 in
private def p11880 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x38c188427782ea1e720dbc1b70f35093e15782768407080c0f540a1849e02840e380548edb0e4439c422384460d1a16dc2db0f410566043815884231db41ab40d1803e034200ec21100391cf6089873c83fb0c340fe82d68f7b08fc10044ef89ce122225cc02509dd0e8e0f184b8818f0004063435f840e0e8a022c09504760b74154804486b30d7c11183588ecf1ef43b38742816f078401980b68f9b0e2c0aa47cb81c60d4439547c9866a0f423e3c37f02fa0e923e2c17d07511f0e24284788f830df41d240f781be03da3dfc38902a91ef61c1815287cb0ecc1f244b5838e1e52163c2370969011602282c689b3116c25d4315816a12b213fc27f062a05aa07ec18f01f9091e12384d881ab001c06a47bb80560412022c4bb08b60112068c15b01a10bfe090804685fb0bfc17e83788f23086c3c847b984a200bc18981048f4708dc3d144b58052114424e84b5008d1e8e24e845100520e8c022826d0f4507ee01381fa892f07a424b82c08f6f00bc245c1e1091513c60398732806300c427847b5804e081c01c444f83c2113a3d9c02f0496080227ac00709e91ec627183a48f5f007c03547ad85f21c123d5c02500521b7a3d4c6f305f21c5a025c029046e012a3d3c22904360d023a1c3830e851e9600f80648f47024c16b47a187c20b221d1c02903f105660ac806481f3038407c434986fe0e8a1a1c343043a0d2207fc0e501fd03a600980e902d50ef61de83bf045506ee0dd83e28f3f001c00680d88f3b0e0c1d3479b877206523ccc38702f2055200ec22d00391e5e19283468f2b0eec1f84329845e096212fc25f06511e4e19283408947128c3c0446988d211f23c8c2290689116605a80c6821308ec04a804881470acc0514043821e009408481210886116402144c1821e08dc26043d781360f5a262c207002e13123c7c231058d131639f82f9098907b600c82f903d91e3618f84408f1700a411b80448f130c7c10a4125824a0122083c31f021e041a3b8c02b03c20834245474382ea0e921e3c12703e107161e381c507dd0c66019831903fd1cf617c8737863a1cf239ac1e70aa10266094812b02d5025e04c809689eb003406b44f3810e020c0b544f1806605aa277c23b012a011213bc27704bd137619284dc874301941d0806686530ca41938378896b07ec08f830d06b508c610a84b4804708c4180802289c30ad41bc44df816a041a26ec24d0e85136613d81fe89a711b418f8121042a000c08344c58ee207aa260c1210e6a0422238c10708e212a2251c4a3098907f613681fc897b0aa425440b7816e004a257c02500891256125802f00a9042618f81210211123e09281f08917091c24a41e983b607a20f6c1db03d907ae0ed81ea83fb07740fe41fb83ba07ea0fcc1dd03f1017e247805e88e3122c238445b8916116a10ac4f104290016278800488c313c423044a7897a12ba252c4d90981128e27a84dc894313d4279448789ea121a241c4e109411106277844086db137c1b64215894a085222ec4a704291106251821482bf120c0af405f88ba017a002c441000907c611b8736803b00740f841ff83c207fa12fc1e304bd08060f0820085e3079417841f383be07ca0f8c1df03e112de26984b68ee3124c225444f849208aa19bc2470ee1080e101833681b7122c22740d381b600240694097812e05aa0f7c1df045a07ba259c2e104b1008e0ef802303e1125e25984d3092d18661e283f08c1b186430684010c391e1e01a805c89bb13741b640d5801a03521f5c3eb06f11e1612b86888f070cb41958378897307941bc44b189e212c21ebc2b301150f4e1e983d706f10a8e1d782a288ef12e423b478181c21caa267c4b9099d1d760e2875c895312a410a444d89c211323bfc453099713c426544f9810a017227bc4f909ed05a60b481d8892713c4249477d834a01923bdc4a109c21152242c4f909091de6073831a8eef01cc12d82748eeb1d9c0aa477382ce07623b4c3830ed11dc613d82d68edf07040ec476383121d8a3b4c1750ed11db60e3835a8e7306441d844e982be1ce4233447f81be13a2222c44508fd1dae1dd83ec8e9f0b843a744e982fa1daa234c4d908d1139e27484e68ed703ec1d3846909b213aa3b4c3a702a61d9e23d84e48ecb0dd41ee448d888a12323b1c1c303b11d861768302898f136426344db87221d7c0b183b0830f0e540c383b0888f111c26d836c88bf12ac22f475f85da0c6a23dc4f508f51d761e383f08903111c240815e898713e4261475b871e0ec226bc4d909ad0c461a881f706211d661e383788eaf1bb40888700895713e4255430b87760fba182c30506e20c2a3aac6990d9a106436847538d361b541fe86d68ea30e74181474f8856070c1f844cd831e040a24ac27b0401080e26684e1092904160f08202820304040b181048e9b0bb418c446b89de11aa3a5c1db05f200640f5446f872e0de2221c44308dd1d26192822a88cb12e42324747855e0de23a2c325068911b6278846c8e6b011c39a846c8e870acc115474184860d6a39fc01901ea081c013803a895b0c84091810684e709cc1b684ad09ea137224ec4ef09391cf61b083368e770c7c19b473989f2120239bc029008d114627784508e6b13c4229446389c2118a399c25b04e51cc612880548e5f039c18c472d85d20bea395c2e9061d) (ReplayFast.packedGroup 6 0x191a0fac0c1066a0e143e384eb09ca129425082fb06d61e720a4c381074d018e0318149032905160df814481ef0e2405f815308d203da0a4c4330d5a052405685c6835f038c2354149852a018c0a4817d885e06520a4c6bd05361ab415c86a681bb054c0be872c8187104c09e81ce80c70e4c353838f0756030c06e80630d1d03761ca86790186171c1c986a707221abc1c786bd014e1e6423c844509560372061c3930d4e0e3c35e829b0291018e061866f072a19e41c886af0d7a0e1c2e3817302aa11e422284ab00c6037606e828302930ae435640dd8b8e09842b686a9053e096c038873304ea0b640dc8233055208c4164406389560e5433c817306e20bac05486b10d5a0a0c354877700c607d406e831a8187061c0df818d032a0e440618607028b05240ec40c38d5e06fc33c80f301861bcc069814503b104c60d781ce81ef04c407b431180e2120217fc39303290bbe0b987be85d7038c031427787061dd413b40ef86ae03bc1ae401385de0c6c0f28012858b136416442bb8d861c5a059c0b309290a6636486cb081e1a4a106c20d06261eea143c33b067a08aa142c2b505f9097e0c0818901ad07ce0de834683af05d43ed41d1852e15220dec3d507b60e8a0dcc385076a0bac1b64023841e008a0dac22f0e8906560c683b0830b0b140de84f107ca129c27e417d894a11f2040c07104b609d422f808082bf081c0fd4111864208d425440ed85220a2c21f40eb875a1edc35240a384120412037c3530efe0bfa031c1b900de1202030c0a302b6018c030839f034606940108305045e085c194828704bd033e27783a680c3028c03080cf0d7d03a6159808e80f7077c10c83470611018603081a3033206940ad86f300f6044438b407b80f6023a039c1bf029a0762030c1a3034a018432a82bf051e03b40d181990bce18f4314817d076e01cc32083f7036e10d42444073851e06640d1862905ca183c14280e901ba18e42ec81b5032a01cc0af406185ca0a3c07681a30332075c03040e983860b3c0cb83f080c30a3c07681a3033206942f686590c7e18b40be838100c219741ff81d10f6101860d2828f034618fc0768659070205f429481850c1e0a1432183a709c60a64261806101d618dc0748651062218820ebc2bf0bce18f4314879b076e138c24281950bb206dc32082cf07c5074624281b681db028c0318289034a056c1cf81a3004203b412f830481db08bc18240e9837e03b40744113838610a40ec40a380c60aec03081f302b6139c0d18199034a1c1c0eb87170226074405141138e361bfc37983cf022619320ebc1d70dfe1c5c379870502261b1c15f863a8e0f01840ad82bb03e6139c3ab86ef0f5a1c1a3abc4e702b61ea2363c6370c7e079c32646c3821e1d5a2efc0a50bbd1afe01e814f0201028e02c80a28577139c0d2815b05320aec10787e689cf06940d18342832b06d40ca443589ce1f1215ec2e508690aee35f82bb057a1b0a35fc6bf057e1b1a076c1bf01da05aa278c2c509e11f9e3d4870484bf0d1c03d825e8c1f070c0b540f187ee183a051c0a3011103ae07580f10fc51f961a3830288d70d4423547e380c2004a3f0c02500890d3622d84b8820f0d340fd400388da1e240918003020d049604a81248e930f0c1f644d784a21d221f1c75d039218640474367869e0f8c1b384d709f51f7e06186f28dd307dc374433785660cda398c12b0e611b4606186d08da7101c36947dd848a09623edc3830eea1d0a3a9c403080e184a319c3ad0ea618cc34f47af81ea1bca1d6c3df0f5d021e1d68086862b043418a479b82fa1e6a3ecc3c304551f5e00a80f500751f561ab82110c311f4e10981ef85ca0ca2010c02103dd049611e81248f7b0e5c3b283088f6f18cc3a986db8c661b6a3d7c7b70ea618cc3d747b787fe101c1fc86a08db7104c36d46338832100c31947af87fe0fdc34e4633881e1b62134c3ff080e18ca0f7c20f04d207ba0cbc2b7032d12ce12084b28f4b0904170832885df03ac177831a8da3103c3b344a385d2128a28ec51d0f4a1a5420386d08f4b101420e86a28a3b106420b83ff0d310bc619382f0849708243db4105805e092c0824197832e023a1a4c4e70691082e28e80c30a450276061876880630824159878f0916027401840a38146023a015c02b04161ef21f4c23f07d11e3e17083368e77021426f443b83860d721f4c20904b102e600f815b07d2034405c875100d90dde1bb83dc87d304543d043af849210fc21d83af07d209fe018820104fe0412152c031091509ae2708090810f021c13582a489bf056c3d24499872e0c220b5c18102d509ce132826304e50fce0e183f2849f099c127441f86ca0b7c0e683cf083d0ce618f810f0671125607980d6890f056c3d7446b8e5a1cac26184be84070c741b0820284fb09f424c446588d6041a101c01905f2044c101409f8642027a21cc2d308711166095849484fb044c267831f04fa0d4e087873a84fb110c2328459026e137a0afc48702bd088e15482dd0f1d027e0918352810707340a1407b843608a41a3402d805a027c13e808300f5085e10b82228fa30b9412c47cf803e056c03644e1856e13823e4c27906f1055e0ab80d28f830f643ca47a182b6034a269c10f09a51e761c287c8898300a4260435f846e0d7a3b3c1750ecd1e6e20587c08623)) (q (ReplayFast.packedGroup 6 0x10ac2b5854906fa05ec1d284e509da11ec24680ef00f2060c0c7853505de140a077c12f029604c429540798ace030c009856901ae10ac2a4822703ca087c0f08079007a1de4266856501ca0d6c295813906a21c8203cc0130ad2159c06180d7085615240bd842307ea01e42ae856b06fa159c113821903ca077c1d284e309d6130c25280ef0ac60e743a88307019a0d1a077c1e103ca1de42b2832f0f961cb429580bd01fd01e6281854904c2029c15080790a15035e38d84190a92053c3b14013802615bc2138063081e15aa009c0c30322004c2b5842d0eb5004e11380c307be159c10c83cb041a158c1a0832f0025030e2b38513018615a406b856b00c60fd421984270a9215bc09e83b303620a041b3856481af030c2b48567085a1c6c207856f080e01ac2a440c38a26159c008800b0676158c061856b01de1c6c20c8549034a035c29a40ef8ace0fd421187c70ade0a0427180ef0ac9030e2b18567044e08641e5806308161e6c197834109da1234009842b0a921b440fa80c30a6a147c0cf85408027159c2b78281002615941a7872886770b942b3871b00c60ffc2b5856f062f0e5c1c043018aea15a40f3858c85ff0e6c1bc41ad836206b42a341ff83fe153c2ab84170aa907de0fb83e30a9d0b8e171840507fe1612171c3b50b050b661ff84170b110a060f281e100260c5a077c4c3069e1e02009c2270016003c10f81e101de004c1ab4079852e078c0f0807905020b8c21c429781f6018c2ac423f80c60c042d1420d844e08640f281df041a0e4406687e48417082c29483a70a49082e10583330662163a0bbc06307ea15a40eb8534818705dc0d680c2841b07940ef836c83ef0b6421441d1802e1ed20bec38d02a904460ee811082e308bc1f4414982e61f3208cc4070db5044e124820c81a305fc0a440c5831a044a05fc243065101ae1c7817c80c70f2c38d8063067a018c38d8301073e1684205859c80c701ac14b8062810302fc28a850f018a1432031c06b051a0204180812d03c203441c98063089e15e429f876d09b60a0c14d851b0b2e15fc284817103ed0346040806b032a0dbc3a7406b81020bfc38d806b067602040c68301076e044c08c801103a20c2408a876d01a10746096871b085e104421a857080d70a74148871b00d6061c29b84110a7501ae0a8800b00d503de0b880f6810303ec38d80810a9e10442aa4081847e03ec1e4853303a203ec141854d051a152c09681e70aa21db41c28511053605c4280803701010f260c3823f847e1c6a1dbc59d082216221cac0cd06090c06180871b07be0edc1ff83f90b3d0c061ef871b06020e5414683c907260f9429e812d03c20a0c14b829b0afa15ac28381e702e6163c3b684db0a3207dc2ca43e58e360fe41ca828d079204b40f0853b05060a5c14d857b0ace141421781730eda136c28b859303ef00dc0fb8080879315dc1fc8572872b0e541fc83fb0b050e562cd84050b0d0e4e1138225072a0e8c0cc83c8860303ec38d855907f2155207dc71b01f60f7c18043878aee079c2c740fb88760e1c2d1871b03ca078c0f083930eda0e4426d85190eb216541f2859b02ee04f4070854505060a6c0d6857d0a0e01c4240846701f60a5c1424393870e163c09683930b0e0a5c2b581e7051a15da1c9c387072615ac14e80b10a0d035e06b87de8727061c2c7812d0022002c0f3857707261ce406b8334870f1c6c1f2843b051a0e1c38d8413025a10bc22243878e36104c0f281e303c21db41c884db05360c042b985170a0a164c1418759070e05dc070857b0a8601c40d6848108f205540c3853a889f15bc2c881e70af1111614b856688771c6c0e5823e886b079c2c0442f8b16079c2b9442987c6156c2028554881f0e3c1c043e587ca166c20e858687cb104c20a8582873f0894047839f01150f8e1f1841d080e16220ffc3e503fe160a1f2c41d083616621f1c59d0812160a184c1e503be0e4418443bf871e0eec1ee43b78b3216741fb859a876b10042cc43b18a42105c29343ab837e10ea1d3c32f0a450e7e167875c8713002c032828f00d90cd628c858f0fbe14f2105c58b066a166a096c1df0e0903060df812d02c6076205fc20b017e030429c43858ab21c6c0f0823f0aaa136c20885530a9e07dc141854c850b0a142b5438187760e8a1b6c391060d0dae296852f081614c2175c2eb0b3a16642018554847f08fc2cd8599081e155219ec33d0b0a161c2058582867b0cf42cd84170b3d0cf6208840d0b310cee2b0856b0822159a175c2eb080e10642d043018602101c20985a2860316741fe859a85d7156c1ff8556850b00dc283423f847e15642058556847f1064209859e83ff10642c24145831205120f9c7350a9504661138219023207ca0b4c397060505960b2816881b70c94121835c816f01f42434039816e07fc39d86e306021c1400b82f303d6126c06d870d004e00e403e84de816f08bc39d86e3041208fc25980b683ff1cec37183010e0a0814103822f09661c3411f80b7816e0c9422781ff0f6609e415b82fc83ff017408b82850f2d02de38880b703fe041417540b7803e02dc3a642eb84da1f84375400d801a046c06842c9830e01aa142c3bf05090a7e077875f06ad09d615882fc84b7090c07742318462096c32583ff0c91096e20284170cb508c632986570802) (ReplayFast.packedGroup 6 0x1e34248403f842607fa00dc7d300b90016382801b00e2001200dc01b00821e1c38b8041000a006c170803f0f520c1408e82bb0c8a02b427c85ae807f001400d8031803e0acc074808b0e7605640c980930dba00c4021401b800a07dc38b801b007e1c3200dc2b305c2093c1268209003500fe01f8017004a0364224849100761d2c07980b90de500fe15982e1049e093410282070e1a006e13d8031048e0b54043831307d5001600280350082017400d8325045e090c03182a7000a045c01f83df0e2208ec04a814d097100fe121832501b60d5c0a381b503c60782014c1db0979006e3888005047612e422982a90e2e076c3c44005800a1b8c042801b04861f4c192822f00c60e84032817709c20bb407d81b480330f3c1b2869c800b07dc00286e50dc2012436e400580521c4c11d870105520b74042801b03b6137c0cb86f500ca0e84033801902a2098413382bb06f2048405a8113021211c4002870e8053021400d84df00ce098401486fd00de1bc2014c2a90476076c024878d035a1bb2002c453005200fc2588461000a09c413782c10192017c0dc414d85ba0b1208bc1170299036612681fd01b208a40f8420d840e1c9a105c2070e1907fe020805c83fb0b8412187a3040a03620f8c205058d036617082430966086c10e8029046e114424e878b03e2024c08f80d883ef016c37140ef853e03bc00941f584860c941ab82110f8107ce1b9837683db0e5c3b041e5829a002a0f1c39705da0c1a024c121012a08ec154804909a6114a021c04309821b7a015c02b0df5053615a82b705fa1e42001c361000503060a680c082ef08a40bb41e1845e1e5a03ac22f00e901c6117807083bf01b41ee41d58cd217c409e866083a7067c2e941cf8ef60f1a000c12100020d4a0e5c3710ec906f638a83150de106c63b4867c80df0064037404b88b6012a0d6c49103d901be17c827d03d9000603784c900021192030c3d3075d000e11c800300c105ce0ea81d302e501ae20085fb00d6184a096c12d0da61a5a0cfc74907da0f140314199821a1bda0c2c5c3006e18020c1c5fb0ea6185a0bfc653080618c208ac51d022a05fc20d84090dad05fe08a851d0d3e100434d417b8d121acc20186b682f31acc35b83f70d6905de11087d4825f1044097412d882604b20b8c2e502e103761c580dc829f1b240a786ca82eb0abc13a4081831202020a5c411029505ce124827e82d318341fd840d0c35055e0c3873901a5055636686cb07fa1a4a0a7c3f70d99052e20b841d0d4104c614c81310d9e106434b4131882610442058694825f107420286a4825b0fe4208869881e31834078860a8233072400941158a3a1d5436484030d2503ae1d680eb0c66046420586a2820f10542fd40818236055a03cc08100f103fe0e680fd85be1a4a07dc1a9068103e636482570d6503be0b3875f042102e608a80b880f70ab403d40ed855601ea070c1c90e6103660fe835a81af0774220849d020d02061268080813f046c3d0408185620cb4031407b8646085203cc24d0e8e018a005c00b050d01de00587e280eb002c26b407180161372036c00b0779018e005822a80c3134404f4045838610943ca402b84da00aa009c00b0c321f641f8401185a21862007c2090f65002e096800f00160a5c172800b001e0a5c21f804500260a740768010808b003c0058297040a035a01fc0290089002e01f806300c20a4c007800b00da0e74032822703ca068c0ad807a80db003c10c822706821c5c007820b007e018c03082930016068c0324063807e0a341458062807f002c03682250332023a008c00b00cd003e07e800f00c6095c38d8079077601dc0ff81bd0022002c03881a701f6036415d814f007d01c60f281df02d100fe04086f2801f01ac20780ef037a089c005800f043e078407e871b03ee095c14d828d0506004c03a84db0eda0c241ab803f017a038403885110a0215542a68553006e0d3c3744071880e06b4282857b0b2601c428b40e18ab615fc284851b0b2e06b4038c03702f201c407084e901f103f60f281e307a503be1e080fc810302f407781a5010103f61c783a281f70ec429240ef83ca077c24c40c382e609da03ac01303e610bc203844e80c7035c03a806303ca077c11f8397037a0c0a03ac07500c6086410f82590186035e10f82190fa1030e005871b047e0bac147877c80f30b8c2d082d90b3901d6031844f0602004c21783ff0e3601d4172843c80eb01d4031844f0602004c21783ff0e36086410f843104b101d6031844f0602004c21783ff057a1c6a031c01300ea01e40618061070e018c21581f305ca03ea061c06100f201d4172871b00c60a5c2cf858f03860dfc06181d900e604bc0a7836b0a320a3c142847e81870a5c0318011001606240c0825f066901e61dd80770712018203bc1e503c60bfa03ac31700e900f601e80fc80eb018403a82e5052d01d6215839e8027004c030c219043e0962009c567002615a403c856f07fe1c6c061817b02fe05d42a485030a6a10c414780610ad6157403b80750abe061428540c38ad2159c2b783ff0e36030c2a484310ad60df41d983a509ca12841e883330a3e068c0bb40c38ad2159c2b783ff0e36072c21b83a909ca13b423d848d03620ffc0e7813b0a3e06a429a838302a901e62b380c3002615a406b83f50846))) (q (q (ReplayFast.packedGroup 6 0x6e009801b07dd032e0c6810080f30c9403c80d705da06d2058c16901e102be2fe818307fe1802033c00700cd02ae134817e814f029c04a841508121b62035c6170c12102403540a7812a1a7c1fd869c810f0d941b1872880fb00843924047808e0704092403d8e2e043c06c402b84aa094c057825304aa00ac06c807f00a2021c09e8683014a176a015c03d04aa01441298057005603940c78034805701f401585a50156171203ec07d005602c405385dc807b0954129803d015f1aac057868881870334077403d84aa094c1178057004200f4341866101861a2c20b80cb028e10fc34681330c5e1c7c1978685019a02ca065c25504a600f4341802100ae08bc061868b082e1984065868703da1a1406e862f02660cc41b4834909a9037601e82530042015c11782550d06030c34584170352075c33b40cb86a2038c06c81330c5e06a433b874309c6130c3e5830f0d0a0b9c0668498818719840a0868701b20d44099862f01861a34096868f080a032c3e583950d09032e26384fb03760ee40d0867e8187050406c81330c5e1a1c05980bd0196033433b868507160cbc0d7403d84aa094c11781390cc600f433380d90276187c06180b30276187c20e80bd0196033432f866502de0e2c06e8153065e0d8423c866d098613dc096872b0cde057416e83e68187036409d861f0cc6107433581490166187a01ec25304aa04e4331841d00ae039c0a0866b0186048401e80b10b650486090813b0c3e052605e80cb0ece197a061c13904a6015c0a0866b01ce0954331841d087e036409d861f0352197c3b380c3017a00f42d94139827203620a3c0a9087e048203fc1d5028e01fc3444147826e04e42f9414181ce064401a41358b8200dc2ff41158b7a00dc2fb411384ae045207dc5b10b5604f42d34065863e08d40324035806a03ea077c03501dd017e088805e80bb044c02e408387ea020a098c33f03c903b60de80ec808f059c023408b89c2022a096c421077d0246048876a825703240f7412981920ca206bc11106ad006e120801a808308d406b400980120562000c0410001028e05180008097012c000405f80be000202cc0590edd049e1eb8000824b116400040e181c20002007c00f000100f602c803c824701640b240c580b2031203ac0750001048602c8722823b1f740004105820a000208bc7b30001026604c8000812f025c000402d805a0002050c0a10001044e3dc800080ab0154000404f809e0002088c251000104260958000820704a4000410180b2076207dc059020503be02c81008137026c000404d809a0002028c0510001014e029800081db016437e40d980b21bfa064c245000100be0178000808f06fc0e18047075502e602c81630ee500fe01f8000816b05243e181b68167016408e40478656011a048c0010566026c0e28090815b05e405686bd07fe1ae2056c3f908161aea054c131029602a420a840d0d3502a60a5869d08361b5204ac12d02a90126000825100920eec196835c80b301640004093833a022202bc00100ae1b8a042c24b0001020e00980ea80ff04d43024065821e0192031c36501050186170860880bf03bc0bb83130f92003a02dc06d08dd012e122806280930e3c1ee404786360d6201fc3d9007d01061228255033d00fe3d380748067071c0094025804a174a018c6170c260fdc30a402b8b761a0c05485da8053098c1328446804b17441fb85ce800300043754023841a1c9200ec20b0e09006e15883c300c500161f086168003006c38b8023004a0074179800500b61c6437f823d06c20002012c7050052009401180350036001438b86ff0e321c443b8870d091e114c265873d00621bca014c05b00450096011805b00360014015871d00921c0a011c02100461b8c01280b3047a0c7401987050e2200a422d8127008d00ce002802100661c1401f870c80670acc120820904f600cc042403f804602cc18e823d03b61b8c12082e1007e124402082150556005c22482c3040e074405a81e900fe0bd413981cf06bd01061598453093e12bc049833705ae1c34136835e807f1b8c059823d08a212bc04982e10482008401f87050e1a0acc10387a2807f0b8419b40238e2e006e002801b0e22018401f87a48037018437f87190036012c092845308da008418a86ee8037012c030823d0082008c37c8125012a115c25b811b015a1c2c1ec82170035012e030802b8172076c154823d0642025402f804b044600ac36e40b983b60aa411e812508a60c8410a40618166049c11e822f01720b0c170805b00c20fa43d5804708a6115422684830e1a08f437180c90e0902e605c87108193124c0ee8017040e02d40af835f03a203b40f482e900fe09ca05cc3210172017c063c0210e0902e604a80b90552016c02586de81730c84093823d02e2016c06386e7012a02e2063c171047a0094023845708b612dc014823d012a02b4010870a817302b425d845b021102d610381ea8167001438c403386ea08242458033048209ec170878f05aa07241f782a509e60a8a025c12700960442056c2a905b5021e2eb8603015617ca042c319040101be0e980370c2d0186107806080cb11740918361099e11dc2218737028212b417980b2802b03d400a844d08c6031c3eb4061845a12ca002c0210009017e11d834d005101760b980608087) (ReplayFast.packedGroup 6 0x69c0d2800700320fd40f9800500b200540c4803d01a60e5c02d83dd07760042003c001000e0694002811b001202043cf80128013001400080c90261001e0028039000e08a4002811b045e0d12003c00502360024003805701b208bc01080c900020f6c1fa800b0096055c1938113001a1cbc082871906c600740bd400d813e0012003c22f00ae032400083f50ed60c2c00d800701aa05d40054009800a046c00083db07aa0fd403a8325036a08bc0ba805e800b0014088800107ea00340d0802300ea00bc0048025008d00260028001001a06840118075005609741ed83d506f200bc19f83f5096a0d5401682f100120262017c0db00a20222015c005004600340008325034206a4012802b01b6096c08484f300d100ae03a811100020fd40238071096900960268088804702cc006c00d007a0014088800107ea01d40da832507b6008c01280470e820134176808a804b00041fa81270969008e0028021045e00041ed80790045003600283f5001a00c4019802f004a06d4192822f00fa136c06b4025800a00bc02b811100020fd40f9801907ba077c0248783078200ac027810301ae06ac06c80bb028201dc012403380620084002800107ea0eec1ee8071004500c6006800107ea0e6c1c781ab005e049c3ae402f815618d432d84190cad00361fa8001033a008400280e900460064006838f002a09aa006c001000a00841fa819d01d2008c0228111002200340ef4023836a078c0fa401184aa08c2006c3f5004200043de819d01d2011405c81a506f60e64006809702da06240c580110cb6193c313809d0bdd004600880230b5a18a405a863a804705f423c847b090a13940db85a901a218aa008c6230c4a033c0db400d81260002002c05701b200340088033005e008c01881cd028611cc38c800508da03b2018c02f0066003400880230332043400286f0805f00cc018802f001a00441b1819902520d8c0108001039a00d4384800107b60fd401b85e30bde0ffc0ca85ea806f00040d3833f015e17e414681e70be900d62f981a70bc900ce3d780d880630034008825701b21ebc053806b000100be00683f5004200043de80d9014e1ebc3f38610804b02cc01e80fb006e178c2f784070bd1004e06480128047003406c80a70f5e0b7c030401387ea004a00cc00107ea072a009c05900e60152008c00107ea0242006c0ef00ad0006000800d03120fd4080800700ad003600c87170022015c00680130001004600c8057002203640e6802100460074012401981b2073400c402380ae004406c81cd0042008c38e83630f0a03fa009c79301860782008c00d00ae032400083f5005e00c4075801b01c2004c00880a88037067c050801a80630504051402580ae00041fa80310eda00941a140318152095c3c2868d08161a2a012c11b01dd003602b802100020954129802b01520504082801c800f059c0b080348003015c006800701520b840068255000e03ac1fa80c90066095c04180530002049406c807f00420072006c1270019004612b82cd022d003603180d907ea0fcc02b8007001a029c3d78030801b004406483f500c60094060800d00a9018e01281e1033600440444025807a036438b800706ca0f3c01281c30062015c07a86550daa068c0d84025879e0d9402b83f5024602e40b5802508e613fc031841f01ea06c2012c3cf06ca132c19c401180ae001c0088053004a00c4028806701b6029a033c06f01b100960088053000e009401b82570159009602983f500b2062c0288025011e16d42db83f70b71014e02983f5059e095408c4011800e004416f805100ce19d404786ca80cf0fd402c818b00ce00dc02880870ce603e4047c13701b1021e205814f08160fd402c81810316019c01b816d0382014c02886ab0cf619c407b80df0c8e066c1298681002606cc3df82d308f20c44362406780ce17342e5840b0b91019e03385d5082e1742033c411081a173a008c00701620fd40e0801101361d740474015831a0162003c015000e019c06e80fc80cf015c14d80d9039a0332023c0e100220152003c00707ea032c0648046802b001c06483f5002a011c065401581b2001c033805707ea01bc0f0879300ea0c9408582f300fa136c06b81770e8205d4165811f0de61ebc05f8205002a11d40e6813e80fb0fa4141800e80df0d9438b4067845e094c12a802b01b20d94033807d041a015a033c057022e0a2416f81cd0229001e003822f00ce001c12a806f0c12038c30a80c5020d01be003825304aa015c03786cb0d5600dc2e48295057e1b02037c00701ba0fd4037869d031a01642ef406f80ae0fd41fd806f005600dc2df829505721a42037c18d018a016405285e080cf021c06c400781920fd404a8007051a0a6c03780c10382019c02a406f84ae015c06483f505c20a6c0cf806e800f025406483f5000e03040e181c100aa015c06c83f5032a061c1c884f50f5e029c071c6170c2a0fec3044007800e029e06c83630e31001e04a80c907ea029c08e819f01420a44003829d059103760e680d8812b03241fa80cb00360374053812f012903761fa80c90036032c02b825705c20a6c037c0d901ba038c07283fd00de1ada072c5d10d6a00dc30a40e3882604f4203861c81bb095c02b80cd01ba06141fc813481bb1a341fc868e819b1e142df80370bf5)) (q (ReplayFast.packedGroup 3 0x192001c70d0003036400080850e220aa4051830d000e000c38c4001841200140004007800e049c38840078e2e00040958205018e005c0b8870d01b20b94154823305ba001c2258449092612740f481eb02be0bcc1748009017a03d40778609008200fc38c4009818e09940ed82fb097e01ec01440078e2e00040958205018e05c43868027002e036439f803b0de603cc01c809e800b003c13c82e500b9000638d8007000a00041fa800907ba0e643e7400981b2001c00480c9000201b412a806f01fd0026003801907ea00040f98005034a069c0ce80c90012002c02d821b0119002e3cf80d3028a0152004c0c90002) (q (ReplayFast.packedGroup 2 0x1c00b81db040e1c441548233000a010c0f540058466081c01381db000e002424f81f904de07ec00b844b00760b74154834b05ee001425183cd092d00261548789000d0016130800704660aa40ed878d000e036426286f3089202dc0e84003824e076c06c80070006081c38c82030de61c44154801f02b6) (ReplayFast.packedGroup 0 0x57018e049c00180010e1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11880 : (runProg 5 (evenMask 217) (s11880,get4 s11880 0) p11880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h46 h52 h70 h72 h80 h85 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u16 (R u14 Z675 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z684 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z686 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z687 14) 16) 46)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6085 u6 6) u52 52) u70 70) u116 116)
  have u89 := (R (R (R (R Z6086 u6 6) u52 52) u70 70) u116 116)
  have u59 := (R (R (R (R Z6087 u6 6) u52 52) u70 70) u116 116)
  have u123 := (R (R (R (R Z6088 u6 6) u52 52) u70 70) u116 116)
  have u74 := (R (R (R (R (R Z6913 u6 6) u10 10) u52 52) u70 70) u116 116)
  have u77 := (R (R (R (R (R Z6928 u6 6) u13 13) u52 52) u70 70) u116 116)
  have u21 := (R (R (R (R (R Z6967 u6 6) u52 52) u70 70) u85 85) u116 116)
  have u94 := (R (R (R (R (R Z6988 u6 6) u30 30) u52 52) u70 70) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have good : Claims4 f s11880 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1813,Z3270,Z5372⟩,⟨(R (R Z589 u10 10) u44 44),(R Z2222 u123 123),Z3572,(R Z5689 u120 120)⟩,⟨(R Z1038 u116 116),Z2586,Z4080,(R (R Z6979 u6 6) u70 70)⟩,⟨(R u91 Z1421 91),(R u57 Z2949 57),Z4652,(R u91 Z1421 91)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u101 Z1895 101),Z3291,Z5429⟩,⟨Z770,(R u108 Z2273 108),Z3645,Z5750⟩,⟨(R u21 Z1151 21),(R u37 (R u21 Z2716 21) 37),Z4344,(R (R Z7683 u52 52) u116 116)⟩,⟨(R u94 Z1535 94),(R u121 Z2982 121),Z4728,(R u94 Z1535 94)⟩⟩,⟨⟨Z300,(R u104 (R u101 Z1986 101) 104),Z3319,Z5480⟩,⟨Z896,(R u46 (R Z2350 u38 38) 46),Z3780,(R Z5798 u120 120)⟩,⟨(R Z1224 u8 8),(R Z2800 u120 120),Z4476,(R Z1224 u8 8)⟩,⟨(R u91 Z1585 91),(R u121 Z3138 121),Z5010,(R u91 Z1585 91)⟩⟩,⟨⟨(R u74 Z499 74),Z2117,Z3489,Z5532⟩,⟨(R u27 Z945 27),(R u108 (R u104 Z2466 104) 108),Z3854,(R (R Z6726 u6 6) u70 70)⟩,⟨(R u91 Z1379 91),Z2863,Z4564,(R u91 Z1379 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3219,(R Z5309 u120 120),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u108 (R u104 Z1849 104) 108),Z3274,(R Z5399 u120 120)⟩,⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),(R u108 Z2259 108),Z3593,(R Z5713 u120 120)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2592,Z4120,(R (R Z6999 u6 6) u70 70)⟩,⟨(R u91 Z1425 91),(R u57 Z2953 57),Z4672,(R u91 Z1425 91)⟩⟩,⟨⟨(R u1 Z101 1),(R u101 Z1901 101),Z3297,Z5445⟩,⟨(R u16 Z784 16),(R u46 (R u37 Z2278 37) 46),Z3670,Z5767⟩,⟨Z1193,(R u101 Z2734 101),Z4364,(R (R Z7849 u52 52) u116 116)⟩,⟨(R u94 Z1544 94),(R (R (R Z3077 u44 44) u52 52) u59 59),Z4954,(R u94 Z1544 94)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u101 Z1996 101),Z3351,Z5491⟩,⟨Z908,Z2406,Z3810,(R Z5847 u120 120)⟩,⟨Z1232,(R Z2805 u120 120),Z4516,Z1232⟩,⟨(R u91 Z1598 91),Z3155,(R Z5038 u120 120),(R u91 Z1598 91)⟩⟩,⟨⟨(R (R u74 (R Z508 u73 73) 74) u78 78),(R u108 (R u74 Z2158 74) 108),Z3512,(R Z5547 u120 120)⟩,⟨(R u91 Z973 91),(R u57 Z2490 57),Z3861,Z6854⟩,⟨(R u91 Z1388 91),(R (R Z2885 u40 40) u52 52),Z4580,(R u91 Z1388 91)⟩,⟨(R Z1734 u38 38),Z3246,(R Z5323 u120 120),(R Z1734 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u104 Z1857 104),Z3278,(R Z5404 u120 120)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u108 Z2263 108),Z3632,(R Z5721 u120 120)⟩,⟨(R u21 Z1102 21),(R (R Z2619 u52 52) u59 59),Z4272,(R (R (R (R Z7027 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u91 Z1429 91),(R u121 Z2974 121),Z4692,(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1937 101),Z3306,(R Z5460 u120 120)⟩,⟨(R u16 Z796 16),(R u101 Z2316 101),Z3743,Z5782⟩,⟨Z1202,Z2766,Z4416,Z1202⟩,⟨(R u27 Z1560 27),(R (R Z3100 u116 116) u123 123),(R Z4962 u120 120),(R u27 Z1560 27)⟩⟩,⟨⟨(R u72 Z334 72),(R u101 Z2000 101),Z3382,Z5501⟩,⟨Z930,Z2424,Z3820,Z5851⟩,⟨Z1307,Z2813,Z4532,Z1307⟩,⟨(R u94 Z1634 94),(R Z3180 u30 30),(R Z5052 u120 120),(R u94 Z1634 94)⟩⟩,⟨⟨(R u27 Z522 27),Z2188,Z3525,(R Z5568 u120 120)⟩,⟨(R u91 Z982 91),Z2537,Z3868,(R (R Z6954 u6 6) u70 70)⟩,⟨(R u27 Z1396 27),(R u121 Z2932 121),Z4596,(R u27 Z1396 27)⟩,⟨Z1761,(R Z3260 u123 123),Z5330,Z1761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1890 101),Z3282,Z5415⟩,⟨(R u77 Z764 77),(R u108 Z2267 108),Z3639,Z5737⟩,⟨(R u94 Z1136 94),(R (R Z2642 u116 116) u123 123),Z4308,(R (R (R (R Z7032 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u94 Z1527 94),(R u121 Z2978 121),(R Z4712 u120 120),(R u94 Z1527 94)⟩⟩,⟨⟨(R Z163 u8 8),(R u37 Z1972 37),Z3313,Z5473⟩,⟨(R u65 Z866 65),(R u46 Z2341 46),Z3756,Z5786⟩,⟨Z1210,(R Z2777 u38 38),Z4448,Z1210⟩,⟨(R u27 Z1570 27),(R u57 Z3118 57),Z4978,(R u27 Z1570 27)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R u104 Z2058 104) u120 120),Z3388,Z5506⟩,⟨Z934,Z2435,Z3830,(R Z5871 u120 120)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z2854 u120 120),Z4548,(R u94 (R u74 Z1345 74) 94)⟩,⟨(R Z1657 u80 80),(R u94 Z3199 94),Z5213,(R Z1657 u80 80)⟩⟩,⟨⟨(R u91 Z557 91),(R u108 Z2198 108),Z3563,Z5616⟩,⟨(R Z1013 u52 52),Z2560,Z3881,(R (R Z6972 u6 6) u70 70)⟩,⟨(R u27 Z1400 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4620,(R u27 Z1400 27)⟩,⟨Z1787,Z3266,Z5367,Z1787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1814,Z3271,Z5375⟩,⟨(R u108 (R u74 Z595 74) 108),(R u108 Z2255 108),Z3574,Z5710⟩,⟨(R Z1040 u116 116),(R Z2588 u116 116),Z4084,(R (R Z6980 u6 6) u70 70)⟩,⟨(R u91 Z1422 91),(R u57 Z2950 57),(R Z4660 u120 120),(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1896 101),Z3293,Z5431⟩,⟨(R Z775 u80 80),(R u108 Z2274 108),Z3661,Z5751⟩,⟨(R u21 Z1152 21),(R u37 (R u21 Z2720 21) 37),Z4348,(R (R Z7684 u52 52) u116 116)⟩,⟨(R u94 Z1537 94),(R (R (R Z3073 u44 44) u52 52) u59 59),Z4732,(R u94 Z1537 94)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R u104 (R u101 Z1987 101) 104),Z3326,Z5486⟩,⟨Z898,Z2382,Z3784,Z5805⟩,⟨(R Z1227 u8 8),(R Z2801 u120 120),(R Z4500 u120 120),(R Z1227 u8 8)⟩,⟨(R u91 Z1586 91),(R u121 Z3142 121),Z5011,(R u91 Z1586 91)⟩⟩,⟨⟨(R u74 Z501 74),(R u46 Z2122 46),Z3491,Z5544⟩,⟨(R u27 Z954 27),(R u108 Z2467 108),Z3858,(R (R (R (R Z6727 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u91 Z1380 91),Z2868,Z4568,(R u91 Z1380 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z3233 u59 59),Z5316,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u104 Z1851 104),Z3275,Z5400⟩,⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),(R u108 Z2260 108),Z3613,Z5714⟩,⟨Z1095,(R Z2593 u116 116),Z4216,(R (R Z7000 u6 6) u70 70)⟩,⟨(R u91 Z1426 91),(R u57 Z2955 57),(R Z4680 u120 120),(R u91 Z1426 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R Z1904 u69 69) 101),Z3300,Z5451⟩,⟨(R u16 Z787 16),(R u46 (R u37 Z2284 37) 46),Z3716,(R Z5770 u120 120)⟩,⟨Z1194,(R u101 Z2738 101),Z4384,Z1194⟩,⟨(R u94 (R Z1547 u78 78) 94),(R u108 Z3090 108),Z4955,(R u94 (R Z1547 u78 78) 94)⟩⟩,⟨⟨(R Z326 u5 5),(R u101 Z1997 101),Z3352,Z5493⟩,⟨Z920,Z2411,Z3811,(R Z5848 u120 120)⟩,⟨(R u72 Z1233 72),Z2806,Z4520,(R u72 Z1233 72)⟩,⟨Z1606,Z3158,Z5039,Z1606⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R u108 (R u74 Z2159 74) 108),Z3517,Z5548⟩,⟨(R u91 Z977 91),(R u57 Z2493 57),Z3862,(R (R (R (R Z6897 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u57 Z2923 57),Z4584,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z1735 u38 38),Z3251,Z5324,(R Z1735 u38 38)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R u108 (R u104 Z1862 104) 108),Z3279,(R Z5412 u120 120)⟩,⟨Z724,(R u108 Z2264 108),Z3633,(R Z5734 u120 120)⟩,⟨Z1108,Z2632,Z4276,(R (R Z7028 u6 6) u70 70)⟩,⟨Z1447,(R u121 Z2975 121),(R Z4696 u120 120),Z1447⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1969 37),Z3309,Z5461⟩,⟨Z830,(R u101 (R u77 Z2317 77) 101),Z3746,(R Z5783 u120 120)⟩,⟨Z1205,Z2768,Z4428,Z1205⟩,⟨(R u27 Z1564 27),(R u57 Z3106 57),Z4969,(R u27 Z1564 27)⟩⟩,⟨⟨(R u72 Z335 72),(R u104 (R u72 Z2050 72) 104),Z3384,(R Z5503 u120 120)⟩,⟨Z931,Z2427,Z3823,Z5852⟩,⟨(R (R Z1329 u25 25) u30 30),Z2829,Z4536,(R (R Z1329 u25 25) u30 30)⟩,⟨(R u94 Z1636 94),(R u94 Z3188 94),(R Z5053 u120 120),(R u94 Z1636 94)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z2193 u44 44) u59 59),Z3546,Z5569⟩,⟨Z989,Z2541,Z3874,(R (R (R (R Z6955 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u27 Z1397 27),(R u121 Z2933 121),(R Z4608 u120 120),(R u27 Z1397 27)⟩,⟨Z1762,(R Z3262 u123 123),Z5363,Z1762⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u101 Z1891 101),Z3283,Z5416⟩,⟨(R u77 Z765 77),(R u108 Z2268 108),Z3641,(R Z5747 u120 120)⟩,⟨(R u94 Z1139 94),(R (R Z2644 u116 116) u123 123),Z4312,(R (R (R (R Z7033 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u94 Z1528 94),(R u121 Z2979 121),(R Z4716 u120 120),(R u94 Z1528 94)⟩⟩,⟨⟨(R Z164 u8 8),(R u37 Z1973 37),(R Z3314 u120 120),Z5475⟩,⟨(R (R Z878 u85 85) u89 89),(R u46 (R u14 Z2342 14) 46),Z3757,Z5787⟩,⟨Z1216,Z2784,(R Z4456 u120 120),Z1216⟩,⟨(R u27 Z1571 27),(R u121 Z3132 121),Z5002,(R u27 Z1571 27)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R u57 Z2067 57),Z3390,Z5507⟩,⟨Z935,(R u46 Z2438 46),Z3833,Z5872⟩,⟨(R u94 (R u74 Z1350 74) 94),(R Z2855 u120 120),Z4552,(R u94 (R u74 Z1350 74) 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u94 Z3202 94),Z5258,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R Z560 u73 73),(R u108 Z2201 108),Z3564,(R Z5634 u120 120)⟩,⟨(R Z1014 u52 52),(R Z2563 u52 52),Z3884,(R (R Z6973 u6 6) u70 70)⟩,⟨(R u27 Z1401 27),Z2946,(R Z4636 u120 120),(R u27 Z1401 27)⟩,⟨Z1788,Z3267,(R Z5369 u120 120),Z1788⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1818,Z3272,(R Z5378 u120 120)⟩,⟨(R u108 (R u74 Z606 74) 108),(R u108 Z2256 108),Z3589,Z5711⟩,⟨(R Z1041 u116 116),(R Z2590 u116 116),(R Z4108 u120 120),(R (R (R (R Z6997 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u91 Z1423 91),(R u57 Z2951 57),Z4664,(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z89 1),(R u101 Z1898 101),Z3294,Z5440⟩,⟨(R u16 (R u14 Z781 14) 16),(R u108 Z2275 108),Z3663,Z5752⟩,⟨Z1158,(R u101 Z2729 101),(R Z4356 u120 120),(R (R Z7763 u52 52) u116 116)⟩,⟨(R u94 Z1539 94),(R (R Z3074 u52 52) u59 59),Z4927,(R u94 Z1539 94)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u104 (R u101 Z1988 101) 104),Z3339,Z5488⟩,⟨Z901,Z2401,Z3786,(R Z5819 u120 120)⟩,⟨Z1229,(R Z2802 u120 120),Z4508,Z1229⟩,⟨(R u91 Z1592 91),(R u121 Z3143 121),Z5014,(R u91 Z1592 91)⟩⟩,⟨⟨(R (R u74 (R Z506 u73 73) 74) u78 78),(R u46 Z2134 46),Z3495,Z5545⟩,⟨(R u91 Z967 91),(R u108 (R u104 Z2478 104) 108),Z3859,(R (R Z6728 u6 6) u70 70)⟩,⟨(R u91 Z1381 91),Z2874,Z4572,(R u91 Z1381 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3234 u59 59),Z5317,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u108 Z1853 108),Z3276,Z5401⟩,⟨(R (R u77 (R Z668 u69 69) 77) u78 78),(R u108 Z2261 108),Z3619,Z5715⟩,⟨(R u21 Z1096 21),Z2594,Z4256,(R (R (R (R Z7005 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u91 Z1427 91),(R u57 Z2956 57),Z4684,(R u91 Z1427 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u104 (R u101 Z1932 101) 104),Z3302,Z5452⟩,⟨(R u16 (R u14 Z790 14) 16),(R u37 Z2290 37),Z3718,Z5773⟩,⟨(R Z1196 u85 85),(R u101 Z2740 101),(R Z4408 u120 120),(R Z1196 u85 85)⟩,⟨(R u27 Z1554 27),(R u108 Z3094 108),Z4957,(R u27 Z1554 27)⟩⟩,⟨⟨(R u72 Z331 72),(R u101 Z1998 101),Z3353,Z5497⟩,⟨Z922,Z2414,Z3813,(R Z5849 u120 120)⟩,⟨(R u72 Z1235 72),Z2807,Z4524,(R u72 Z1235 72)⟩,⟨(R u16 Z1626 16),(R u46 Z3166 46),Z5040,(R u16 Z1626 16)⟩⟩,⟨⟨(R (R u74 (R Z510 u73 73) 74) u78 78),Z2170,Z3519,Z5549⟩,⟨(R u91 Z979 91),(R u121 Z2516 121),Z3864,(R (R Z6947 u6 6) u70 70)⟩,⟨Z1394,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4587,Z1394⟩,⟨(R Z1737 u38 38),(R Z3258 u123 123),Z5325,(R Z1737 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3280,(R Z5413 u120 120)⟩,⟨(R u16 Z733 16),(R u108 Z2265 108),Z3635,Z5735⟩,⟨(R u94 Z1132 94),Z2639,Z4292,(R (R Z7029 u6 6) u70 70)⟩,⟨(R (R (R Z1470 u13 13) u25 25) u30 30),(R u121 Z2976 121),Z4704,(R (R (R Z1470 u13 13) u25 25) u30 30)⟩⟩,⟨⟨Z141,(R u37 Z1970 37),(R Z3311 u120 120),Z5463⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u77 Z2320 77) 101),Z3752,(R Z5784 u120 120)⟩,⟨Z1206,Z2771,Z4432,Z1206⟩,⟨(R u27 Z1565 27),(R u57 Z3110 57),Z4976,(R u27 Z1565 27)⟩⟩,⟨⟨(R Z352 u69 69),(R u104 (R u72 Z2052 72) 104),Z3385,(R Z5504 u120 120)⟩,⟨Z932,Z2429,Z3828,(R Z5869 u120 120)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u30 30),Z2850,(R Z4540 u120 120),(R (R (R Z1330 u10 10) u25 25) u30 30)⟩,⟨(R u94 Z1645 94),(R u94 Z3193 94),Z5054,(R u94 Z1645 94)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2194 u44 44) u59 59),Z3547,Z5570⟩,⟨Z1001,Z2547,Z3875,(R (R Z6956 u6 6) u70 70)⟩,⟨(R u27 Z1398 27),(R u121 Z2939 121),Z4612,(R u27 Z1398 27)⟩,⟨Z1765,Z3264,Z5364,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1892 101),Z3284,Z5417⟩,⟨(R u77 Z766 77),(R u108 Z2269 108),Z3642,(R Z5748 u120 120)⟩,⟨(R (R Z1144 u70 70) u85 85),(R u37 Z2703 37),Z4320,(R (R Z7034 u6 6) u70 70)⟩,⟨(R u94 Z1530 94),(R u121 Z2980 121),(R Z4720 u120 120),(R u94 Z1530 94)⟩⟩,⟨⟨(R u72 Z184 72),(R u37 Z1974 37),(R Z3315 u120 120),Z5478⟩,⟨Z883,(R u46 (R u14 Z2345 14) 46),Z3763,Z5788⟩,⟨Z1219,Z2796,Z4464,Z1219⟩,⟨(R u27 Z1572 27),(R u121 Z3136 121),Z5005,(R u27 Z1572 27)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),(R u121 Z2096 121),Z3410,Z5508⟩,⟨Z936,(R u46 (R u16 Z2439 16) 46),Z3835,(R (R Z6719 u6 6) u70 70)⟩,⟨(R u27 Z1371 27),(R Z2856 u120 120),Z4556,(R u27 Z1371 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3205 u110 110),Z5270,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z565,(R u108 Z2203 108),Z3568,(R Z5648 u120 120)⟩,⟨Z1036,Z2574,Z3885,(R (R Z6977 u6 6) u70 70)⟩,⟨(R u27 Z1403 27),(R u57 Z2947 57),Z4644,(R u27 Z1403 27)⟩,⟨Z1791,Z3268,Z5370,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1822,Z3273,Z5381⟩,⟨(R u108 (R u74 Z607 74) 108),(R u108 Z2258 108),Z3591,Z5712⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z2591 u116 116),Z4116,(R (R Z6998 u6 6) u70 70)⟩,⟨(R u91 Z1424 91),(R u57 Z2952 57),Z4668,(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1899 101),Z3296,Z5442⟩,⟨(R u16 Z783 16),Z2276,Z3668,Z5760⟩,⟨(R u21 Z1164 21),(R u101 Z2732 101),Z4360,(R (R Z7791 u52 52) u116 116)⟩,⟨(R u94 Z1541 94),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4937,(R u94 Z1541 94)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u101 Z1995 101),Z3341,(R Z5490 u120 120)⟩,⟨Z906,Z2404,Z3789,Z5841⟩,⟨(R u72 Z1230 72),(R Z2803 u120 120),Z4512,(R u72 Z1230 72)⟩,⟨(R u91 Z1597 91),(R u121 Z3144 121),Z5020,(R u91 Z1597 91)⟩⟩,⟨⟨(R (R u74 (R Z507 u73 73) 74) u78 78),(R u108 (R u74 Z2147 74) 108),Z3508,Z5546⟩,⟨(R u91 Z971 91),Z2488,Z3860,(R (R Z6730 u6 6) u70 70)⟩,⟨(R u91 Z1387 91),(R (R Z2884 u40 40) u52 52),(R Z4576 u120 120),(R u91 Z1387 91)⟩,⟨Z1726,(R Z3236 u59 59),Z5318,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u108 (R u104 Z1855 104) 108),Z3277,Z5402⟩,⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),(R u108 Z2262 108),Z3620,Z5716⟩,⟨(R u21 Z1099 21),(R (R Z2616 u52 52) u59 59),Z4264,(R (R Z7006 u6 6) u70 70)⟩,⟨(R u91 Z1428 91),(R u121 Z2973 121),Z4688,(R u91 Z1428 91)⟩⟩,⟨⟨(R u65 Z127 65),(R u104 (R u101 Z1934 101) 104),Z3303,Z5454⟩,⟨(R u16 (R u14 Z793 14) 16),(R u101 Z2313 101),Z3722,Z5778⟩,⟨Z1201,Z2764,Z4412,Z1201⟩,⟨(R u27 Z1558 27),(R u108 Z3097 108),Z4960,(R u27 Z1558 27)⟩⟩,⟨⟨(R u72 Z332 72),(R u101 Z1999 101),Z3359,Z5498⟩,⟨Z924,Z2418,Z3816,Z5850⟩,⟨(R u72 Z1244 72),Z2811,Z4528,(R u72 Z1244 72)⟩,⟨(R Z1628 u30 30),(R u46 Z3172 46),(R Z5051 u120 120),(R Z1628 u30 30)⟩⟩,⟨⟨(R u27 Z518 27),Z2181,Z3524,Z5550⟩,⟨(R u91 Z980 91),(R u121 Z2529 121),Z3866,(R (R Z6949 u6 6) u70 70)⟩,⟨(R u27 Z1395 27),(R u121 Z2931 121),Z4588,(R u27 Z1395 27)⟩,⟨Z1760,(R Z3259 u123 123),Z5326,Z1760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1889 101),Z3281,(R Z5414 u120 120)⟩,⟨(R u77 Z761 77),(R u108 Z2266 108),Z3637,Z5736⟩,⟨Z1134,(R (R Z2641 u116 116) u123 123),(R Z4300 u120 120),(R (R (R (R Z7031 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u94 (R u77 Z1483 77) 94),(R u121 Z2977 121),Z4708,(R u94 (R u77 Z1483 77) 94)⟩⟩,⟨⟨Z161,(R u37 Z1971 37),(R Z3312 u120 120),Z5471⟩,⟨(R u65 Z859 65),(R u101 (R u77 Z2322 77) 101),Z3754,(R Z5785 u120 120)⟩,⟨Z1208,(R Z2776 u38 38),Z4444,Z1208⟩,⟨(R u27 Z1566 27),(R u57 Z3112 57),Z4977,(R u27 Z1566 27)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z2055 72) 104),Z3386,(R Z5505 u120 120)⟩,⟨Z933,Z2430,Z3829,(R Z5870 u120 120)⟩,⟨(R u94 Z1344 94),(R Z2853 u120 120),Z4544,(R u94 Z1344 94)⟩,⟨(R u94 Z1647 94),(R u94 Z3197 94),Z5198,(R u94 Z1647 94)⟩⟩,⟨⟨(R u91 Z548 91),(R u108 Z2197 108),Z3550,Z5598⟩,⟨(R Z1011 u52 52),Z2558,Z3880,(R (R Z6957 u6 6) u70 70)⟩,⟨(R u27 Z1399 27),(R u121 Z2940 121),Z4616,(R u27 Z1399 27)⟩,⟨Z1773,Z3265,Z5366,Z1773⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u101 Z1894 101),Z3290,Z5421⟩,⟨Z768,(R u108 Z2271 108),Z3644,(R Z5749 u120 120)⟩,⟨Z1148,(R u37 (R u21 Z2710 21) 37),Z4332,(R (R Z7035 u6 6) u70 70)⟩,⟨(R u94 Z1531 94),(R u121 Z2981 121),Z4724,(R u94 Z1531 94)⟩⟩,⟨⟨Z191,(R u104 (R u101 Z1985 101) 104),(R Z3316 u120 120),Z5479⟩,⟨Z894,(R u46 (R u14 Z2348 14) 46),Z3775,Z5796⟩,⟨(R Z1222 u8 8),Z2797,Z4468,(R Z1222 u8 8)⟩,⟨(R u91 Z1584 91),(R u121 Z3137 121),(R Z5008 u120 120),(R u91 Z1584 91)⟩⟩,⟨⟨(R (R (R Z429 u10 10) u13 13) u25 25),(R Z2112 u73 73),Z3432,Z5511⟩,⟨(R u27 Z941 27),(R u46 (R u16 Z2451 16) 46),Z3841,(R (R Z6722 u6 6) u70 70)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2857 u120 120),Z4560,(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3211,(R Z5308 u120 120),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u16 Z570 16),(R u108 Z2205 108),Z3570,Z5653⟩,⟨(R Z1037 u116 116),Z2585,Z3888,(R (R (R (R Z6978 u6 6) u52 52) u70 70) u116 116)⟩,⟨(R u27 Z1404 27),(R u57 Z2948 57),Z4648,(R u27 Z1404 27)⟩,⟨Z1812,Z3269,Z5371,Z1812⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11880 ok11880)
