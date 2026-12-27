import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 9297915703657241051164) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 129754385449040) (lf 7449731087) (lf 7449731087)) (node (lf 7449976913) (lf 8191237171017337569328) (lf 7449976913) (lf 7449976913))) (node (node (lf 1216014783430770703) (lf 878304192388087836) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094107701) (lf 8412616109902717845544) (lf 4094107701) (lf 4094107701)) (node (lf 16711950489) (lf 891820483057057800) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 8781641078763290329156) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 1135032463510175844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977645) (lf 8486511190180933402696) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 8117450176030667472910) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658083965)) (node (node (lf 55528088969251) (lf 1008908580776837178) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620096901296) (lf 1062947928685772826) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040457) (lf 1062934181703188506) (lf 6913040457) (lf 6913040457)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 792711602964119560) (lf 14430134419) (lf 14430134419)) (node (lf 8657707057) (lf 8707854091473201627184) (lf 8657707057) (lf 8657707057))) (node (node (lf 221203) (lf 878300894926897196) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 7379508371979579588652) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 130849266335752) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 9445723866517553774662) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120958896808090) (lf 954846693550620696) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021037) (lf 103366105989128) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976450695248) (lf 8191345238716696985614) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304224751841)) (node (node (lf 125906229436549) (lf 6346382606463792283672) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 1112497971423395888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 598057) (lf 8117360116132747804708) (lf 598057) (lf 598057)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 6641602572536254922782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 990876586591076360) (lf 134705007206597) (lf 134705007206597)) (node (lf 1859763) (lf 891816085681651772) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645553131524) (lf 1008913530995081268) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12416622761) (lf 9150485875051465343020) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 7305604285601620901902) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 1153052355081388112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 837756401773658142) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 140746078707720) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 8707601877799440515098) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 8264916047727113371672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 103359462211635) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501029) (lf 8707745998485074772004) (lf 8389501029) (lf 8389501029)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 138551552508028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751766673) (lf 7379472340983537303592) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101255893) (lf 882802288551657480) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 8781713131959281877052) (lf 16443547861) (lf 16443547861))) (node (node (lf 12349284502) (lf 963880284506996808) (lf 12349284502) (lf 12349284502)) (node (lf 138001394393243) (lf 8412616116499787612212) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 7231916388498450808846) (lf 1826911) (lf 1826911)) (lf 70927023726687)) (node (node (lf 1297071879068287000) (lf 837764098355052588) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362592317) (lf 1112511163281424398) (lf 4362592317) (lf 4362592317)) (node (lf 1099008066820014244) (lf 8781496940485470027802) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277077)) (node (node (lf 3959791651) (lf 6346391615862070296604) (lf 3959791651) (lf 3959791651)) (node (lf 1794255) (lf 990899682174271556) (lf 1794255) (lf 1794255)) (node (lf 7449927727) (lf 8781641061171104284708) (lf 7449927727) (lf 7449927727)) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 7822194192156302082076) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 140749501890640) (lf 16040845519) (lf 16040845519)) (node (lf 909361) (lf 891809488611885104) (lf 909361) (lf 909361))) (node (node (lf 96217938927759) (lf 1144021518205829148) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 8265096200508301541416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 1062957271447273480) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 9445732872617296904260) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361947) (lf 1144040762276560998) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311901) (lf 9150620998433449492552) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 9445615749340171108366) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658083905)) (node (node (lf 55528894308389) (lf 1008911879311720512) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 806241101328810020) (lf 1630403) (lf 1630403)) (node (lf 843817) (lf 8707854079378573721626) (lf 843817) (lf 843817)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 9150449837458353291292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 78070694395912) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 8781650074967428808752) (lf 2056437) (lf 2056437))) (node (node (lf 945853788618670227) (lf 900827139401121836) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 1071977664975962120) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419804) (lf 8781713137456840015942) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4228112411) (lf 1116976280136253464) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472885) (lf 108863664209928) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821469) (lf 8707863079980758712334) (lf 17248821469) (lf 17248821469)) (lf 1157564759124410560)) (node (node (lf 8412526037914533249156) (lf 7822122132363240767512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 135801497845808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 9445525689442251440164) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 107212585435160) (lf 2617368583) (lf 2617368583)) (node (lf 3288719401) (lf 8264916051025648255006) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 1153006175592333320) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 990895278289190972) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 900827140340645946) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 9371954890327439704108) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 8781343811501069385742) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224522429) (lf 8781713149551467921500) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552459926) (lf 783718703803252776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 693632415926796302) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 7305703371390492999706) (lf 130307497681093) (lf 130307497681093)) (lf 3260681)) (node (node (lf 31338833158153) (lf 8264925054926368129048) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 999902483382517820) (lf 4899512329) (lf 4899512329)) (node (lf 139104127639781) (lf 8117459195324550135844) (lf 139104127639781) (lf 139104127639781)) (lf 3293509))) (node (node (node (lf 11611021445) (lf 878300893584719896) (lf 11611021445) (lf 11611021445)) (node (lf 864788446912544912) (lf 6641611585233067819048) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101255881) (lf 999895880608120840) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 8117459212916736180292) (lf 1040503) (lf 1040503))) (node (node (lf 10404368998033204142098) (lf 1117002671837872200) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 9298023806540972556346) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 52232909938719) (lf 8707655914397899292686) (lf 52232909938719) (lf 52232909938719)) (lf 141304358985951)) (node (node (lf 1297089473536049176) (lf 1135001673762045996) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362543153) (lf 1112519959374577678) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 8117450182627737239578) (lf 6912794663) (lf 6912794663)) (lf 3195163)) (node (node (lf 1342130966965370924) (lf 8264852999531353325596) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925339) (lf 1071964475467087940) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 9445804912619148918820) (lf 140203773485287) (lf 140203773485287)) (lf 3342675)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195245) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12684992677) (lf 7084333436405832597532) (lf 12684992677) (lf 12684992677)) (node (lf 6510223433) (lf 1112519964609069148) (lf 6510223433) (lf 6510223433)) (node (lf 893009) (lf 8781541988576371720240) (lf 893009) (lf 893009))) (node (node (lf 927828394321764486) (lf 878307491057238046) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675520925874) (lf 9371954888128416448552) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 990900775847247880) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 990900775847329862) (lf 17114816747) (lf 17114816747))) (node (node (lf 499741) (lf 711652313672171544) (lf 499741) (lf 499741)) (node (lf 95507501207548606221221916) (lf 98415820259336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338141) (lf 8707754993589701623822) (lf 6510338141) (lf 6510338141)) (lf 8658034785)) (node (node (lf 88255274414894044026257412) (lf 1008916277358231624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 98417297195044) (lf 55531042054213) (lf 55531042054213)) (node (lf 991333) (lf 8781650062872800903194) (lf 991333) (lf 991333)) (lf 3309867))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 131404458762415) (lf 9298059818845317169180) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852433477) (lf 1071934784021839880) (lf 7852433477) (lf 7852433477)) (node (lf 2056439) (lf 9445804919216218685488) (lf 2056439) (lf 2056439))) (node (node (lf 5704687635) (lf 1144021519279570988) (lf 5704687635) (lf 5704687635)) (node (lf 2023591) (lf 7379562415175108132908) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 1153043558988234760) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792886373586534460) (lf 1062970465587003472) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6375596047) (lf 774704907478728732) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971869) (lf 120958292295688) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 9445795893325266255886) (lf 15504023779) (lf 15504023779)) (lf 1157563659344150720)) (node (node (lf 6912598055) (lf 6346391613663047041048) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 1112511165563125808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 8191201135623248773156) (lf 16040960235) (lf 16040960235)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 107214464483380) (lf 13355835527) (lf 13355835527)) (node (lf 11215908654132681343016) (lf 7084387480700872769566) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038163) (lf 891802890870751240) (lf 14967038163) (lf 14967038163)) (node (lf 7852433461) (lf 1153024867290447932) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 8264979113515059462196) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 7231862345302922264590) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 9445795937305731367006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2080612377) (lf 900812294115098664) (lf 2080612377) (lf 2080612377)) (node (lf 17114341567) (lf 882803942785318926) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 8707655920994969059354) (lf 134706081079461) (lf 134706081079461)) (lf 3211535)) (node (node (lf 101716705222821) (lf 9297969744653746339864) (lf 101716705222821) (lf 101716705222821)) (node (lf 647235) (lf 1153024870713393212) (lf 647235) (lf 647235)) (node (lf 130307833233580) (lf 9445624768634053771300) (lf 130307833233580) (lf 130307833233580)) (lf 3227975))) (node (node (node (lf 10470162564) (lf 1008889885857701912) (lf 10470162564) (lf 10470162564)) (node (lf 483379) (lf 7379508369780556333096) (lf 483379) (lf 483379)) (node (lf 15101239497) (lf 882808885621522440) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 9445624786226239815748) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1135023667417153620) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 8265042170506912530496) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 846754800640425998) (lf 140202833862875) (lf 140202833862875)) (lf 140203773386943)) (node (node (lf 319523) (lf 1135002773273673774) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 846775146571595802) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 891797393983979546) (lf 131407143297191) (lf 131407143297191)) (lf 3326235)) (node (node (lf 3288703013) (lf 6641584557038233780252) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 990900781685899334) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696983758) (lf 8117414165925346115632) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 1062952877965025444) (lf 9297969746852769595420) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 1112519965682810988) (lf 14430150867) (lf 14430150867)) (node (lf 7315529777) (lf 1062946276331094064) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456911) (lf 1026927928699289640) (lf 11879456911) (lf 11879456911)) (node (lf 1515699) (lf 7084333445201925619756) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 1153030364848504840) (lf 8255168603) (lf 8255168603)) (node (lf 16846119099) (lf 1153030364848586822) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684861595) (lf 810731505474502680) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 98417296834568) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 999877188910710798) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002337)) (node (node (lf 125906229436579) (lf 1026943870007279712) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 846775148047990832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8120999977) (lf 6936768495413189017636) (lf 8120999977) (lf 8120999977)) (lf 3211569))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 855780697969049742) (lf 9371954881531346681884) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785989) (lf 846761396367736840) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 8191237177614407335996) (lf 2056419) (lf 2056419))) (node (node (lf 5704687645) (lf 837768491234181172) (lf 5704687645) (lf 5704687645)) (node (lf 8120639541) (lf 9298023798844391161900) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 6051225688587089690638) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 1071978764487606352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076311) (lf 900805697045331996) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 129754385448968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 7305649328194964455450) (lf 15772442787) (lf 15772442787)) (lf 3260675)) (node (node (lf 15503532199) (lf 6641602569237720039448) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 1153057306105086000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 7305793448880598712356) (lf 16846282987) (lf 16846282987)) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 109964250185800) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318524493969) (lf 9372080983420424912926) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430036119) (lf 1062939679260966920) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 9445723861019995635772) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 1116999922857476160) (lf 14429642887) (lf 14429642887)) (node (lf 4228341787) (lf 8265006135112823734324) (lf 4228341787) (lf 4228341787)) (node (lf 1008927827197329564) (lf 8191093037137563779086) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513899808129212)) (node (node (lf 6510092319) (lf 1116985076229275688) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 1112510063769780238) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 7305757414586021543962) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326223)) (node (node (lf 101166882300070) (lf 7822284261949826400280) (lf 101166882300070) (lf 101166882300070)) (node (lf 876611) (lf 107757508788275) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 1071946878650286116) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 7379562412976084877352) (lf 1532083) (lf 1532083)) (node (lf 14295834777) (lf 999902477677985800) (lf 14295834777) (lf 14295834777)) (node (lf 17249018101) (lf 1071964470836330564) (lf 17249018101) (lf 17249018101))) (node (node (lf 837756402579759250) (lf 1135030264486920288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33539064504349) (lf 9371954901322555981888) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 8781496933888400261134) (lf 140202699612375) (lf 140202699612375)) (lf 9445881518900173848766)) (node (node (lf 15235080355) (lf 1026919680751468596) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 135800021450778) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720617126) (lf 8781541976481743814682) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277089)) (node (node (lf 7315234853) (lf 7822176177757792567324) (lf 7315234853) (lf 7315234853)) (node (lf 7449731143) (lf 120958292295760) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 9445579739234849751088) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 6641602571436743295004) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972615) (lf 135805524607056) (lf 14966972615) (lf 14966972615)) (node (lf 7449976881) (lf 8707746005082144538672) (lf 7449976881) (lf 7449976881))) (node (node (lf 9961593105864873598982) (lf 878307490923020316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825639461) (lf 8486403086197690269736) (lf 3825639461) (lf 3825639461)) (node (lf 16711753881) (lf 107757508788232) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 9445723865418042146884) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1144039662764933220) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 9150593976835685220424) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 8191237152325639897102) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658083961)) (node (node (lf 55528894275619) (lf 1026922979286351930) (lf 55528894275619) (lf 55528894275619)) (node (lf 565315) (lf 1112518860668239898) (lf 565315) (lf 565315)) (node (lf 6913040425) (lf 1071941381092147226) (lf 6913040425) (lf 6913040425)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 7822284264148849655836) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 846754799297871880) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 8781641067768174051376) (lf 1007733) (lf 1007733))) (node (node (lf 679955) (lf 837764093187670060) (lf 679955) (lf 679955)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 140746078945288) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 8707863110767084290118) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1302559) (lf 963853892805378072) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 103362079457288) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321437) (lf 8707854072781503954958) (lf 15101321437) (lf 15101321437)) (lf 141304224751809)) (node (node (lf 6641602578041397330052) (lf 6641530511643681980440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 96762392371248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8120770601) (lf 8191147092427720228900) (lf 8120770601) (lf 8120770601)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 6862963501421172195358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 999883785980035080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 8117459208518689669180) (lf 1728691) (lf 1728691))) (node (node (lf 10182981059645553180676) (lf 1135014320561684532) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12416622745) (lf 9298113870836938735660) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726983196) (lf 693632413309550606) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719037) (lf 8707863122861712195676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365592719) (lf 864777999537930270) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 140746079264776) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 8781388854094412939290) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 1384489) (lf 8412490000317058220056) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 103366106153020) (lf 4899528713) (lf 4899528713)) (node (lf 7315693613) (lf 8781532974780047196196) (lf 7315693613) (lf 7315693613)) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 139651064135806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106114751733905) (lf 8264916056523206393896) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150857) (lf 891809487940616200) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 9445795918614033694780) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 8486403092794760036404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 7305703364793423233038) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966)) (node (node (lf 1297089471254331416) (lf 864785696119324716) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362575921) (lf 1062947927880466446) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 9445579727140221845530) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 3959808035) (lf 6420178592157042720796) (lf 3959808035) (lf 3959808035)) (node (lf 1925327) (lf 999906881429028932) (lf 1925327) (lf 1925327)) (node (lf 8523735087) (lf 9445723847825856102436) (lf 8523735087) (lf 8523735087)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 8264916049926136627228) (lf 12685025453) (lf 12685025453)) (node (lf 14966972559) (lf 140754065293392) (lf 14966972559) (lf 14966972559)) (node (lf 8657952849) (lf 8117459201921619902512) (lf 8657952849) (lf 8657952849))) (node (node (lf 113810124972175) (lf 878296495940796446) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447589) (lf 9298113868637915480104) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117010369560772760) (lf 1071964470836232200) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980599019) (lf 8781713136357328388164) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878299) (lf 1135043458626453624) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 9372063005305799114848) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 891790796914212878) (lf 1843297) (lf 1843297)) (lf 8658067577)) (node (node (lf 88253503491431971867082756) (lf 1026926277821235264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 882803944261713956) (lf 1728707) (lf 1728707)) (node (lf 8121016393) (lf 8781641055673546145818) (lf 8121016393) (lf 8121016393)) (lf 3195179))) (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (node (lf 97318524477583) (lf 9298023790048298139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933445) (lf 990869989521211400) (lf 5704933445) (lf 5704933445)) (node (lf 2007267) (lf 9445732861622180626480) (lf 2007267) (lf 2007267))) (node (node (lf 3556974611) (lf 1008913530458210348) (lf 3556974611) (lf 3556974611)) (node (lf 1564823) (lf 7379535393577343860780) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 1153042459476590600) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419772) (lf 9445795924111591833670) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6375596059) (lf 1134990678645768216) (lf 6375596059) (lf 6375596059)) (node (lf 106115557073053) (lf 135802974158856) (lf 106115557073053) (lf 106115557073053)) (node (lf 140752589668572) (lf 8781650056275731136526) (lf 140752589668572) (lf 140752589668572)) (lf 9482770506747171569856)) (node (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 990890336124108848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 7305757420083579682852) (lf 893035) (lf 893035)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 107212988088350) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 9297933719155262193694) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672326) (lf 792723697592205320) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131061) (lf 999902477678149692) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 1008913531397734458) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9298185928430976794668) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 9445426598155821203470) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 9445795936206219739228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459918) (lf 810740301567524904) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 806234502782550030) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 792718202181648410) (lf 130307497681061) (lf 130307497681061)) (lf 3293449)) (node (node (lf 2751766537) (lf 6862999526919656341528) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 1062952878165819452) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 8191246171619522560036) (lf 139104127639725) (lf 139104127639725)) (lf 3342661))) (node (node (node (lf 11611119761) (lf 878304192119652376) (lf 11611119761) (lf 11611119761)) (node (lf 864788446912512144) (lf 6862972514117985091624) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101255833) (lf 1062946276330831880) (lf 15101255833) (lf 15101255833)) (node (lf 974951) (lf 8191246189211708604484) (lf 974951) (lf 974951))) (node (node (lf 10404369013426501156891) (lf 1135017070347386952) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 8412616119798322495546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 8781442890692871716878) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647)) (node (node (lf 1297089473536032792) (lf 810743600102408238) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575993) (lf 806234503587856410) (lf 8657575993) (lf 8657575993)) (node (lf 61029808365639) (lf 8707745992987516633114) (lf 61029808365639) (lf 61029808365639)) (lf 3244315)) (node (node (lf 1342130966965354530) (lf 8412426952121298173980) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128657491869890) (lf 1112519962998456388) (lf 128657491869890) (lf 128657491869890)) (node (lf 131407411994799) (lf 7231970450385677025328) (lf 131407411994799) (lf 131407411994799)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 7084360458003596869660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076936) (lf 1062971569863491678) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 892977) (lf 9445624775231123537968) (lf 892977) (lf 892977))) (node (node (lf 927837190414786694) (lf 900827138461597726) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098979476296319140) (lf 8486529186987256873000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376104027) (lf 999907975236206600) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 999907975236288582) (lf 17114816731) (lf 17114816731))) (node (node (lf 761885) (lf 756688309945958424) (lf 761885) (lf 761885)) (node (lf 95509714830349899919622172) (lf 135799215603720) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 8781541969884674048014) (lf 70925010329681) (lf 70925010329681)) (lf 8658034753)) (node (node (lf 88255274414894044227608580) (lf 1026930675867746376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910847266882) (lf 90167940087844) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 827465) (lf 9445732849527552720922) (lf 827465) (lf 827465)) (lf 3326251))) (node (node (node (lf 565253) (lf 3539321) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 8265096193911231774748) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879364) (lf 1152999578522468360) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 7305793462074738245692) (lf 2023651) (lf 2023651))) (node (node (lf 3557007385) (lf 900827139535339566) (lf 3557007385) (lf 3557007385)) (node (lf 2023575) (lf 7822284272944942678060) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 1071986461069115400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768237) (lf 1071977664975962192) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6375858207) (lf 810733704497758236) (lf 6375858207) (lf 6375858207)) (node (lf 139100905906333) (lf 135804450734088) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3162371)) (node (node (lf 11342766243) (lf 6346436649659320827928) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 1062947930162167856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 8707709969688055742500) (lf 15906726115) (lf 15906726115)) (lf 3309885))) (node (node (node (lf 13355901063) (lf 102264245608506) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 9371783745845017919518) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 90165322481672) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 8191345264005464424508) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 954870336271843392) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 9297996781644673400884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 7305649321597894688782) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 9445804944504986124382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362330141) (lf 954855489643642920) (lf 4362330141) (lf 4362330141)) (node (lf 12819325103) (lf 98415820800014) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 8781442897289941483546) (lf 130307497435301) (lf 130307497435301)) (lf 3244303)) (node (node (lf 828759099802173604) (lf 7084387477402337886232) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 745551) (lf 1153057306910392380) (lf 745551) (lf 745551)) (node (lf 138554371817644) (lf 990882084149657636) (lf 138554371817644) (lf 138554371817644)) (lf 3162443))) (node (node (node (lf 11543904388) (lf 1008913529116033048) (lf 11543904388) (lf 11543904388)) (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 16711950549) (lf 891816085010481160) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 990899676335702084) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 1144030866671910996) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 8412616123096857378880) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195679) (lf 8117414147233648443406) (lf 123710025195679) (lf 123710025195679)) (lf 9445881521099734106334)) (node (node (lf 811043) (lf 837768496401563700) (lf 811043) (lf 811043)) (node (lf 106115557171377) (lf 882803943590625306) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846534) (lf 8117459189826991996954) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178785)) (node (node (lf 4094042157) (lf 6862945485923151052828) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 999907980940656710) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983726) (lf 8191201142220318539824) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1153051258992459884) (lf 14698586323) (lf 14698586323)) (node (lf 1056849) (lf 1071953475720052784) (lf 1056849) (lf 1056849))) (node (node (lf 11812348046) (lf 1035935127954047016) (lf 11812348046) (lf 11812348046)) (node (lf 1564857) (lf 9297942734051098345516) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 120952453726216) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 8191345269503022563398) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345243) (lf 837753103238774808) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187741) (lf 98418102239240) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510321745) (lf 1062927584633421838) (lf 6510321745) (lf 6510321745)) (lf 141304359002305)) (node (node (lf 125905692598437) (lf 1144037460319125600) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 1112492473865175088) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778593321) (lf 7231916400593078714404) (lf 6778593321) (lf 6778593321)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731410598) (lf 9372062967922403770396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804037) (lf 882790193923571720) (lf 14832804037) (lf 14832804037)) (node (lf 2056403) (lf 8707746011679214305340) (lf 2056403) (lf 2056403))) (node (node (lf 10182836931263069306884) (lf 878304193998700596) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4362543145) (lf 9371810775139363586092) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 6493947546356924235790) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 1153043558988234832) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 1026906486611935260) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 135805524606984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 738675006653104154) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293443)) (node (node (lf 15503515811) (lf 6862963498122637312024) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 882808893070671932) (lf 4899528773) (lf 4899528773)) (node (lf 1126030764565946594) (lf 882795692287361060) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 123158389719136) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783057) (lf 6641602578033813061672) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631495) (lf 1071946878649925640) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8707863105269526151228) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 9150449850652492824628) (lf 8254873627) (lf 8254873627)) (node (lf 1135030266232520860) (lf 8707601871202370748430) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9335178535360133824700)) (node (node (lf 4362313753) (lf 1134999474738790440) (lf 4362313753) (lf 4362313753)) (node (lf 17114325167) (lf 999877188910473230) (lf 17114325167) (lf 17114325167)) (node (lf 1062975421309026468) (lf 846761397710192666) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178773)) (node (node (lf 101166882300068) (lf 9298023787849274884120) (lf 101166882300068) (lf 101166882300068)) (node (lf 876635) (lf 107764152664132) (lf 876635) (lf 876635)) (node (lf 8523735147) (lf 1153011673150914596) (lf 8523735147) (lf 8523735147)) (lf 3342667))) (node (node (node (lf 43433863667727) (lf 878288799225069596) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466531) (lf 8265006128515753967656) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 1062952873400696840) (lf 16711852185) (lf 16711852185)) (node (lf 16712114361) (lf 1153029265336959044) (lf 16712114361) (lf 16712114361))) (node (node (lf 981871590655615122) (lf 1144037463741677664) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 9445579720543152078862) (lf 140202699612319) (lf 140202699612319)) (lf 9408965512754617893054)) (node (node (lf 1017911383462019235) (lf 1116991673299042356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 990890334647713818) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870067985174806694) (lf 9445624763136495632410) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241)) (node (node (lf 7315365933) (lf 8264898035527627112476) (lf 7315365933) (lf 7315365933)) (node (lf 5302181903) (lf 135804450734160) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 7305793455477668479024) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 7084324429206577840156) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 130853897093200) (lf 16040714439) (lf 16040714439)) (node (lf 1056879) (lf 8781532981377116962864) (lf 1056879) (lf 1056879))) (node (node (lf 87420906365063) (lf 900827138327379996) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094074917) (lf 9150485872852442087464) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867253227720) (lf 990899676335603720) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523833451) (lf 8707863109667572662340) (lf 8523833451) (lf 8523833451))) (node (node (lf 237595) (lf 1117019164512288870) (lf 237595) (lf 237595)) (node (lf 68723839311925) (lf 8486529204579442917448) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 8707745986390446866446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577)) (node (node (lf 29140078370853) (lf 1135009370343440442) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 1071955127940530202) (lf 581699) (lf 581699)) (node (lf 991335) (lf 1153006175592775706) (lf 991335) (lf 991335)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 4228243471) (lf 8265006121918684200988) (lf 4228243471) (lf 4228243471)) (node (lf 8043744303020015894674) (lf 882783596853706760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 9445723854422925869104) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 878304193461829676) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 8412526040109193527340) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 999920069864292360) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 8781650087062056714310) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080595991) (lf 1008889889079164952) (lf 2080595991) (lf 2080595991)) (node (lf 106115557138605) (lf 135802302988296) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 8781641049076476379150) (lf 141302345490653) (lf 141302345490653)) (lf 141304224555201)) (node (node (lf 8412526040113757855906) (lf 6862891440528599253016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276696404100) (lf 98418102501424) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196221107966115880) (lf 8707655926492527198244) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 7084324430306089467934) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1062934181702746120) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 8707755018878469062716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 8265105209906579554348) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 8117261024846317568014) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 8781650099156684619868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 855771350710796430) (lf 1008893187614048286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 693632411363393550) (lf 4228341807) (lf 4228341807)) (node (lf 6778560549) (lf 6936768489915630878746) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 26940786647049) (lf 9297933715856727310360) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416069) (lf 103362079621180) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 9445615761434799013924) (lf 8389500973) (lf 8389500973)) (lf 3227973))) (node (node (node (lf 9740205152083657170948) (lf 878287699444989976) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 864788446912544936) (lf 8412490009113151242280) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711868629) (lf 96762392346632) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 9445804925813288452156) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738740763) (lf 1026930679290298440) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 9298167918430513791028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 792711605111881742) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894)) (node (node (lf 10625756967207314882584) (lf 900814493138354220) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 70922862567473) (lf 1112518859862933518) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913024071) (lf 7305793443383040573466) (lf 6913024071) (lf 6913024071)) (lf 3326229)) (node (node (lf 1342104577880981538) (lf 6862900449926877265948) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794243) (lf 1112511166905303108) (lf 1794243) (lf 1794243)) (node (lf 69826438324271) (lf 8707863092075386617892) (lf 69826438324271) (lf 69826438324271)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 130304812916909) (lf 8412490002516081475612) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714383) (lf 999920075568562268) (lf 16040714383) (lf 16040714383)) (node (lf 8657952817) (lf 8191246178216592326704) (lf 8657952817) (lf 8657952817))) (node (node (lf 113811198828687) (lf 878300893987373086) (lf 113811198828687) (lf 113811198828687)) (node (lf 846777897163571364) (lf 8412679160297501147176) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1117015867253129368) (lf 1153029265336860680) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599003) (lf 9445795923012080205892) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361947) (lf 1144050657881211000) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 9150621013826612281444) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 8117459183229922230286) (lf 53332690051153) (lf 53332690051153)) (lf 8658067553)) (node (node (lf 88255274378863047984037892) (lf 1135012668878323776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 891811143516471332) (lf 1859779) (lf 1859779)) (node (lf 8121016361) (lf 9445723842328297963546) (lf 8121016361) (lf 8121016361)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 9371810766343270563868) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820741) (lf 999877188910170120) (lf 6241820741) (lf 6241820741)) (node (lf 2007251) (lf 8781713125362212110384) (lf 2007251) (lf 2007251))) (node (node (lf 5704458259) (lf 1116999921515298860) (lf 5704458259) (lf 5704458259)) (node (lf 2023615) (lf 8264979109117012951084) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 1062971565098647560) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 9445804931310846591046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2080563215) (lf 1143997877900525592) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472877) (lf 12013142024) (lf 139101174472877) (lf 139101174472877)) (node (lf 1859683) (lf 9445732842930482954254) (lf 1859683) (lf 1859683)) (lf 1157564759124213952)) (node (node (lf 8412526040113757855876) (lf 8412417942723020161048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520135) (lf 1112510066051481648) (lf 127007083520135) (lf 127007083520135)) (node (lf 909419) (lf 846766895268331556) (lf 909419) (lf 909419)) (lf 3178813))) (node (node (node (lf 10134610055) (lf 107213659177000) (lf 10134610055) (lf 10134610055)) (node (lf 3288703017) (lf 9371720695450234617886) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856248672278) (lf 846766893925957640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 1062952873400860732) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 9371954891426951331886) (lf 12416524441) (lf 12416524441)) (node (lf 121510733455517) (lf 6493992582353198022670) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527037) (lf 9445804943405474496604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552427150) (lf 837761899331797032) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 806241099852414990) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 8117360110635189665818) (lf 125909316706469) (lf 125909316706469)) (lf 3326217)) (node (node (lf 3288670217) (lf 7084360455804573614104) (lf 3288670217) (lf 3288670217)) (node (lf 13490512069) (lf 1112518862949941308) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 8707755005684329529380) (lf 139104127590573) (lf 139104127590573)) (lf 3162439))) (node (node (node (lf 11611119749) (lf 878307490654584856) (lf 11611119749) (lf 11611119749)) (node (lf 864788446778294416) (lf 8412499016312405999656) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711868617) (lf 1071953475719790600) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 8707755023276515573828) (lf 974935) (lf 974935))) (node (node (lf 10404369013426366930962) (lf 1144024269602144328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1548349) (lf 8486403096093294919738) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 9445525677347623534606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615)) (node (node (lf 1335331) (lf 837765197866680366) (lf 1335331) (lf 1335331)) (node (lf 8657575985) (lf 806241100657721370) (lf 8657575985) (lf 8657575985)) (node (lf 131407143526599) (lf 8781532969282489057306) (lf 131407143526599) (lf 131407143526599)) (lf 3277083)) (node (node (lf 1342130966965370914) (lf 9297870667660967264284) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695823) (lf 108863664291910) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 7305757426680649449520) (lf 140203773485231) (lf 140203773485231)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 15906218149) (lf 7379508363183486566428) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 1071978769118249054) (lf 5839167571) (lf 5839167571)) (node (lf 8657936465) (lf 990888681219424304) (lf 8657936465) (lf 8657936465))) (node (node (lf 927837191354318991) (lf 878296496611885096) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675319574692) (lf 9150611973642008690728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869907) (lf 1062958370958917640) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 1062958370958999622) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624093) (lf 774702708455473176) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899516968988) (lf 98416625664008) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338129) (lf 9445624756539425865742) (lf 6510338129) (lf 6510338129)) (lf 8657838145)) (node (node (lf 125905424130211) (lf 1035937875122503752) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953868501719538221060) (lf 135800692539428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 827433) (lf 8781713113267584204826) (lf 827433) (lf 827433)) (lf 3440943))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 8412724189696705167388) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 738675003700232200) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 882808886426894396) (lf 2023635) (lf 2023635))) (node (node (lf 5704491033) (lf 1116999921649516590) (lf 5704491033) (lf 5704491033)) (node (lf 9076653869361316282518) (lf 8265006130714777223212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 1153051255569743880) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 1153042459476590672) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 837755302262030364) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 122057803939848) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 6936714446720102334490) (lf 15772475619) (lf 15772475619)) (lf 3195139)) (node (node (lf 11745435815) (lf 7379454317788934766616) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 1112518862144634928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 8781496945983028166692) (lf 16846266603) (lf 16846266603)) (lf 3326269))) (node (node (node (lf 13356032135) (lf 107214867136570) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526737) (lf 8265006123018195828766) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038151) (lf 990882084149297160) (lf 14967038151) (lf 14967038151)) (node (lf 16712114405) (lf 8707854098070271393852) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 7379562419573154644020) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 738668409583337486) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 9445804952201567518828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362330137) (lf 1008898685172187176) (lf 4362330137) (lf 4362330137)) (node (lf 12819325087) (lf 135799216144398) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 9445525683944693301274) (lf 134705543946405) (lf 134705543946405)) (lf 3260687)) (node (node (lf 96768366002340) (lf 8264979098121896673304) (lf 96768366002340) (lf 96768366002340)) (node (lf 876623) (lf 891820490371940420) (lf 876623) (lf 876623)) (node (lf 1135037413930598572) (lf 999889283538616356) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195211))) (node (node (node (lf 11544002704) (lf 1134990677303123992) (lf 11544002704) (lf 11544002704)) (node (lf 417811) (lf 7379535391378320605224) (lf 417811) (lf 417811)) (node (lf 15101239449) (lf 103359462211592) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 999906875724660804) (lf 2023639) (lf 2023639))) (node (node (lf 120409073885339) (lf 1026943873429831776) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 9150593972437638709312) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862863) (lf 8191201123528620867598) (lf 140202833862863) (lf 140202833862863)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 864790094165835828) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728433) (lf 891811142845382682) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108016365720846502) (lf 8191246166121964421146) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553)) (node (node (lf 7315267629) (lf 7084306414808068325404) (lf 7315267629) (lf 7315267629)) (node (lf 5436465167) (lf 1062958375723958342) (lf 5436465167) (lf 5436465167)) (node (lf 1076488969238724782) (lf 8707709976285125509168) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 3288719375) (lf 8264979100320919928860) (lf 3288719375) (lf 3288719375)) (node (lf 14295916691) (lf 693632409685573640) (lf 14295916691) (lf 14295916691)) (node (lf 1056817) (lf 1153018270220681264) (lf 1056817) (lf 1056817))) (node (node (lf 1204243) (lf 1116999921246863400) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 6862999537914772619308) (lf 1515687) (lf 1515687)) (node (lf 6107586587) (lf 122052099571720) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 8707854103567829532742) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 864774701003046936) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 135801497583624) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838173) (lf 1071934784022380558) (lf 8657838173) (lf 8657838173)) (lf 141304358969569)) (node (node (lf 125905424130181) (lf 1135032460087623780) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276696404162) (lf 882803945067020336) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 991305) (lf 7305703376888051138596) (lf 991305) (lf 991305)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1071953480082833550) (lf 6862945487022662680606) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482325) (lf 891797393312530440) (lf 16443482325) (lf 16443482325)) (node (lf 2056371) (lf 8781532987974186729532) (lf 2056371) (lf 2056371))) (node (node (lf 10182981046451145162756) (lf 878307492533633076) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8120639513) (lf 8412616112101741101100) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 6936669404126758780942) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 1071986461069115472) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218076303) (lf 756691608480841758) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 130853897093128) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 8117306067439661121562) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 15503581351) (lf 7084324427007554584600) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 891816092325429308) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8117450188125295378468) (lf 1941613) (lf 1941613)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 126456924602470) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751766697) (lf 6862963506918730334248) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 1153011673150554120) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 8781650081564498575420) (lf 16980549845) (lf 16980549845))) (node (node (lf 204809) (lf 1144021520621748288) (lf 204809) (lf 204809)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 8781388847497343172622) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872510601273245884)) (node (node (lf 6510092317) (lf 783720902826508332) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 999897533097164814) (lf 17114325151) (lf 17114325151)) (node (lf 1099004218327990436) (lf 8191201130125690634266) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195157)) (node (node (lf 3154485283) (lf 9298167903037351002136) (lf 3154485283) (lf 3154485283)) (node (lf 1486246157188972610) (lf 107760126132292) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449960495) (lf 8191345250811324891172) (lf 7449960495) (lf 7449960495)) (lf 3178833))) (node (node (node (lf 1216014782356905990) (lf 878297595318222876) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466515) (lf 7822320299542938452008) (lf 1466515) (lf 1466515)) (node (lf 16711950537) (lf 1071960072789655560) (lf 16711950537) (lf 16711950537)) (node (lf 17249018041) (lf 8191345268403510935620) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983952629915) (lf 1035953271707844708) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860077) (lf 9372062987713613070400) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 7305793436785970806798) (lf 140202699579551) (lf 140202699579551)) (lf 2105473)) (node (node (lf 1351717) (lf 1135006071808557108) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 1112510064575086618) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843877) (lf 990876586591518746) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 33538393350181) (lf 8412471988117571960860) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 122057803939920) (lf 7449862223) (lf 7449862223)) (node (lf 909421) (lf 882802289357127728) (lf 909421) (lf 909421)) (lf 3293533))))) (node (node (node (node (node (lf 286727) (lf 3342687) (lf 286727) (lf 286727)) (node (lf 11879686309) (lf 7379472334386467536924) (lf 11879686309) (lf 11879686309)) (node (lf 13893165199) (lf 135805658841168) (lf 13893165199) (lf 13893165199)) (node (lf 909393) (lf 9445615768031868780592) (lf 909393) (lf 909393))) (node (node (lf 96216999387271) (lf 1135014318951071772) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852236853) (lf 9298059825442386935848) (lf 7852236853) (lf 7852236853)) (node (lf 1008923978503880856) (lf 999906875724562440) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 8781650085962545086532) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878299) (lf 1135033563021803622) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 9150611991234194735176) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 8781532962685419290638) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658083937)) (node (node (lf 55528357437477) (lf 900825488254632000) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 1112519960179884058) (lf 1614019) (lf 1614019)) (node (lf 843849) (lf 8191345245313766752282) (lf 843849) (lf 843849)) (lf 3326245))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449468943) (lf 8412580074508629049372) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 891790796242665480) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8707863098672456384560) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 1062970465587003400) (lf 14832853147) (lf 14832853147)) (node (lf 68726792364093) (lf 9445732873716808532038) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080595983) (lf 1026904287588679704) (lf 2080595983) (lf 2080595983)) (node (lf 106115557138589) (lf 107764152565768) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821471) (lf 9445723835731228196878) (lf 17248821471) (lf 17248821471)) (lf 1157564759124410592)) (node (node (lf 8412490009117514285188) (lf 7084252369413516525592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 96765009854512) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8781442902787499622436) (lf 1925227) (lf 1925227)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 83572547936280) (lf 1543626759) (lf 1543626759)) (node (lf 3288719405) (lf 7895981169550786134046) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470535) (lf 1071941381091704840) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007157) (lf 9445624781828193304636) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 878307492936286266) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 9371909854331165917228) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 8707556835206096961550) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 9445732885811436437596) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999886538786652302) (lf 774711504548495400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 806229005224329230) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 7231916395095520575514) (lf 59930162274341) (lf 59930162274341)) (lf 3227913)) (node (node (lf 3288670245) (lf 7822203197156533583896) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 135802303152188) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845590572) (lf 891802891542118436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260741))) (node (node (node (lf 10537279621) (lf 878296495538143256) (lf 10537279621) (lf 10537279621)) (node (lf 797232803100295312) (lf 8486276985408123666472) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150809) (lf 990888681219162120) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 891820483728162884) (lf 991351) (lf 991351))) (node (node (lf 10404224882845128286226) (lf 1035937878545055816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 8117360104038119899150) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985967)) (node (node (lf 1297089473536049180) (lf 1116987275252531244) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575997) (lf 1071955127135223822) (lf 8657575997) (lf 8657575997)) (node (lf 7449927751) (lf 882790194729222170) (lf 7449927751) (lf 7449927751)) (lf 3162395)) (node (node (lf 1342130966160048162) (lf 7084261378811794538524) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925315) (lf 1062957276212330564) (lf 1925315) (lf 1925315)) (node (lf 110621361574202983892762670) (lf 9445795905419894161444) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3178861) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 9297933718055750565916) (lf 15906250925) (lf 15906250925)) (node (lf 6510223439) (lf 1071977669606621276) (lf 6510223439) (lf 6510223439)) (node (lf 1056877) (lf 8707755012281399296048) (lf 1056877) (lf 1056877))) (node (node (lf 783713206245908614) (lf 878304192522305566) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 9298167911833444024360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867118911640) (lf 108857020432392) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980598971) (lf 9445804930211334963268) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 702645114417414168) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 9372081032898448162936) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 8191246159524894654478) (lf 70925010329693) (lf 70925010329693)) (lf 8658067521)) (node (node (lf 88255274414891845003001860) (lf 1144019868133081152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 90165322604580) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 8707863086577828479002) (lf 6912811049) (lf 6912811049)) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155279) (lf 8412616103305648078876) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852499029) (lf 1062927584632881160) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 9445795912016963928112) (lf 2007219) (lf 2007219))) (node (node (lf 3557007379) (lf 1135014320024813612) (lf 3557007379) (lf 3557007379)) (node (lf 1368215) (lf 9297996777246626889772) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 1071978764487606280) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672121417788) (lf 999920069864292432) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4228112399) (lf 756690508969213980) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472861) (lf 16576544776) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913024035) (lf 8781713106670514438158) (lf 6913024035) (lf 6913024035)) (lf 1157564758855778496)) (node (node (lf 3154452519) (lf 9150287705672744402968) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 999897535378866224) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007723) (lf 8117414159328276348964) (lf 1007723) (lf 1007723)) (lf 3195197))) (node (node (node (lf 11208351879) (lf 107214061830190) (lf 11208351879) (lf 11208351879)) (node (lf 4362477609) (lf 7084360459103108497438) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248573974) (lf 882795691481792520) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564565) (lf 1071960072789819452) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 7084387492795500675124) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766813) (lf 6936714440123032567822) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 8781713150650979549278) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 864783497096069160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 846775145766289422) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 8191147086930162090010) (lf 134706081079493) (lf 134706081079493)) (lf 3162383)) (node (node (lf 97318121824421) (lf 7379508360984463310872) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490503876) (lf 1071960077420576828) (lf 13490503876) (lf 13490503876)) (node (lf 138554371817700) (lf 8781541981979301953572) (lf 138554371817700) (lf 138554371817700)) (lf 3211591))) (node (node (node (lf 94568470151300) (lf 900827138058944536) (lf 94568470151300) (lf 94568470151300)) (node (lf 434227) (lf 7084360464600666636328) (lf 434227) (lf 434227)) (node (lf 14430052505) (lf 1153018270220419080) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 8781541999571487998020) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 1008922877850550356) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 9298167921729048674362) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 7305757407988951777294) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140204578824415)) (node (node (lf 303139) (lf 864786795630952494) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 1112485875318915098) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 127008828350631) (lf 9445615755937240875034) (lf 127008828350631) (lf 127008828350631)) (lf 3293467)) (node (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 135802974240838) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 846773492338098224) (lf 140203773452463) (lf 140203773452463)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 15906349229) (lf 8264952078723155656732) (lf 15906349229) (lf 15906349229)) (node (lf 102157552558725185994768402) (lf 1071986465699643500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8657936433) (lf 999895880608383024) (lf 8657936433) (lf 8657936433))) (node (node (lf 927837191354310790) (lf 900827139132686376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104730989123072213014) (lf 9150620980841263448104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 1071965570347876360) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 1071965570347958342) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241624093) (lf 783709907710230552) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187765) (lf 135800021008392) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 990869989521752078) (lf 8657838175) (lf 8657838175)) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 1117002668415320136) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1112510065246175268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121000009) (lf 9445795899922336022554) (lf 8121000009) (lf 8121000009)) (lf 3178801))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 9150593952646429409308) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 792718200033984520) (lf 14295916741) (lf 14295916741)) (node (lf 2023603) (lf 8117450201319434911804) (lf 2023603) (lf 2023603))) (node (node (lf 5704687641) (lf 1135014320159031342) (lf 5704687641) (lf 5704687641)) (node (lf 4362543157) (lf 9150449846254446313516) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 1153052355081388040) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768189) (lf 1062971565098647632) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 87421577519247) (lf 864776900026302492) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 135804584968200) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 7231862351899992031258) (lf 15504007331) (lf 15504007331)) (lf 3227907)) (node (node (lf 11342766215) (lf 6420241640352802766872) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 1153019922709741616) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 9445579732637779984420) (lf 16040943843) (lf 16040943843)) (lf 3350935))) (node (node (node (lf 891803995751956615) (lf 107215269789760) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 106114751783081) (lf 9371954882630858309662) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 999889283538255880) (lf 14967038103) (lf 14967038103)) (node (lf 16712114389) (lf 8781641074365243818044) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 1035935129564659776) (lf 14429708439) (lf 14429708439)) (node (lf 4094124059) (lf 7896071253637961613364) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266232520916) (lf 8117306060842591354894) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345000124)) (node (node (lf 6509813785) (lf 1026913083681701928) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 990890333842407438) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 7231970438291049119770) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293455)) (node (node (lf 101166412513444) (lf 9297996766251510611992) (lf 101166412513444) (lf 101166412513444)) (node (lf 745539) (lf 1112497972765573188) (lf 745539) (lf 745539)) (node (lf 138554371768492) (lf 1062939679261327396) (lf 138554371768492) (lf 138554371768492)) (lf 3260747))) (node (node (node (lf 11544002692) (lf 1135014318682636312) (lf 11544002692) (lf 11544002692)) (node (lf 1482931) (lf 8412553059507934543912) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 990895278289027080) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515448) (lf 1062957271447371844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 1117015865977405536) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504365) (lf 9298167925027583557696) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 8707709957593427836942) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 1008905282241953844) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 98416626106394) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108012517094375590) (lf 8707755000186771390490) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244321)) (node (node (lf 4094009381) (lf 7379454319987958022172) (lf 4094009381) (lf 4094009381)) (node (lf 6375989319) (lf 1071965574978715718) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696787118) (lf 8781496952580097933360) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 9297996768450533867548) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 738668406630367240) (lf 14698602707) (lf 14698602707)) (node (lf 663601) (lf 8191345257408394657840) (lf 663601) (lf 663601))) (node (node (lf 188435) (lf 1135014319756378152) (lf 188435) (lf 188435)) (node (lf 1515671) (lf 7084360466799689891884) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 129749620490248) (lf 8255135771) (lf 8255135771)) (node (lf 68727732019293) (lf 8781641079862801956934) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14832607389) (lf 900803498022076440) (lf 14832607389) (lf 14832607389)) (node (lf 103916399599773) (lf 103358119960584) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 1152999578523009038) (lf 8657838161) (lf 8657838161)) (lf 141304358969537)) (node (node (lf 125906229502117) (lf 6198808653873847435288) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 891811144321777712) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 991273) (lf 792723699739787300) (lf 991273) (lf 991273)) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410574) (lf 6420241643651337650206) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416773) (lf 84667764260872) (lf 16443416773) (lf 16443416773)) (node (lf 1859795) (lf 9445615774628938547260) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645553180690) (lf 900827139937992756) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 7231817309306648477710) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 1153051255569743952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592731) (lf 783713206245113886) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 135805658841096) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 8191093043734633545754) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)) (node (node (lf 15503515783) (lf 7822194189957278826520) (lf 15503515783) (lf 15503515783)) (node (lf 5436416071) (lf 1112497972228702268) (lf 5436416071) (lf 5436416071)) (node (lf 8389501035) (lf 8191237164420267802660) (lf 8389501035) (lf 8389501035)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 136352529252472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390276241) (lf 7084324435803647606824) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 846773490995822600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 9445732868219250393148) (lf 16980549813) (lf 16980549813))) (node (node (lf 466969) (lf 954873085252239432) (lf 466969) (lf 466969)) (node (lf 105016045559963) (lf 9371810779537410097204) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232471708) (lf 6936768483318561112078) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2089087)) (node (node (lf 6510092313) (lf 810742500590780460) (lf 6510092313) (lf 6510092313)) (node (lf 1581121) (lf 999877190588547086) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 8707709964190497603610) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227925)) (node (node (lf 3959808045) (lf 9371954879332323426328) (lf 3959808045) (lf 3959808045)) (node (lf 1695939) (lf 135802840023108) (lf 1695939) (lf 1695939)) (node (lf 8523735143) (lf 8707854084876131860516) (lf 8523735143) (lf 8523735143)) (lf 3211601))) (node (node (node (lf 1216014783430647814) (lf 878300893853155356) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 8265042157312772997160) (lf 1482805) (lf 1482805)) (node (lf 15101141145) (lf 1153024867290284040) (lf 15101141145) (lf 15101141145)) (node (lf 1153058410315284664) (lf 8707854102468317904964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403986) (lf 1117018065000661092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860061) (lf 9372081002112122585152) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 882783597659455502) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841401)) (node (node (lf 29139809902627) (lf 864793392700719162) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153027620231119024) (lf 999897533902471194) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 999883785980477466) (lf 8121016421) (lf 8121016421)) (lf 3195173)) (node (node (lf 59926672416805) (lf 9150341751067296202780) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 135804584968272) (lf 6375989263) (lf 6375989263)) (node (lf 8657952877) (lf 8117450194722365145136) (lf 8657952877) (lf 8657952877)) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p34236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1de8e78a08b1284292850100d6136451289e702ae119c4d34f3187f20fbc29284a109ae136c213811b1b0602847985043a01e3602820cd71207f0d8c807503da07a3a543108eaaa07b185c30c8e98a0771bac7cd80890bed40e61f7903787f240d63098ebca06740cc74a83f31d5140ce30186191d2d4096256813d204940c60e68064a05f066c0ea502d86da1a844c6502b87160faa814c38700760e82813c7fb10361f1a812c0fb2047006c0484fa184363e827f1c6930ded1e267f18788a0431bb411b85f69fdb0b247f680e0a03f0d8c16b897e8bf718e42dc85770bf53ffe7ff84daa03b1474262501b86f20a742bb501984f20b9a80bc767017a20d43ad501588321912809c1cd00b540460e68efa90432084312500f85ae3ff61e98ffca01b3e4c515500b81da002c0f55009820e04546be500785ae30fa031c0dd00c5401616b8d84a0070b5c6be5001803a069a7ffc06b15713ff618980eb1dd21eb21e8c10707de0fe475e8c0318020fb426b8fe9084e39dc05083d1193d3fee1fc83ef07da1a7435184db09ae302c7608c090206046c2138fe91b0a39ec05083d119453cc61e8843b1cf10f4601983d101ba0ef47984ff38dd63fca7fcc81b0e913fde7d287de9feb04840384ff38e5a1c9c1658379028608dc28283e90bed3fc605e8fef8e8a1d7641b875c8e8f20a43a3806580ca00040314fed85560de27f4c3871fd2135a7f5c44108723f427f4c44108723f4a3afc8290ebd3f9e05080ec9fcb1d9c7f1c8350f813f860da823a85cb09e41724fdf81ba3ec47eec1611fb71d9c41a87729fb31bac7d14fd78a52136a7eac16b0fce1dee3db877a9f0f20dc3b48f869fa70fac7e8c5b90b6e19127e7ce950d4e3a427e6c36302cd3f2e7e48e9707fa3a4a7e4c3f307e23a927e3c27f03553f1606e802b1f87028405d4f4b89423e6c7a585048de31bc42824fc18c5618e436d4fbf8dd617da7dec68f05c93eee1f58fb9871a19123d7c8370f5d3dbe7b787889f6f0b241bc4fa185ae3e847dac3130f1220d43d64fb38a1e13127d0c3d51f41203e78a880e9f630f4c7b14faf820e35c27d6c00b1df13eae40d87b09f5310ec26c4fa790361de27d2c8370fed3e8e29385049f430b5c0f44f9f894214127cdc4a10dd63e6a7cec4a11f3714942824f9983e607d47224f978cba1b527cac4d31f272ae4035898c9f23148c2824f8f8cea19c42844f8d8cea19c427f4f8b854a19042ba4f898a3e3b1a3b6c81b0ed93e1e16b80ea8d87115427f46b78d6e1b0c3224f85847217ea7c1c1bd04753e0628387fc9eff09f413d80269efb19e4322479d900a1e727bdc6eb0e4d3de63f387ff08260f4c2604815802a01da283c8051029140e28383e10a053dde1f183e90a013cee33883571e751bde33886f69eeb0c8434786d49ee70b3c0ec429184ee0b0c14842e384f20b8a7b8c05d0e9f1d3c7b7c8350e851f6e3ed83dc9edb1f0c3ef42e386aa0b8a7b5c8290e8d3da641b881085bb11ac284427184e20b72421c29f05360512420c84310813d9e24d813501d13d96155837e9ec7028407447c3906e1f0a7b0c7d110521d4a3d5c8430f553d7e1ac82389ebb06e42bb4f5b855603827acc6210c2e183475e4f398cde3ce27abc4550a013d5621a86449ea719bc1678f389ea30d6c2fa482b85520a6c0ec467f8cde0b3c33f47ef8cde19fa3d0c82b0fdd1cfe39f87a09e9f19c434486f28fdb20f43f64f3d8ce63cf2415c843105520be418882e9e9b196c36b429584ee0a527a2c2791e893d2e34486d49e9309dc15f829082970d740a24147828e0aac0a54f47906e1dd23dec73f0f793d161a582e29e8719947a0c27705213cfe33786551e7a0a7433f481f8cde1964162867e8e831d0440f86249e7b14c42bb4f3b8d2a1bda79cc6530cfd3cde34486448527198c1494f3584f219c434a8644851f09dc147429384ee0a4a799c8430fdd08fe34486f4847b08f4154823e9e630e54797cf2d017907060ba81c09e5b1f1c3b0c81b0ec11b7625380fa851b09dc14646d98dba18a436c4a7393ea29bc17c8a729e5709e434782e89e53196c36d8f278c721562792c27905c5158632e86da8ab719cc0dd85370ae90e062ad862b0ac10df61c0829b06f93c8e14d82a903ad3c8633085569e3f0ddc1b882b4901b11541d8473d8e7a203278ec215006e01ca409c8130f8b20a43e2444f8cda113a3cac039074108a611482970f2a20c43d343b387120eca78dc03900e53c66103807283b706e42bc41d583aa0a740ed4f17837a14c42ba4efb87863bea78ac8350f113c4e1c18541005e0e5a788c81b0ff53c3e1c18547072d3c361c18547006a0e5a785c02d0396017a3c8c73d0f213c262d883ea9e0f00d41c1839703223c163e48785900a1e12781c4a90c891e2e41b878a9e03088403f4eff80fe202e405878a9dfb12b41f54efb808a017a77cc5ad043e079a77bc035038e15140c64ef5907a20823e6c8350f991e8e3bf88370e891e7e14b879f10861e8a779c0dd02c53bc6025807e9ddf01fc1ea81e69ddb20d43a74eeb8e863ba641a87669dcf1da4405c8370ea11e0641487809013202c4044ee5882a1132771c4090bf13b8633981b9056906760ca819d004d17be33885ef1dbf06f42bd4edd8afa165454b4edb837215d276cc05307693b5e15b82ef06dd) (ReplayFast.packedGroup 6 0x1727d7c03f044e01fa7d1c03f00fd3e862508501088a0ea41de8fa91c693e762038051012d3e6e24887d29f2308740404ee58b5608740f44ed78a0a20f634a835705c920ee09a8f67106f001403e4835880e01440484831844e393a414c21d1de1209e10e807e8bf718c42fd480d881a4082372c40310190e561c1839487330e0c1cc439387060e4a1cbc383072d112e336844a889b19b422646778cda3b92333c6670ced19a633486e48dc719a437143ab870a0eaa144c26f05110ea61c283a8904b0cfc76b482184f23ef21d2c8210749208e205902490430fbc7e447d588123e6a3dbc8310fa90a5e41882968f6b1edc3da47938f6e1e4a3c3c7b70f0d1dc63db87708ecb1edc3b247598f6e1d623e9c8370fa51cd641b87348eff20dc3bf4801907a20823f4c83d10751cde41487368fa320a43e847a5906a1e92399c8350e651f6641a88008c4b209c31247d7904a18923eac8230c49105e3f4841687bb1f5c1ee47d38faa0f723d3c7d907b91e963e983dc852f1e9c14b47398f4a0a5a008c73900211cd639a80108e771cec00847378e6e0042399c73300213bc61fd8ef09ebb19cc7ae423f8ce208fa78bc6731e2d076e33981da9e270f2478943b587120ed21d7c389075d3b661c48ed88de719c437942eb84f20baa174c27905d11bee33886fa8deb19c437a4425871610921cfc387073d1be633886f8815309f405445778ce615da76fc6731dbd15ee339857a8ae719cc2b94edb8ce63b6a2bac6730ae915e6339857887630e241d8453b871a14ea1cec38707390e8e1c383a287430e1c1d0417b84f605ea22fc67508bd3e2e1c38f908de3103437846378c6e3e2a3cac3870f293e6621384d89f2b1f0c3a24f91807611042aa83a29f0310141f542e7894a0b9a77ac3c91c6928162018f56903b08ac15a4805900a20724c7c38708760e8a4a3c69d0922135a3a6c7b70e99206e34588118cb61b523dfc387087600ec1cf42018d4e13120d6c201035a184c72647798a4e1cba3b3c2970c4a3bd43d241ad87de186472241a5835a005c0d246f1809e08d404945ed81ba26c21eac13705690b9e25186448403080417383d505ce184c74a440f800e016a1eac3f707a3184c75b43a59f960fdc1fc8eb885cf0fbc1f886191d45080608882e7207a0fbc1b1824506fa08041e883a507aa09141be83ed081e046c812440f86c612841f681f3126e3e5428281230de10e961f783f9140a0d8c122837d074a0f5636c898c874b0d8c1f683a5024604f437843d185ce40f41f7824506fa08041f68fa31f4212841e883d5027a3e421eac3ed07de0fe45028fa31f4212841b18857131e0fac38085b918124014174897e87a30fbc7d18fa109420fe450283ed074a04f427b869d07de3fec1e88d80874b128404a80910bda007c1f542e784020fb41d282e707aa040c812900887ab0b9c0f983a507a61de4091813d07aa142c1b1840f1f3a1efa207c36307a6103c16b80eb0ece20d43b98166881f35f43538d8087ab0804173840f03e60fb43bc8143027a09147f9869d07aa0b5c3098d808f633e042e343d586c63c9412283d512fe0c4c1bc82c70f62253440d82490f1e07a23dfcd7d20063ff23bcc3ed081e0e9410085270122004c3758505095a3fd2207c2e7206e40ca173c3a5048a0fbc30c840f1f320b9c81943a582223f3c3df81f307da3e6c09182450a4a3fcc34e813d1f5e08040a18363128e086401b807109aa07cc1ea903f1b0230fc02280dd005605843ba8779106e206c40887490b8e017429e83b7077a0e946b34fdf83d2259e3c8876e928f258c1bc8723058e259c2cf89468f7f3ebc1fc8fcf20691ea614b87bf0f513ebe7e78525048a0fb48198f9b03e63fcc091813d0d3a3ebc8204fcf8a4a08041f683ef0c32103c8198f9b028604f47928d770f670b5c4c04201840209143d9903d07de0d8c0f98fa11f4604541be86d9157201ac5154fa38d4a1a9c75f4fa19d62185c75a47b38a4e1eca7cec1670fee13123b4c8370ed13d2e0b580651e633fe43bc47b38f661bac100824507da3fcc7988143011217dc2fc85b70b7219cc36d865320361cba798c3ed04021ecc1228ff30dd6141428183e9095619d42fb85f10db608d47984f47858e0de2798c62b0aed1ece81c87b2956f13143fec16b0fef3d1c3fb47fb9ff21fea3d9c20107da40cc3758f990f663f3c7488363022a1ff47d18123027a41023fec3ed07d212b42fb8fa11ae11ece8198f990402091430c840f05cf3a741b18527022a1bac1f683d31fe61a7426287fd0fee201441b87b30eea0c4c0b381230a0a12b416b8d7684030804122837d207a148c1f783f9140a07cc1b184a107da3cc434e82e7024604f437881071b02185c6c246f183e61bc430b90428de336148028ffc85cf128437885051e961bbc317865d0ca6136408d806b05ce2ad455b8aa90e224012798c3ef09b63ffc0358ffb156a1c3475f4a059eb23b02100c4a1048a0fb429282010dd63e6c7f9903b09fe048c09e869d0d8219d450283ef03e6044481f8b7708a23f42502cf99140a3ebc08386191aed281682086191aee32541b18fde840340cc1f783f91d7a080408883ef07f20d8c65083ed1e621a745028123027a403c6c14a05994214942508f9d0a021c6c8228a05148a229c55a806709aa055c4de846f1562)) (q (ReplayFast.packedGroup 6 0x452c6ad802b070e0edc86c87431dda1f348768fcf0752392c0918445095a14241f590830b621bac86d8e4c9063390463a817f1c9220c48ab9042a2b3124c06e802b014204ac80b905ca2af103472783b7008a00ac8aad0d922a71d0c3e68ff8906331d4720817f1c9233c44189042a29f41c4876914d8eb21ffa821c039073e109c022802b078643643a287431f4a1f348388ff92085452e0509056906331d41f6804500560edc86c87431dda01fc8768e4b081220c20bfc03922a205fa878c03f21e1404e015803f21b21d143a187691dda43c20bfd14b00722f0c5e3817f1ab6046c253839a90371a5c899809687370e1c1f5843b1f520e7c1d184dd0a520e6c40d417f98ea05fc6f78e4101ba00ac8a580a1008a00e41c38bc3178e10ec809839f07461d143a183b70ed21f3488a8ff91c96393c29184a11fd20fac32d868b0b923f4436a845120bd45260938fce82ff390463a8045070a00e40bf8d5b0236129c03b8207229a36b20bfce4118ea011406e802b070a00e4050817f19e2026478c8dad02de1cd43a2914e82ff028402280dd00560e141fd812720aa452403e8dad0ea21d4c3ae8f6b017605fc02d514b8072452c8a8c43b079a0e7a8a5d1511bde452c6ad811b0f6e00e403b8e4107c231d404d802b01ba0114206808b0dba03f404e91531b5a071402d87450eba02f421383a309ba136432d85cd0a523dd28a9ce4f1bde43543018e4ca2a3452c6ad811b007201dc720838507c2081c63a8dad008a45360b780dd005600e403b81ef0876453c7d4839f07461d1423f853d0efe1cd44d480b10321452e720914b18e9410e8218e4ea0ab0e1402581270e6a41528a5c38507da00ac06e8045229a37bc8a48dad2296453e01c843b073e0edc0e58060a29b011406e802b2026452e05087450e861da4776911521e2392c2058cf0a293037401580a10072081c78c809919e2049c03e87510ea61d7439a8f6b017605b48a3c05b04fe070c0d15145837614dc0bd51438a46135a7ddc4a10a46136426d843d086a1ae48668fbaa28316ac2e3513fa0ea427a89ec497222a14447749034a277196c2ac513987fa1e9289bc36d1ca12076048881d012544d63b287fea2670d4c1725131846a08dc15a512f8a461362896c14102860ad240ec359103944ae72686131bdd44a621390718a2241c2893c13b224b0fac07f91238d2e0b92890c123027a058c2888e4aa23f1f14789511d82463bca0ccc199004d446e21380dd21dd44660e58064a22f0a6c0a451158256126c07451138a52135a888c21b0466393c2d681e6a21f013402782b487ab04ec1ea510da19a0faa885c5a707d544260b78dac892b1ea43f9844d0cee12542605107892e049c07491059fb6058a82bc497024e415c07451039fa23bf2880c7a90fe543fe4058080a1a70e2486950fda1da43ee0b190f99f4e1d5287bceed21d943d606f8161056e02ea879c055056943b61ff90eca1e3049c7d8807ca1df028405e50ed826201f2875c451084943a62d88efca1cf0fb420083eb0b62393a872c3551041438e06e890ea1c3154c85350df83963bea86ec03f00b9436e3078e50a1b3037402e4eef843a05bc77750d785b20b6c3b350d5842a00dc03b50d38b623e02868c6e51c81433e1ff8135010143362da90cb8b661912864c5d307d61a7424884c6a18f198c14a50c58346069c2a88f40a187048c36e50c18756086c2b185f4a03716b40b7901aa17f0b9c32285b507d542f629e8396a1771f4c40150b9870e0faa834c3f920d142de79e85f4a16b3ebc72750b38e9e016a852c3ff214940a62a99028a1630fec2b38227215f0eac7b08ef0873715242a7839b05ce13742e483eaa15b12bc32250ab8d9640ae35c82e720561912854c3531041429e2d882090ba1429609a807ca14700ec2a9898ea1431e443b1509f870e42761d0839f07d615242a7841b0956191284dc42d017942661dd9092a12f1afc32250958d8a173a849c545072d424621683949e870b047a1508f841e3c6a846c03b0aa60e8a845c7310e5e1a2437d5089a0f20e5a843c5310ae9421638b86d69f5f10047d750839c9e3fe61fc8ff8a1030b9c1f5507f8d3a131a83ec5b10ba141ee3b683dca0f314f42e85077839a0f2402f8f95072941d62da85b320e710dc21f8644a0e3124c260506f8e6e1dac07350698a8a0eec834506d8f9a1f02835c54507920e5a0c3c187072d41a61cb85670f821f341d550678f9a1d0a7f2cfe520b9419601b820700dd418e20e80a8a08f00cc8235061879a1e5282fc6eb09fd4176050905b821a03a206ac0d101aa009a82cceed00f9415e3b6875500f941563a8807ca0a70e0c3bf87c30e6a06440588398a0a300e44c7504f8cc2110a7f2cfe5088d41360b781e6a0971984221863f0abd41263e084970f49411e2a08446a08b02bc0c54efd88123bf2821c4091c9541063308558a07f00c40c980c10a7a40f621383a2a07711541d750398b561f4a81bcf95072d3b9610e8eff1dc9409681281e6a06b1fd4260503383ea3932812c7930fb51ede01c80708cd319a43db8844a043164c2ca805ea037089c0f3500f89261f6a801c3db09893ffe2a685550c89111e2168398882f10a422380a3082d3fee24b8fe69ff3159c1d54ff38b561e927e7c03f00f93f2e11980949f9310141d84fbd8786) (ReplayFast.packedGroup 6 0x1a8428e84c89e631f047768ef5844e3bc2099c2af047503a609980e89037128422a852107d6202629a83b48a4311542ba83b4826731d40998ef481d3206c0748019002a392479888091c82101c2908d5b0236129c7d6d1270db92f1609d91228a433cc44048e41080e206c07480371b5a004c63a80dd026638d401980a10a42392c2b5876f0ed61e447b5875f00ba019405d8007178914860508f3110123904203881b01d200dc6d680131c9231d406e8fb10a421d1488c4809903603a400a8e4918ea03740998e350066011486c87450e921f0c7d38fad1ab6046c25386dd0246058c28588089f5b1d1463a8045103603a401b8dad026638d4019838301423e660b78734903704cc71a8c7501ba0f2421680330d3e1f5e3e387cb0ec21d3439fcf99017918960198045077a3ef2074cc75026638d41e480e88a5f136c26c865d0d161912074cf310e7e356c0748e490236129c203838907d6206c09d8071013237bc63a80dd0a5e393c2dc82e501fe02743eb86249f33001402e452f9e62392439f8d5b023601c42538077013237bc0f78c7501ba14bc03287450fae1e2c7d647d7826638d401987450e921d747d380bd0fae3e6240dc051080e206c07e4bc18d2e44ca39fcf3101d201442038e4918ea04cc71a8bc10e7e3ec61c484a107d63e8625084550a460ed42f484fe978331d40998e3517821cfe725856b0ed63dac1e4873e978b07140c28def222202640494bc181423cc40748051080e0e247248c750a421d14848873f9e6231d406e862580ca14be0e581cd1b5a37bc04c8f188a43128406e81331c6a00cc3ae87c3017a109c22a852309fe135c280835d047e3c4c3628e4c81d339047248f311f42392c20584a10a4203a408d813d01fa1b7400d8023012e0fac11b85b905c903a67208fa11c961284798840b026638d463a83bd008a00cc86c87491f4e1d0c3e687450f861da43ae80dd0706356c0508735017a02ec0b68431085609fc29180e91f620e5c091853d03063f2c6d68def035608540d640e99ab6028420581331c6a00cc5e08bc507560ea429784450a02048c07490f5093e18940b7873f05113e860998e3518ea0ef4022803321b21d247d387450f861da479880dd0ad6356c08d84a700e202646f787d71013136421383948faf142c294913702d515ae05091148a4331d402281331c6a0ef401990d90e861f3472783f9075211141d5856b0e923e9c3a287690eba3924798840b094214846ad811b027a3e8407e85090a4a0d5e34a83570de9148672484a11e62102c2708c7501ba04cc71a803317822f1405080bd084e10c4215852309ae140427f812302861a2437a816301d21bf424f852110121f5a798cc7501ba04cc71a8cf1007e3cc400a8013003200dc6d690431c9211248198e4b076e0ef4868504399e200fc06e81331c6a00cc8218e4121060ffc72584a121ce39342a381f902de414c3a2805d21230edc372508399e2410c720803f01ba04cc71a80332106356c08d86dd02463f3c3a98f6b07920172841c0a1024e404c7e783b70ea21da43728f671c95410e01f81331c6a00cc1fd83bd202643646ad874302363bb436e81231f9d3cc663a8cf1026638d47988e49079240ce01f80331f7b43647ca869e9e6331d40998e35079231d4678803f026638d4019901321b2356c3a2811b0f8601c403b809b041e081c7268f0f1b591a7e01990908ad331d4678803f023601c403b86dd0136027410391090e6905fe107807282cb0d7c0b24133826615a4028840718ea03740bf8e4900720e1c5e18bc70d3e1e541cf83b10766109c33084190a621914372846708c2392c2889159135624946ad806b013212c44e08def07d64334819469f879a04ca2b4c13318ea03740bf8e4900720e1c5e18bc719e200fc2248e4b080615a46ad84ad07d60f343ca839f0a66420c34f48319e62058a34fccf102fe392463a8133079a1e5406e803f0892392c20183870ad2356c25683eb0a66037401f84491c96100c372845500aa15d41d74569805600e40508497024e404c07483b70ed60e7c3af911a889304c428890fc826731d401c8e411062410c099839f084e0374015817f1c922f0c5e390db1c9e11242b48e4b0d3e41c23cec4b1095e455234fc0450ff23dac7de4569870e3bf42dc85b720e5112602280dd0056356c05080bd0ec21d247de4417870e02641b4c13d095a024404a83eb003608bc8918100826739048a583b70056390402290d90e923e9c3a187cd0e8a3e943a6838501ba05fc7248039070e2f0c5e08bc5178e1e748908fcb1bde435c72583f7092614441d483ab082e058c0b5844902660da42b485650e721a7c72685b107d612c425791550746173c213869d098545562a4854f0c891a7e288849320e21314217869f1001435e7e58def0e861f3472084ad1dfa16c472681ad0c2e0ea472884450dd614227e5c0991f951e761db802b21b21d2c3ce87450ed21d7406e817f1c9200e45e08bc51ab6048405084971ff61edc03b80e9017a02ec39a809903de049421784291bde078c0b8817321ae073415b8250a08731d472090432297393c86dc04500560f0c8aa504382fe31d4720883119e2410c01c839f084e392402283fb2296356c1c390db1dfa453c72550db80720e7c3ca8bc3178e14cc841c5b920e5410e724804507f6))) (q (q (ReplayFast.packedGroup 6 0x46963ef87c30d3d468e24983f10fa5468623283b0a33f142c26f519d80960eaa809c1052025466e78884c886d304f41b4801f0121466608f820b00e9465e77480e6a32b0b340eb519380960ea282ec49720b9131e81384c68f6b1ed43ff51918ee21ffa8c7c395231b409c260518b8772205a8c4c5ab03d5461e02283a8a1e3037408280a1017a1d6c7768ee921e14616009801b094e046c07f86dd00ee136c1aa83211041460e2068092a303207c0d1517f837a15d2346c4ad01f91a2e345868d07d545f6044814ca2f70d243715179802600740d55177843e07a28bac3b9082545ce1a59018a2e30c9c1bd458d80a2101c04945838b062a14541857f1501160e2c185990b1a2c122c1cb090b062c1a8b7c5b10ba545b634486f69f67124c7d9516b894210241f54ee38dd63b8a8b4c20700ed459e2948e40a2cb169c34e85d2a2c7046c03a4f19806e3c628b0c3e322bf3ddc27f835d0de945762508c74a26f0fa42e8512b894e1362880c04d1e3d432e2929052a16f00ac86c50b5886a10f4866505f9a6a104a82cc2d520ab129c07f50538812417a822d0590e85410e2eb85d10d16432a1b4c40b06d13f4e10d80949dcb048c3ea4e4f8b6a16cc22084390c8936d682c87dc999f1d643f342838fba3bb47e7409f879e00e41db80af013e31cc6f680dd050636ac0e580651ed61f843088e45041e01dc78d8103013233bc1fa9013102e356408d8e42850700ac78c8207013201dc677810307ea00fc80990d91ab23dac08d87e1102e390a04fc3cf00720e1c1db80af07de027c62f844d18f6083c03b8f1b0132308c0258283189a00c40b78b251872046c63b88170fba3bb43e690ed1ff231e48748c7c964b028482a428396422c9471a83ce813f02bc1f783cf076e0114667802d0396437c3a287431ed63bb43e687e11ff20eac1d4866b02de184440b8dad070a05bc39a803903de01dc78d8db5013e02646f880a10236351204fc03903de01dc1c3809f0505263e093807c8507395c67981210b6243b477e8e52813f0e140b78735014209d43bf8039131e046c29e8cbd031e3bc48768283013d36d672a80a11dc9205e28d84128f0f1e1c40b4d358e9a1f9a667c02b015e01141e78039076e18446678df51b3243542a990d90206263c1d1874d1be2109c28d8f78999f02bc1db8611008a0f3c01c83871c9e36cc86d90d9041e36d43a180771e3616c47768103013234d46674e4f815e0edc30883cf040e393a69ad01321da34d477e8db09c9f00e4057804507de43643a18f6b0f9a1f841d484451c9d3b9608d8d5e9c9f02bc86d83ef0826186c28585150a36392c2a9907d131e395a725ce611cc6396c72a86eb0812128427f4e498dd6140a0eec1dd0755390636284d69c6b154c10483a31bdf41d42e84dad8e8a1d0c3bf87cd031a15f41d54d5b8b6208cc20686f1216e1742678cff7099131d62058500978f125c3e9444d8c2202ba112c7f3089907762c18efa813f089411181dd0e6a028c04f910108991e5e7768796978b149426d49cf87fe04c404040af815e31d23c4c3891fa515a601a87891e1d13a60b780350a8a3bdc7828396873712b40a6416983ea0fec77240e98b6217da057c39b1c6a0f242b480af080e0e2407481131c9204146ad8169094e0fac0748103002a2f1436e41698ad203a40818071013237bc03b81ef015e04146ad81131c92129c06e816921aa434c6d68e4f038a05bc77c8f6f00c905a60748569020601c404c912a815f03a40828d5b0ad2044c724810302d2005436e813b006e129c07f839b1c6a39041de804501ba00bc1c190d90e8a36b407481051ab6044c72484a702060b94410816f0c52137426d8735052a11c423a80af139d05a61cd8e351c820ef40228569005e0e0c074810300e201dc04c81ef21b237bc3a2877f02d236b40e2816f208a1cd20b4ce41008a0e6c71a83bd005e43643a48fa70e861f343a287c30e9a15a404c8def01d204146ad81131c92129c06e83830206435472681ad0b560ea41ca87db084e410c26c8e4b0a1614a4274913702d117a61ff849b21da1d643ed456999e20e6c71a80e9020a044c06e8d5b1c9215a472085e90f860f2407481051ab6044c72484a701ba00fc1cd8e35005e040c02e87431dda43b48298e4a8bd30e24253803f073638d401787450ea2017487683b71c96148c22a840309fe42d41d785e907d515a607481131c9204146ad80dd19e200fc1cd8e35005e0e0c08183fb077a01743a287431dda3f3c09186dd002a15a21cdc0e902061edc8ae839b01352f0e0b7818c873700e4074810300ee1edc5e18bc7020a044c6ad8e490876129c7d484dd07460e6c294865b0b9a022c7ba80fca2bb457c8ae8e40a2bf00e40749151022639228aec03901d2040c03b82071b5a05bc1078e4d03de45660e59158a2b70e5c3e487cb0f0a1d340c6800700bd2f165e280fea0cb02648325159805a150c86f91578f4606328a5cf0503190d161a28228a25f070c13351278e9a017a0a0c1410121448e2988644a24312ac2549154a23714242348504a22300d42a38398a213012c1fd807ca1eb1f0c78950e78b621bac2f850e589da11141d84fd3880a3f4a110c2210101435e07f90e501f5434600581e69e0310047805091823601c2841c42d0d3e409c8385053872a410e213912e9f7b) (ReplayFast.packedGroup 6 0x43643a18eed0f9a43b41d491fb9d2a115475b51f98c36033a726c0cf0d961b3c30d8e4ca3df196c32e86cb076e0e748f783c923ef0f1464f51ef99120f2c73b51eb8942100c27f51e5807e0fd482fd05f00b9407e02283bd00b93e0651091ed140d289e1a789e694471f8c20949cd869e052414f837a93530db46fa49798cba197c4bc80cf0d96196c36086cf0ca626a24d7c3891f0126a6269869d23d226a24d6c285134526a64e6850b144626a44d689af144e38ec63d83910a4602bc72d83f108261f847b5859900c9289e4d68367134e0df41318599133d288e28580dd18f632241b38523193e32b41f8901f0fbe289c3d781ef23da288c18a501f878a104a513c7df0fce1da43bd856b02ce311409189d980ee005436e49cda03e142c0888c7b01ba27641db80af144e27341be809919ee00fc1fa905f23a1289e1b681531bea026467b803f07ea3f3c3a791d093b3044463d80dd0066289c4e6836d02a637d404c80af19ee283c1e383f5038647524e6c9cd0172276280fc1111c7525e626980cf0d96197432d86c10d9e194c4bc901f1c7632241b3847f1cee289c08883cb1441407e23f86530d9e196c36580cf01b6142c291846b203e0d9c0578c7b1cb6283c1e383f10386104c69a8064a03f036c30d8e4d193e3adc017901f23ca1dcc3bb8eed1ed643b402e8d1b077a3a546cbc0511b2d4796088816aa03f00f401f80451a363a546cbc4070761289e1be8263141d279e164837a92f311fc1ce40cf8d961b0465a89e712f2033c36786cb0d82197c32e865b0ca618a45134a6f879a0e72513ca6f09a6289c75f4a6f805200bc1d18e8c944f142c06d8a6f1a62398c0888d97013238bc1be83631452289c2cc89f494df00fc1fa8a6f1ed61f848f48e8d1da30f1c2094d97a03e24ec499892f0312379a4f3c97901b6033c36786cb0d82398c32f865d0cb618a465a89e70222407c7ad8de700560a14499897523d625dc08d81590eb6365c77480a123c929be8e8805d1d1a0edc1ce49e7996a398c0888ebf1eb6279c1b18e2f013234c48f784d90942129c76881471b2e04ac28a89e893cf3afc731811114de026469891ef13cd3d6e1648f5b06f547be08d80671b2e0e8c80983c71d1929be75f8e63022238bc1be8a6f1bce069403584d9144a128428a8ed094df0a140e28a6e93cf136425084a71da2051c6cb812b13cd407e80f8e6292f31b3c36586c11cc625e408880cf0cb6194c65a80dd133e26b42cc89aea3db09841be49798d961b044bc86cf0cbe197432d91ed23de379a8f8c12701cd41ae01a906aa3df398c14291e91d1a47bc0fe8e2f023602646cb8ebf196a34c41e39012a3df01ac4dc80dd196947b64bc80cf0cbe196c4bdc06b034925e606786cf0d961b04731865f0cb6194c31491ed129625ec2cc8978a3cb0b5c07340cf8d9e1b2c360865f0cba196c3298629019e479465a91e91d1a00ac731811101ba47c43a2875d23dd47d61788974a3e70fec8c951e5a3ca32d2511c0b71445479673191e91d1a0e0c01791e50e8a1d0c3ae876901ba04448f984d300d6019c08d8d97014215ac05d8ed1050a379c24481ab08aa05b475580450e6547ce73189a3050a379c01b807704be38bc1be8363134d479e1fa8412a3cb03748f840cf8d9e1b2c360865d0cb6194c8f380cf23d23a323a3c3b70e8d033e7318111019d2bc609a8fce819f036c65a91f11ed61f843a48fa70e863bb41668e6315e20edc75f8cb5019e0264698803f07ea01f48768413024e3b442858d970942046c26c40cf81b638bc04d836323ca05ac0b084d30a2a048c0708ed1019e45728f2c36302d6142c28a84d909423b42578ccb501b647c47b587e1059a0f2475f91f323ca2bc28f9cf6b0fc21d0c7768263013234c401f83f500fa104c0ac91f295e33afc7318e2f06fa0d8c57885151da2038422b8484a3e72884093811b1b2d47c60e183c900c9479e36586c1196a036c0e186cf0cbe197432d86530c52479c1db80650e8a1d748f48e8d005e036c731811123df398c8f591ed850a379c80fcf19006e38bc038811b06fa365c174901ea3d724cc05d811b0142365a8f4c0390745479e8f3839d1d19479e75f8cb5059a036c0e183c700ca3dac3f091e5090a033c07051e58a16148c20983f11da1478e2698990a3c313dc8efc35d0df147768ee8cd10a82336a8eec5450a8634128edc11f00ed476630c86151bf146d67ff8a8580760e8a541d1b5150a161454151d7841245ba8eac03f208a017a55cd1d515722a9c1778aaea3ab475455482fb153d475617a83051539474e017903723a1032606680c9004d47461e3802f00b9473e1fa807e9ee30fd401f8f7100fd47361e283cb164d46ae8d591b9190520ee7748eed07fe20ea8e5c76d0fc5064e0e38285032547263c0876aa38f3c140c951c581a6009a8e1c56d0769470630991bf8c3e39da8dec3f50101020e02583fb010546ee2b68ed8a3730f241e18e66a3570f141df83cb19012a060198394941f46ac5404a0d941a170450751b7839a071c62c483987d2173a3d5c7ab107146d62cf8589161146ce2c3859d0b422a5a8d8c6730ce217c28d7c04b007e318a8d6c03f00bd41de0179076a19f433c7b3cee71ecd46ae2ce85a10b262a52540ca810b2a167c5834a81950a164454051a9824614028d3d18b0772)) (q (ReplayFast.packedGroup 6 0x450e1f783c12411420e25091429f73129c08e84dc9f5b044c8414f57842e01ca732c53d20f931fe72391cb0ad5060e0c18c7e9cc7100c1f54e5f8f021e3272cc54512ad39461f8850d0825391e1f8927a9c7f00fc8764db7892613126b1c38b1f71060e0c18e5099f700fc1e490b697a3005400c8fac83072f4471f83c722a63964732850b0a2a397c25081831ac6046c26c842723521f2c3a690b7007e011467d8e47081604f47ab418381ba2f4471f802f014204140c184271e5e46a20c1cbd11c7e0f1c8a98e591cca145472f901319f6041405080dd0942142c017838309b2476485b87430e92474c39987450ec2398c05d9281030601cc01b8db69cc72f4471f83c7005e0e0c3ae87c301760e5c39a81831b6e08541038e62a3b300f40228fb11c8d39965e88e3f1cca3b443ef87e11ed60f1c06e91d900c915ae082856aa3b31f0c5e88e3f005e16541cb4fb18712101c250852308aa0fac7bb84ff09ae3e840a1823e9ccb454c72c83ed07ea0fc41f783f319f6397c7238e6500a23ec28a9cbd10eca38fa89fc2150ba93de604c91828ecb146c1e3802f085a0374089873f9ef21d343b2873ea25f0374877c10521dd398e8ec8e62831b001c0c64bd1815e2f443088e62a1ef014437250df843644ba84fc38509260fdc3d24df98bea17cc1ae85b909ee1bda5e8d09f1bf22f4472380450056017c86f81cd1b6e027c814509f97a2391c0228df9015e0fbc3a187cd2412158c7b587e10e861f6477683ef102e39648a98e650b62427c6b190f7131e33ea87bc8171cb20e1c206916b2172397c2488515025613bc36f85f0a13f0e1c2538efd2172397c20690ed19f537e65e883c31c8d2f469418e59015e2f441f684031cbe14349428bd1080e33ec01f84031cbe2f4e87b87dc97a302bc1e5803925063964057913f070e2f4c5e883cd073e109c83a8df907d6427c2488e5f144713041f88f11144537e6081803900ee083c6fc92878c3e02ba89fcbd317a2143472f83cd0dca004c89f839ea50b0f2c20950e587fe4392941c43b14de2f4c5e8854f0a920b9c057860721a63992141c3f50506205a940c53d0206019c08d8d6301421ccc05d816d04fe060c0d58db6a4ff1e8c0c5514ba2960e5a93ec1c503e200fc0168eef00bd49ee28a8412a24f00e421d839ea1fb0fd440b49d982362762777c7431dda1d143c58eeea153449c3e547a1877e3fe22fcc3c31ff1113e09890fc85730c8485440c5818a0ae43d0844e8be717e41f185f28a03115c28046ad8d061ab20a7c0d7029d49e61a98238a4ef1e1439d5275857e0a3e32f828ea4e7192c15c527189a61b62420c3530bed1b8e42086e2a4df3c5477481e903ca0f6c00580eca1ff100487f901a852f1b2426d4049855e090a023c04700920a5a936c34f06f50b161628f40a4d70b1432c828ea1830fec860526982de062a933c6c70ba5499636885d290b7216c01352638caa19fa930c759100d486e24b82d72436259c8bb525f86560df292ec11f249d496e08d80769df305bc77c52598d9e191292bc051004d2bc61ff8af0a49f00dc92752558c8a3f441c6916aa4a703747ea5251806e08440394fd3892e0b5c90d800b1fa5493e1088076a49b044c779524b9fb641728bbc5ad22ed251e050875d0ed21ebc05e80ed0626109c4a35249880e014441a83b1024611142765247855e074a922c2c3051940ee201903aa48711548f5524185ae07aa91fc04b1ff148f611980990b1948ee050875d0ed21ebc05d923981ce05541885237892e486a7fbcff7098948d67368e8b246708cc2c642918cb20a42822d04500b9460e1199182a4631f84917cf6b245b00fc85b406f802601ba915c2d11e7140060099000a45300742ad83b2a44f00b486f52258a6215ca911c0611fde02ea833d06700c14886142897c87b301141e191531df50f5e1eb800d07b2486c16b921f8ede48763c881eaa4370b5c08780eca4330b0414652178aa2152c3225215881602427b8c2271ee1484e09891d4a4231034028856d0765077601787df0fba1f843e187cd1ed607741cb519387f6464a907c5510a960b9a860c04b1dda1f34860807ea41b16ac0fd82d707ba1e9c3b6879101da002c8c44f0f806a3c3c3e487910a0e151c0b781f90b563c1c8c485c704fe0b5434e833aa417085c03a505b892e416a100c1150a22124c1004fd39dd23c5407581e502463f4a8d4c02f078e0e52872c4930fb23bb428890ed026200f487251938f9a3bb4025919300fa11148d45209808a0eaa903c62b08851b961c483cd0dc94816028920387121b92900c37304c947fe36385d6a3fb0dcc0e8826ca3f712848b34345868a07aa063c0c70ced0ae615c8666a1e7014c87951f9823644aa8f7c2cd1352393615781d893530b3407043659c9a0d944d44e4d86ce37d24bdc37d142525e606786cb0cba196c4bc861b23d239da4bcc0cf0d9625e430d8c9e92f347e472691ef12f2033c365836702220374900816b02c2145c091897b07da47fc1fd8eb723f61284280497b8ca61974365897923de39348fc811101ba033c1b3920102d6197c32d86c10d9e47f42448f5b12f548063bb8f6b216e00fc8ff497b890a12240888367071e145c3888adb14520a142678eb71bae25ec16683cf01c2100c0658500a3fb47f48ffc0991a3547f62228033007e) (q (ReplayFast.packedGroup 6 0x2e9c03c85d925d642dc3a287430ed21cd491d894724de039c0b8828106c2049411452eb807a011420b8e08a4ab04ac97550c3820e430a3fec511040204543fe5031a336495481850f5a1ea1d12818c6131d6e40c499950c3a6321dd43b491eaa06300dc01780dd1f5a3ac492e80af06c604447ee8d812122046c03b81ef1f0247e421390310e8a1d243ae8fa725e2058404e90c29f0314a41be8f8108fe269a7eec12b1fba15aa978c11101794bae08381609daf102c76b52558c26466c01792551d621f5e01780dd0d3e10b408987d6a59b086c97881aca4ab49543048ebc9daf04f476b525581ba148c6018c0124aa42dc3a287490eba3e9c9668dd7038a4bac6c0813d023647e436e843d086a008c88152eb81ba04140509223017a0a142139309015d4b36291840b24ba02bc1b181f3022205840918ed7267a360292ac03d008a105c74a519ba5d6327a37cc3510df11ed63da8314818b47dc062518b892640e2835c21b0be51b0635a86c124a93f4e02280dd22792a360878fd2818b1844062473d8d3e10b408985a5a3361f1a1b2c69705d1031630f93270c3e31ac1b28da5081a31ac017838f2316383c02881d5070241ac0e585450f921f2c96487850e7a1d34713806500be115400383b5151a063c2b185a50c3603128c5cbb3176a0fbc9668e4723163b447138e210a16147c2508e2f20a61bac99c934389ae4576232872686cb4574707805106ca1d9471052d58ae20ed21b2d15d1c1e497420b8e270a2a391c3ef87e70ed21dec1b252bf820e47ae16b92be86cb37d45d98bb501ba15ac088816b1aa20d949a18e2ea2bb4b348ae918b1c4145761f792cd1da2147c717850b1c8e389c5d98bb524ba37d4250933901ba044426b842726893ec6250840700a20e2422a85231f62206c8f5915d09ae0abc14e871701c24b529a4c7450f8641aa5e2c6c917894d1e0bb853aa68b00bc3eb91a8a6874a6c2db92f6a68311448294a1b85ae041c50d533f8d82135a99ec2d7128d105e1c48416a06303748184bc589422f1299dc05108aa0ed299cc4a120a6114435a80cf24a9105e20b916aa66f02b439953359f5a38520ffc1ff0f914cc60b793308ad315a498f53339bae13a60f884e882670aac09953318a8e441a7efcfdf01cd4cbe1f783f11c194cb624d920ca6573b3c63f8d948ef31bac3bc5329806a424a993c6071c5906a613b827b0c5e19042ab81a8a64b0aa40a4532385aa07b2990c5ab25894c660959318a63f16ac0fc904ca63b00840d1531b80664b2298cc1071f9908de11b8f9c8e574c647ce834f06ba1caa98cc35b069a1caa96ec40725b907fe0ff85ab2631426e084802f01ba028484d5023881604f481181009ec704147b153198f221e145e1824920994c5e24b9314a5f716ac5e187878f0e171a3fbc16b0fee132276bc4ad0a46497476b92faa62b042426053138036046c36e808500e14bde97b85290d6a1b047aa91f8a623032c05286dca61f0db428b8166a61b427c3fa8200a617427c81ac4930a22044c216903483830f5404481c0a613148c250811f09b14c1e08d84a709b94c162d492fea02f03742b581050142405a8bbc1f3020e0b5c8bb8967257d4c0e28385c6a60304ac24d84eca5ff126c83d856aa41b041c90652fd822610b483852fb82364be625380fca5ef046c97ac52925d94bce1a78378a5e3048c7ce52ef878a0eec1e48c8ea3ef0f141e492eb23ed1b3e97684d90d9e0b9a976c4db09be10f417352eb8c263192974c36702cd06861178095069e09a20ccc1a103314b9e13b827b03554b9695d80ff014e43320a0c04d028121661c483cf10b14b8e1f485d2a5c3013c40e52df845e025296ec6730cea01441da518d885a463434f52db8a1a146465852d9841a4b5e36885d6a5ab13dc27e8488a5a715140b79106a5a319cc1da52cf8b9e0fa426b52cd87de4b2e02281dca5934a6472352c7987e15ac64e52c589361e9289cc4930b5a44e2961c0dd216e001405d428b83a20a2a960c497092635fa95fc49b025603aa95ec27704f20cea95dc27d04f203fa7c4c5151f114ae62898412a56f102c09e809104aa025a856c4b121594ad61f485d4a567114c32252b1803200940d1428b85160692957c3e30ba94ab631486390ab94aae33a80d705694aa6363916ca54f0afc936521b84ce09a416381d6a427196c2ae514ba13e1f727b6cf6d1ca1441e01a914a832700c40c94b2587f62c9282bc10920ad3f960198fe49ddf0424883464b83e23bba062c64b018943fe11390fea3a707cc90d51b987fe484a8c5c3ef231544f61e391d282d3012c0b45069806a41a27d0c109227914862018520882f100c7d043d78816105a007c00f07ad43c601590f0a3670f2c8dc4a83a3662a0a8b8c2bf22e145f61ac917ca13300d484c44478066111a8cec3fb2339470e20291c2a37710148dd50eb895243aa7e5c40d1f953fee0868ffaa4eb102c0a1835b012d0ca61949274a54b00e41cf52a387c6174a950c6d1041a174a94fc5ad03d54a76399874300bd4a6e25389aea5333db41cb5297844e04c487f52958c0e02ba949c6d11f714a463c89188a51f124c276528d8bc613ba945c6630aad3d467a885f0a5130f1472352838ebe1dda008c76100214a06399874321b149ee01c8076a3b3037405d51a5808a47428a9d1a5102d) (ReplayFast.packedGroup 6 0xc0450e806b1559285e13b82ef05e60bc4551806b142d2e3e9a78c76906320c403241d180a2101c96e81cf03a22e3a5c9c11527892e3e89693d08f9f14d42ba47679d6a144475d449f88a648ea24ec1db244a156c0d3437783ee4132143c3eb0d964332140c5b505d505ce1bb87308253181c9ac809902524e6c78d820f27c504a6094935901320e1401580dd26b605cc3db8f1b0206083c10580af02420f5c7fc93c31bad05ce015929f1ff241b46e94129a6b2026491c8099233202bc9ac802b01ba04a43db8f1b023607bc7fc80dd00560114088838517262e3c69d85f905ae1f3c3b48fe7093a127c3b3412981ba00ac04c9199015e4d6494f85fd20d2083c03a811b1ff20374015804502220e145c98b8f1a7617e405082d70f9e1d743b48735017602f47f380e702e205cc14382810856127c09453e7876e449a9adc3b726b202641c2802b01ba0ef494f87b71e364a943ca810303de083c10584270a7a02bc09083d727ce4d6c6eb53e7a7864d6e14280c30ec61e149ad523998a64e6c91c87b6a7cb109c95253c39ba64f0c6ea529fa53e36ea9cdd29f18a541a69ac90691bad4d6604c8f18a0db1a7c83685f8a5e34d641ca523b814e4e6a3b3c2d701421d743b4923b0e6a4bc40738651050205c40b98129825204943b353e38bfa327a9f0c50508c214229efc13d012d4f761f1852308a2457a63ac4ad027a31d29edc0a721d54f6634e84c8a59f1b1496753d78a521b1496790b50b9d4f5636285d68bf301142fc53d1812e096404853a7825615ac24d93a6a53f17f49e89069a0d24a7a9e6c1f727994f1e06e82850142488c0c08010a53f02641fc8385193e083c2d6807500e6004c91c8c9b261632742059377012230fc09193c6a473040c8cc811b015e30fc0fb828501420b5c94f878d0f1e1d7c3b68fab24724eca008c01127654f4e4af924512294f461ec8c82a79f24cc922890ea7871a9c9e153cd85ae4a7a9e5c497021240721ecc02d03960f62834c04520d14f2600581ec97a34244253811b17a1419e7ca90b69ff30f0c02281cb20ce3fe29e3c49720f741ec82e53c58d4e13229e1d1390fea36da9e0c65f052906a69bc820903514efe3088ea8a77b14f45e153bb892e003c90653b98a6616ec3148558a76f16540c553b58b2616845e153b38062044414280baa53f05bc94f53b18936042c16b816f0b5a07dc90f8fe683230a140c853af8efe1dd29b6c1fb26d94eb64b380e6a7570f141dd8e948283102c0a053a98c661572909c38d07ce174c90985d0a74f1da440184eea74b0ff497f51c78ba6175c2d9855c98334ca42a291c6982f305c60c82b4a6f719d424444cf899e175292cc20d26f502361f0808d02010476368811c8d7b1af492c4f898a363e229d1c51d1d5d40863a887530f863dac810839681d7039c075800b07b607aa9d0c57d23394e7e8728caca73b0e6c07f539b886a10929ccc61b19694e5e2508a04a72b07440e782b4906f049c41b905aa7270e5c29e85d6942b0a1450a539187de45d2961c285258501660c5800500b202ea96dc29d25b54e3e1828a14a5b70a6c1214513a5b632942898caaa48305bc920538d841a175c36690429f671a947d947b38a3e1eca8ffc20d23fd4e2e1f484dca7130fcc6955387869609aa9c2c3ff208940de8d6853d206d4e0e093905aa70314f496450df8f821f2c776874d21bd4dfe36885d4a1bf46b486f8fa295232a443848a7aa6fb04c4884506b8ac641aa9bac2b526ea09ac1a885f6a6eb08b49ba537b86ea09b29bcc27704f6068a9bbc40b027a02429bac23105694dce28e873ca6e3149c829536f9f9e055c8f3536d85ae462400580e6a6d70dd41325369895a149c5025367819603829b2c3c9077632629b1c4b307d50a2e102828aa6c3151c1b04b87970a2e1c15a535f87fe1e929aec3c919454d6e0b78190a6b31f1c3b080c2a6af0a145015049a0921a7a9aac0a10e65411601f9044a6a719c42f953518246039a9a7c49318f14d3633786710e5d4d2e8799202a6731b7c99c5345904220f4396533d8b560d82376c2310dda17ca99cc5630bcd3d5621e8f54a03b1a8480e411d894e047426d5337885a32a26dbc5111b6d4cd624f8f62a6670b5c9374f73836a3dca98cc34b063a208298ad33700b94bae0e683d8a58b0db40b551f7871a05dc0134e498a4e39228f5c57d0e861f348a1519b8a8a441a7f2c4971fc9447e2139110a0630ff496250259f62464482e4fc38d3e409c7d8c497085a4c527c0c21f0b5a05bc8124ed78d4e043c2624ba388aa140a4a3c66f091908a61a6823a818b47dc062919b206238641148d9f1e1a1f243c28547005e07e4409c1cb1785136608380dd050a3f0a114d0311c32466c1148e17266a385c92e80af006e00bc5d18d4b094e424408d807701ba04440f7894709b2109c1ca88130f9600143a690b6928f02bc29489471f012e8e92e80af020e47ac88f876a845340c48cd82290fae38524a3c3671c3908a692e80af206238648cd8ed70452352a409c3951e5a4bc21b0c3971026171a114c2d703f6028408880dd0a462e8c5d3802f070608a47d890b70e8a1d743b487352476251c97880e701da05cc0b88281050e0d842158125093e1d9a7d8c1fb01ba001c02291891c121e347d8875f084e4bc2114c2d70142044406e85231746))))) (q (q (q (ReplayFast.packedGroup 6 0xf402b91511662453c59a903b0c6e16c477e89e91629247e1e587fb8ff62d4459383f5007e24a448f8fce925309e413e8123024e04c45b9898917c51fee1078387007249ec7bf8103007a24a41e983f507e60fc45888b6716ba43842d88b4b22d645bc5ab869d1e16146c3fd84c4925300e41c38f7f007a083c93d827904fa24a45888935162a046c59890fd0fba3bb4876807d13462cd249acb11054a0a9c01c83871efe015c01e812700fa3bb43ee90fd22a22cc2494c2a5054e00e41c38f7f00ae00f4494906922a22d5a494c2a5054e00e41c38f7f00ae00f4107927b126a3f3c8a490ed00fe048c4948f6b0fc243f44c0811b16fe128411390d31709260613c827d16f62624606493580720e1c7bf803d123f31dc3a9491180724542423c74d23591fb601783c7007e40823dec5bd0c8218bc13b817d050a080c2a3855f1549078e353922081cb017404c87bd01ca460c009817f0466163431e862f05320a9c13c80e103c63c6478d820b0fda27249898b3518262f2460686db01ba1a9c49547ed84f209dc3f680dd1232246c423828505ae2daa423cbbd013e0f0448f47ed84f209dc58a8b1916420a1416b897283c70a9c14c80e1013203948c1801302fe00f47e582330b1a190431782790fda27240f18b1516522c9c59c83ef0772454c598919916423c6416b855f1632151c4c141e384f200ac06e88471236245c4888b7317aa02841e081e32501244606e83c7079e247a3f6c01305460a9c59a814917c64c4c3b28c0c81cb026413d827904fa03944e48c15166a04a45f9838900a2009c01c8be30eca275460640e58c820a9415182a701ca048c0a487ed00a214823f6c09905320a9c13c87ed122204a45ba80e101ba246c16b8bbd2332082c5f88f1b0eca2f52488c7ed054a0a8c14c82a7170e2fdc1e087ed17ee011404c8299054e09e407080dd216e246c3a282d70ed22f3c82e91991269039604c82a505460a641538279106a1fb44c08b8717ee30541c283ef078201142058091002605fc60b85ab01c2244406e90b712361d1407287d29303026441a812917e6102c048801302fe18045fa47bd80ba0a8c15384e10f7a052404c8fcb106a24440958b8502522dd249acc0f02522fc2488c8350fda0a6415380e101ba2442419c1fb27751fb659e812916511ef61f8805d05320a9c4ea87bd0fda39443ef87e11ed603847d288330eba026449a817f041e3c74014803900ea040c08c8fad17164b0c5dd493589263eb449a8929807224a249acbe701ba211c81c4929870e3dfc01e90b6906719043178fad0226026459390711e3600e478c8427041e15641d14807846610342d885f48fdb0edc249851507e20a6413d82a704fa038404c88070fda0e240289249004e200c01c8fa525fa2c9a403c099076e14541f8827707820f1c4038bd501ba3c6478d8919171a082c1428bbc900f124c9248835100e048c3bd924c8fdb0efc59447bd80ba24d404c8981166214541f884e105320a9c13c827701ba03844928919123614ac37e847108fa11a44908929124602e4328841524e620b441987ed0f7a10cc4128fd51da126065988299054e038406e891e926b0f2c598405d963626045d789350a1609ec13e80dd00ba0edc1e083c7173e2e741c48039224e009c5d5803d00a2044c2248b4c80bb2ab45ce838701ba00ac13d827d0072009c01e805d0e8a1d0c7b587691dda1f842b590ed1ca22db45a6931317552ab61f88fad1da22eac3ef87690ad62db44eac11b155926064c08bab163627545cf906d87de0f040229069902e408e3f08c779ed642da4eac9d500a22d3458d89350a1600ac5d9c0dd17130f2c8f249d5963626045d587650dca2e724e4c4ad2045268e0918989895a04024c0c52312691ab632686ac926b27245cc82a305320de44d1827904ee24d45d5851b130225dc1778988926b268c151829913920de41538279126a26044bf815f01c2246a49ac9a305460a644e483791732044449a811b05ae2db249ac27904ee24d449982ef126d27264d18299054e272408f8aad16da2c6c070810521c527265d5851b13460a641538b1b01c2037449249a3853209ec153827904fa268c5d5851b01362c6c07081130eca03745ce89d5135621cc01c806b004e270404381df1391285e10b807693d3028482b49a39346285c5d78515023e2ab45b6810513d12ab625392ba93d32ebc15182a716da052409589e89547047c36882172579285e4d184a10c8218bc08f925d09b64aec7d48b890d921b445b68b9d176e2ecc2af81050a3e151c51a49a385320a9c13b8b99142e147c28d8bb717562ab40ae815f15460bbc17880e1134601ac4dc4aa3973209e413b8aa313960a6415380e095470c145518299054e09e436280e113ad2ab650b851b175614545d784a10a3e2edc5cc82a305320de413c827718ee2b3c55186c509b62ba41868aac98ef285c28a8baf0a362eac28f8bb717320a8c14c837904ee31dc8348bb30222284c03581fb153d41a625082a305320de413b86c509b62b7417e8ff980d62a7a63bca170a362eac28f8bb717320a8c14c837904f209dc17c82f705f62a8c3628a2b155b01ac55c4aa38c222eca50ec27904ee0bd41828ad0942f2e64151829906f209e413b8a1715b22b9c17c82f7144a01ac55a4a1784f209dc50b8ad10606) (ReplayFast.packedGroup 6 0x3f5e0158c789fab01e404d80aa9cbb02640624e398a3636c601580dd1cc502ae05581ef1b623c6c71c4db198f24a1c6f98fd5015607bc73280af005e36c467a83f5007e40847d78e5d20fa437c85e4db1815e07bc6d88d5ba30601446ad4187805e3dac3e28187235936c63038e5c815731e49438df31faa3c646d8817f002600a401c8e3901564a5472e40ab815e0f1c1c1820f20fa3de429e8cf5072e00fc0b787c1227a3c1c05587329fab02bc3088e5a9f7f146c8f24f95805a455c8d64f81a3061bc48804e65879602ba731c3ef0782417a2acc63f0ab131de10a85d098373d4411c4c178be23d447f14c1588c2365a609c36d030515362a6907280c301843d18812981f16248ce422188020882606c3c920252fde1f78bf5877a4b2a587c713161d2bee38187090e022bea5f9c35904812c3e3878b0e8f2f08743cb882697e3044c2244be7826241125f1c13520ba3b9c8844be180aa1f3a4a2c5170dc225148ef899a8bd717ac0de87ce979f046c04c87b69793046c107927a977b1b147eb4baf88a612ca5d5c53d23d12e7e1b3816a971b1da42b54b8ba3d249ec2e684dc970f00ac98a4b85a2aa1e525c0d2e309b52dfe2b6904096f714c48394b75870e004c84e4b73895a0e247314b71901607b25b6c21723b520de3b48eed106d2dae08c882296cf020477380e696c7149425090530dd61144360934296bb1b94009915096af12a425583e908121bac8b785d10be21afc8914b51a54a2d3e7f58b28969b085c5a5c6c722dd1eb6500806b12b514de08c924e86230b5c93787ad062106ee0dd85370aed2d1e0939108967b400c2e34b0b83e23e0257acb3d168e2bd43848b0a968f1c1c38a8afc967b1c4c388870315f1033606580cd01212ce62d9853a966b11dc8d040d181a203bc8314b319f2a4ca2594c38722d513d60498359012113c627a84f107d52c9e362916e964b026c78d4b2188123f62210c51d2589034e21080d301512c6e01b9168852f14a414b4b19929e092c4a447938ee21e4c8054b1580ba2f6a588c35106961a6a369c6d3066d2ab60288407076509ee152829903b209ea552c1cb23592a761fa8fa2943f08242ae4a1da5323b42501c4091f7d09ee13d8277006e08540d149e584f609f41c4925693c716c48b5464b807e192c4d149e183e2298249ac2a5053209ec49a49d3807e01fc3a98f6b1345272e3a189a280b3001c02c49a387963c2a489c0dd1225263637d87268f2f1e5c12849898a3600cc8a9842d07a6463a4c0c3ef234d25d61b18856927f09e413e80f9257602141f28f7e926b09dc0ec81a29253278c035893e90eb04641cd47ed90164c7a3ded1650989059e1e090b681cb25d44bf82fb1319017630f805c80cf00e410a87ec80bb0174072806702ce18445b145bf870e00e47bf43dd86ea1b6a0b3c1671dda16fc1ee83f50f7a2cc401f89811f9d1ef61ee85bf1252059c1fa863d0c5e0a6413d82a704fa24d408c80e10db621d401e804b007e2ca459c8b210712009c01c803700da2c9c3de8b1890eb3bb413c827d00fa43b40918101092212b459a8bc9182616ac35380dd10ea1e9249ac3dd162a0f2c58a803f204643f2494c39b16f62c54494876516e524a65bd8b810c7a18bc13c82770f6e49ec10582610db62dc43538115143e28641778a2a82cf16fc1ee87430ee61f743fa816707362dec58a85e1879643f20b3c167166200fc1e590b682cf059c3088b8082cf43f41db851b02060a8c153827904fa04642f092a5084e130426484910202048c0a6816302ce1c3c49486a7143a149c60d492981ba2c822f0c5e10a3624d4494924d164d24d628d8765085a2e4c59045e197ce1d9459c419182de00c40c845c38f6e082c09045bf87ba0a8c15389d5028a16fc3a18b1513aa00fc06e90b723a20edc8938b728b7f27541fa8eed0f9a16fc0988b7f09422c5401f807f0a4628145ba83c12286464c2f08409170916fe7e78b1487bb170c09383f5126a041405089890a36125c82b905b00121db477483dd0fea16fa4c4c3f513123bb48a48b3093131d0c598803f01ba404c87891d1076e109c9528be08b7f16fc262498387ea049c7e787511f4a00fc28d8109092e415c262800d0b7e1f4a2e1c2a3054e038c0a285c3126b2ce480990f1076e0f1c21392a517cd170e09386410c5e24d408f925d041649ec2af810513c2170c4f5494182de00c45924935824e0fd449a82d7164200fc7e787531ed6037480991d1076e449c5dd4935824e09e44a0893516423f3c3a88769130604144f24983820602840734935820e07ec4f2806b14851fee81c875087370a8c153827904fa03e41cd92ba8fdb09ec13b85530355019e072805d041e1fec4c1893505320a9c13c827701ba1d9407087ed202604145ab8aa3169e0b5c4d2891b139626ec033828506022d2c4e9826326f11fb6107893501ba00bc3f689d5168e00fc7b8913d1cca2e123f6c76501ba00bc5ab83f5007e1fb48228981a1da048c4c0493596220fd449a9153166124d613c827715462c840888989126a2c624c4c03315462c84088827b04ee00dc86a81ab023614f458a8397024e028416b91970f81260e3fd838f239924d614281f714062a7408d82d71629247e16b8a428ff7083c15282a70ff60edc48f8b11164e0fd41c3803924f64a947bf8103084e)) (q (ReplayFast.packedGroup 6 0xe47bc8c7118fa0e0c2d680af1fee10442488369025231cc203858d155a0fac11587ce86d3026422681dd048a027c2c6822b080e02bc7fb817f007231c41c180131ef231f42d68411041e01d400c87a7171e0da409047a7880e31f42d6838317a230e497f881b01551046057841118e633c404c817f00263de40948c7c88231e9c3c887a50f821f4c40180990b1a086c8018c71202e313499483b7240a02ac2089248a02f02640288f7918fa3c74805c60103b9400e78d8f1903de41346264ff787e60fbc63e923d18e53fae36284de99e318440ee414b8a3633c440b405380a6052a7ecc4d3065e1b627ebc02d00b53f567ea8da1039a31527eac1c70396319a4b3c2d7257e05bc4b391889e4f18a47934fc795ca0bbc57b4fbb8c7e18e42594b3d9f4a3da459e4813805a204a407c5ab02de171c40781ea9e4300d49b04539804a05ec31f86390a724d8a789cf2304d539562c48a949c63167c2c28591152538be7928353270d38ae154829b03a538961c3912122191e4e3c987fe9c3b0fd441b90fc9c27146c7fb90fc9c0f442466793909aab16c420490b899db1a9c5184c6f80962f4a5dcc4ad14092ede0e58b2982de39521a4cced1c3a2edc1a48e070f6e00e45dc9091023e35541a48e0700720e1c21d8c6f074635747158b2913c6420c2dc8810977338747098e24976f33b41a48e071c62389404d840d1c3a0e1c5db8bb9007210ec1d186111c5e16c42a4854f210138c670e8e139c6231bc28d83491c0e00ac06e83cd1c263be60228e629c63387428d81130692381c637802b01ba4a9421383cb0e7d36a63fa907099db38c43038e1c95af3f44594484587d24302283c1f920350d2663783c918de0d24676850720263552283c50718dd1a16050810b01790d266378ad71c4a00cc1c18bb71772037470e80c5078e141c6aa81050142357471584a10a46102c1a4811f030617947098045234a44f43a2853d278e1d7439a8da923b205b410a80371f8d17961c490d308aa0fac2da915e8693102c7dd4047824e0fd405081050a2a15ac41d92ff274e433c3b687730d0a0d242f2875502c645ec87680df008e2112730c3c51f5930661e48fac95af31bc567c3c90fad211e7f391911f611ac621e90828d5f048c82e46aba69246b2283c5070d6236a40e586ae8a0f1aac7178f1d0a0e072c6d446b187921ac486a87ab9cba026a358c11b0fae3892357c02f0792141c35786b10f961f143a687e11df6384c1c48e1d0c0e391c71890e91c551ac699483951b52435408d842d1c491abe01783c91c5e39747898ced108e1f2a355c6111c39141e3558da91e3a00dc29b8e2f00e642440c18f130a8207bc71287c90d4e141c8a046ab805e0f24355807503de1abc90593311c5d1abe0f78183050a3062355c02f0206046c08c8e25030610b414280dd25e11a0e33084430c7e3c82138c6830d561eac13846238d5e188c3584ac784ee0b0415a4ac5869e0532527cadf15ae13ac5274a49861a0bf45674a47948e2b1452484eb1591291e5638a4709c62932563c4e509ce2b1a569c2f1060e0c045694e5ba1da3bb43ee83b71c8d2f4e5e98e469cab0e1402283c12539392e04d8f1c9abb04ac6ae46ad85f61ab2722c387242538ee01590169be708148fe4db383e23be259cc54b1671127e257849e9b63004c9894d5f819645f2600c05d1801206e201881a99ef00ac911452f87d214ba0eec1dd015d31ee0e592d297cf1a441f54bcd81ba2fc25e5c0a1021a433a438d03b00aa14c4843907309561e220eecc7b1abe077471d8387179a2f2c1e68be719ee101c9028d97155a02ac1f885151b6239542498795254a14c4213846708c241cc08980dd20e226ac43887f502421e94258910a9b63357c0ee89111c752f9e1e5803f07ea357c0ee8e3b17ce41a472a4be796ba00ac05580dd17cd357e7228c7b008a0f041f7906903ba38ec7228bcd179639546d8843b0a16145428f80ab0306420c86d8e611c9611443604823895a04f459041dd9046357c63d8df3078e396c7328cf71cba36cc73082331ef2163401e8e4507de07748ba4db39b6631ec4118d5f1cb60f1c1c183f30b5a104c3ef87dd0fa640c424b80ab0a463952732c1271b6936ce72d88231abe31ec6f983c7071e404c67b8e5d1e3236cc1c085451331396e4118d5f18f637cc1e3850b0a2a147c28d8e5b1b66404c78c809919ed208e63d83c7005e208c285851b1caa47e421380dd1cca0e5472287cb0e9a4692411cfd718f637cc1e38823013233dc7ea91e69faf31ec1e381030236262472a482398f60f1c7eb91e71c8e33dc41180aa9faf31ec1e3802f0fc23dac85b8e65008a39127eac7e11ed631ec1e3922c9f234a243ee8eed07ea04c47c84db587ea00fc6da8ed09ccb31ec06e87651caa129c7328cf707ea41148f281230262142c50280aa9ccb101c72e8bd09cb702ac72d8e4508aa181c7254e5b806a0e0c1dc8c7b0142011485b8f990e89394e02586eb081237d62fb85f10436158c8574df3a50e37d26d8c0af008a36c26aec56b0a2a041406e910499eb46742be8396906f1f7c41b87dc93b300b40e2805e815702ac4ec8cf501324a1c6f94c79872e409c2624b3982ee15b459c49d99faa31e401f80af07ea113472d820f1cca3f5c06e90b7202641147b58d5d02461f8440b89d91ca5) (q (ReplayFast.packedGroup 6 0x1e7e049804d04ce06849ca4289806e01c2137c26f06821e7c144506985961fba326c37b24da0d2c07e42898c9a0c141445063864e4a9a162c659058940de07882e281b303648e246f38de63d3c2e94e4fa1aa154c8468e4f09aa44fa790c42717552e0610b811f0da22e02777c11f241529b600a80fa943f287c2e74a658b5a0fe43ed49c381423bba0d4c9c31802400c02e8ba50792083c7908b5314ca00dc0d44a659386300402e8f21174a083c80188750c8218bc15282a3053209e45c8855d03ae072c2a2907d14ee299412181df14d93c865d2820f10ea190431782a50532026478e8d5b0aba075c8e386371bda09b439187ee835300bc43a8ba503524b9c0e190369e0f072c8dc4cdf9dda38fa57fc5a908021f6a4e1c05d19be02bc2de88750c8218bc57f855f1722151c0fc8ba504162cb414c82a701c203744e14cdf80ba16f457f8b9104062cb41e489d095ff21d45d286410c5e00dc103855725cd27b60fd89d182de151c2d58f0d1e423c1c3e482fb2521246606e8285123121d60f18ba48d87149c36141e380ba078a31ec6e1274d078e01c81e30132417c5968f1902fe07bc1058b91180202bc0b7802d0c7a2ddc16b91890f1a1d7c26c463d815e3004596863d0c5e0a64153827713aa2fe436d80e10d4e037414289d083c7078c2f6c5bf054a0a9c02b41e3807227940f185ed10ea02bc0fb81fb1722019c60045ed807227945a98b2d16ee0e6e8098cdf21e1078e0f1803922a22fe20f1c03913ca18f4317827904ee12d40f1807324f617b4057839b00ce4de436d8263157117b65a98b2d05460a64153811916ee051407081270bd90e6e5c88b2d054a0a6413b80af03ae072c1428a5a83c712d401c89e50c7a18bc15182a7040e082c10786db03c601ac0578b5318020e6c08a86a716ee05144f641e38c7a12d431786db04ee02bc5c881e31801299e57d8b0f15fd299615285d114ca16c43e7857d14cd417e04c8f1a8f43012c3d04c0580ba3012818c511251d408e02e8beca02f01745a9480b9016473a5d2c05d1749400e02e8b2c930b08745a9482992fa0bbc4c247ed843a1fb441444fd89fa0d7406b86f70c76117a712c54f1c493b7601f913c87333cb41cc4e5587160e1c26d84429c630b0c1494df1a38e0e02586d38b24c92c261a8871f06fd2c1e776875a93db049c4f64b05a5de46aa545ca8b1cfd2a3e70c81f11bad2a2e2a18dbc93f3184471044bf8c2231aa25ec0c51c0512ee25d84bf097a12e44fc44bb95162a3c25d8a00897f12fc4fd4a3587763f0a20ec0d30152107424242dd85ba14aa4ffc2b125c127f61f385d492db09244b64885910a009a2ccc9fd0b2227fa2c7ca37146a16644fd45878b1e161a54bc1770c892a5654a8115020e35a254ace370212355a25fca89097e2a3a549c34f0291168e02a840525a916760ba81a68b2f19bc33887268b270d3c6fb81448b1f15f42c985911611162e16180e08b0714f42c88df08b03160c2c585810b36165c54b458b8b3a162c2c78a948b3b2a4c2d18b0c8b0f2c142c3859d16192c165838585160937de9ce80f89be322742ca88fe9bdb38c476e8e55161937ae29387269b33174c2ab408f86960b92027c04f0456023a30cc1b71c0a18046fe41b78c32180c73c41b3836e06ca5f9c1b501122fca6a2c2cd248e26a266fc3b727c92a068c987428bcb05bc93b8bc2850f0a1c6f685e5150237aa2f2c287013e17948938df0850f17946f882872061317e1e692a4850f317c2f28df1015e351466f8287018935162f28df1015e0f1c06e802f202e41148f29013024604c42858d45177202aa2f2c5e5015d2f062dc83ea8e7f27245e080948bcb317c2f287651bd517962f287b70206146c62f802b01ba0f2c39f900327c92e6e098849307ea146c3a88803251a02025ccc113229d179605785e51bd6317c1e3905e90e313e42f845e5a0c6317c2f28df117362e6495287950cc202bc4388ded078218440ee85531b32181c9138df71ed61f8472880ab086e10247124871815e418c952842718be0f2c4388cdf204617946f88e510fbe3e94089907090e302bc62f83cb0bca37c4831803f10e202ac72887e11ed6268c6cc902919e121c68318795254a19845cd8b99240610dc43841bf875e0ec429881bf0c8a421c25885b9135d418e1db8c5f0bca37c480187d71bd5417e62f85e50fae37c2826c5450396441a801c3cd013d17962f28deb0072400c2f28deb224e0e9c04f5031922237aa2f2ca811bda317c057809b1cba0a1e2038389078e2e6c5cc85e50156391c3ef87c32352109c63f8d45094e046c24f828709b9408e90280aaa02f0fcc1f783f107ea37dc6f680ab19be0e244f180c4a00745446f6404787ea0e0c9d386e1008d3fde0e583c925a5398e09893849503317c057802f07de0ef4022915301ba37c47318a810a2a02aa540c0af077a00bc02285231fee2a0421391f91a8a03748098e6319be147c06291fb03053fde1de804520cd37d602583fb1be93c262d8811b094e083c40a90d70ba52e3e098822096eb0fd43e087c51dda1f343f0910923e6139420941b38366009a379c6910de5179620183890a4612842f283eb22ce16cc21a843d217d1e9e20186e5079a2dd402a87cf207511361c19138848306d41204411881a3c221b4c099089a07740bf80130032) (ReplayFast.packedGroup 6 0x3f3c86e81571da105560aa803302a505561c4936500962f4c1f283df0f821f2c3e290af1dda1d343f08cb122124e440ab91a482a7187c1a48093041e0e249b283e72111024e30f8349070e0e240498153163605547388c8d1a120f04129811b202635ba129cc8d078234247419231227105560aa861f0692054c103809304a61844698425384a6184465a425387120e341c380250032094c29e81ab034e0b147ae82b9879e161a129c0dd1db9055630f834902a62c6c0818093070e0e2492e853704a64d944c48d271956404c6c641538c3e0d24049838700320e240a9820b23b601dc081811904a64d940aa89891d9607e46f14155870e187c1a480930032054c10591db00ee04640aa82539d1a32346848e83130635ba0aac38707124d948ad41538c3e0d24049838700320e240c1815302aa01dc1298e711d1a32346e28d09078201141018bd311523a241f283df107a40dc88d42538306094c147c1f703f6379a129c38926ca05541c3915a82ab054c0c182530c3e0d241f3838707be0e240f7825500d620f42fb928710fa22242f18ead1d1e37a476a83b913a1054e0c182530c3e0d2404983e500460ae416e806b01fe054c0aa92871105055617982f505de221c43f828f10860b0c43d815510c9054e01183e501fe0e1c1c488c71102041c0ae81531af635bc7038cca85bb0b7445288c7060e0c0446793c111750b7600c80771092491418682dd06520c7c42582f105ea22ba425c8a705fa236a16ec2dd02aa229c17e927111b5212642488a705ee22f2424c2f105de2282194c88b05e22242186c86d05e2219a16ec15702aa235215cc183003247b412d826300ee0b7418682b91fb23d6c19482f7111622ac0ab88668653223c465815710d50c3600c807703060ca418688a5119e17140fb8de6861b060c186884886533f6419488c1111a3d6c0ab8868909322bc0ef88b6861b0bf444a88a124d6167c45642dd803201dc83191c524b61b6415c88a111860bf445d42b98572229418688ce85730bdc17d88ae84a7187c1a48093003201cc038820b0306094c81b928f10aa215c83191c510a2424417d86d910c1094e30f8349003201cc105818300e201741f3838d004a007c1ef80230712212c12988550572215c12e884d05ba214417d88610db23f6442d851502ae21244f382c905560ab4154835126ea15ec7cf8ed310b90b76935859f10bd0ae60aa82ef109d094e425861f0692024c00c80730416060c1298071107a0b7442b81550572213e424924510a10b7600c8073041620f4431884f03060f9c1ef825d069617dc71788210bc642444308ecd0d4e3b5215cc84b07ca009400c801f07be008c0ac8155060a216c424886109a60b72129c01900e6082c1298857251e212c0aa8849248a2144177830510aa0ae4430528f803201c481b885505ea0bbc4308851063f1b64147811b1085024e00c801f07be0264048809300e601c478c8253063e082c42b885503060bd41778861278221427c2c673055a0ac43388f84a51b0064039832b00e14a260f988a6a50f04440c152818016062a8a7c3e7041a453a42cc38707122c1442c52779ed64042939c65b0aad3b4e75385671da52f0620584ab178149be0fc92fa8d57072c1e486aa9ecb0a7c7b25261844e46f2537c43b14dd495e25390d2a4930fdc025813100fa3f3687c8fcca303498c8c0427d84fa029c90b524787e24ae291dc61b069148e60de8f3d0be1169621685a5088d488e3038e9ea443181c6545213898e111a8fec4a9242d43ae7aa90ea8997132c26990d6a3a3101c1e751cd9aaa0e828e3c55d0412155a8c7c02b085a0f248c751c5908649b2417c70d105d46ae1af824f163142ee108927a9e9319542ab4327864e3d22834c72320d120be25c862289df0fdc24990bb09dd1ab641786aca34f13542b0431f863e40da8d1c2c704ba0de2192c2bf064a0de28d0c4a109b543ce87983b4a32f195c834510fa21e025a41fc1c513f520be41f882f24e5464642192f2837b17c40de85f6a2fb154c2e8517b94fe16245804b9b837615dc1c680268bb7124c1fa851b1736468c2ee85db0102498427751678d8a08249eb85d325c61544866843522cd28d66e68d41146a377a8bac55d255d251e33a89468d9f182c6bd46bda5da1b3c21a86bca2d319d433983aea2cb0b9c21c8fd12171457e14f829b02992c363688b0c9aab44846aa514fa29e174a4fed14f042e27f28adc3cf1151455e35986bf1ac5454e2b388d6a29f1aec3668d62a2830f1c017915a9e8f38ac7a351198796446289cc3ef0782205a891c119041649ea7cbc68b1f2d31e62e985d10d3a14f463c510d8a8a2f0a667c3f500fa333c87e5079885a0e0c26087f50ff21e943e285a720f2111a3decfa50f7a1f4a885c20f00ed441e249935e9aaf355c6ae80aa9b5344e46d445e5806202842f24a238a1a124c51151059e221f8c728484588121f0442290aea2034e5413550e389de086c36f85f6a1bf081c82f50cf9ece2bc27fdc73303c307847fd50af87721f043e291930fc2142c9c84187878e00fc0c38753239d15363ca854d2549427627a81488ae301542b883b2a103104425284a322aa4142266c40d099913461ba8728899b134426684d51fd131ee1e38c7a9ec316c495045358a6a15da145c28b225917e67d78f610bf1)))) (q (q (ReplayFast.packedGroup 6 0xc5e0828fdc85bb275497b420587d24b920c9c1fd032502de1c683891eb901de049807710ae024c38583910126160c03b80b706a208141bf829d058e0b2e1c68389061a15dc482420580ee217c049807705ba1fbc2c180b707220f9c13088510ba6171410282cb06390b7603b839105ba096c42f42dd80ee0e440498583016e0d441bf8389071a17bc48282c706190b2e1a8869505d60c6c27b4205907a077417e88cc816f1c2c4864077840a11cc1c882cb0cde160c0aa807710b60dec15183511ac6195423e887e80ef081423e820508e60e442c18077062e23cc4628481016e21e203bc2050a160e44165866f02aa024c1c48351161209140d4914f00ee4a3408c811f00d645c416e855f0c1e28d4977854511c908161c891970126120c42a83910596160c32b8b090cde0d441bd8155048a06a48a7869b0abe081416e8655064e01da34dc15501261c3443d88ee8907120c23b80930d36207c38688c08d37024c38688ef016e21ca1c8c39101261a6c38688d48d37213c1c8869b117a0e4423988d3090202dc436469b903e213a32cc3870716219a32bc70d11f5160e04985830e061c0448545838dbe024c2c1865708e6196418b869b1186120405b8876862f09dc18b469b8e02024a32cc70111e1195e380870711f10c5e33783e707ca19646b1869b062e0b122c1c39110d6024a1c8c84d0e1e0e241c892631e7e227c2c4890687231c3c48081550b0623e423e88eb072211cc47845838e1e160c475848302be21da2c1c90102aa0edc1c888f10cae19fc2c1487f91da240c1c888f290fb0e1c1c48b0490f70e4447a486b8e02236a431c65310c6164a27bc3e5004603fc27b80fa909f213c0494869871a0e1c94542dd804a006416e81aa909b213404948678cae110a2afc38d070e19542af470f8e1e024a03bc01900e2098403b48518e1622b227bc4f71e7505560aa8093070e166e307861b1ced160e44f88eb0b362402129c58304a51c4e05782d71acd1c16482859111f905a60b4890482ab024c0aa83870c3a186c6fe45938ce21a246b1431d83be233212ec38707120f3a12bc6550ab9055618e870504ba0e241c6857307ce095c2e885cf0b2615f40aa85851ea623fa2c9c3e7063a1c1412e82570ba2173c1c683890ae623f40aa85911ea6241212ec389071a15cc049838705320a8c5dd8bd517d20dec1b3915284af0f9c049870504ba174c7228713063a0e2c90b859304ad1c4e1c3860517d5095e049870504ba391412b80250032460216ed2630345095e1f380930e0a09742e9868f07120e342b988510e26219c12b85851219095e38182dd119a095c0ef88b490cf2414381890885bb1c0c16e425d87120e342b98387238e173432a884f04ba05523f7c8b50e1622da382c70507be0f9c8d8838d070e0e2440f88630fde0a74167867b0aee358c43385f10d12287a433c38d070e0e2c958855d20851fbe1f38f390fde219632a85ce90c70a6431787ee90c323a4425c59f112d1c161c38389063a2c541ef83e723621c1442585932471212e1f3820f0ba11c1604983e70ba6213c130884a8b270f9c1c683df21561a247a6431d81260f9c1c383df10c20c748d88bea863b0e1c1c48bd70ce219bc159867307ca0f7c0118567120a242437f87050dc2241c46b8be5063a0cbc7c781290b2521861c38b15229d217628e851f1ce5216e1f383e505962c441bd485790ae23dc38588f890af1c34388890a90ab238c38688ea90a322c438188ac8e27214438487131219214646e870311b1213e42688db0e162362426c7130e1e242a425c85f0e162182424c75106531da43c5936c863f3ec4877815720b905561c68387063e226c2ca859f11fa0554482431f871a0e1c2c285890afa22740aa8898861b161416ec589113905a62cf889a82ab19548e341538c3e0d22049c3e500460e2404981551d32054c75f831f1cba347c16e8349065201ac186818306fa0d8c44181071b0a03fc16a8168861b493c18643298712024c74c815502a60c7c72e8d1f00960fec00c80770652476c08c8eb513d23612194c2dd06520d2216ec09302aa054c18f8e5d1d7e0e2400c8ca326ca212403b82dd1096060a16ed1db02320b72425c09302a63afc0aa838926ca21241c381fb22b521260f782070416376c4e88182863f024c0a98ebf07123a640aa801900e607bc18f8f190416376c0c183bb13a10c7e00c807100e6024c0a98ebf07123a640aa8349018a497c68f885706c602bc108830d8fda376a0a9c019063e05fc7ab830d02a60d222f1ceb51f5a3aea18fc1550126178c651802f0132347c1c49365041e0c7c6048c0b1d320f9c1c683df0ba2174c29e865b20561b5c3448df5072e3cc476045e38692178c10b806b03060df41b181111105178e1a4831f0653060c1be836325110c7e00c807701263024605815516da04644fe8eb51b0a14f422387c70ec2426c651430d803201cc038817f24bd0bc605083fb0096415a16ec7d71b1a404c69342c38cca0a52129c8990b3e23fa0aac093070e39ea0a9c9750305024e1c380190712187c1a4809302fe083c04c81531ce2323468483c1202603746b7925b1d0600ac7df41538c3e0d2400c809302fe02641c4936502aa3454619802f008a419c0a9415587124d941fa8155193200bc0a987c10f961f14776874d0fc2) (ReplayFast.packedGroup 6 0xd1625090ca8687072c8a0433f8aa6175a196c16f03f216ac1a2931e861b47a4213927b0baa040c9ec42bd9a6a3942148c2271016406a13ac62d0965094e2478253091909ce41e872e84c309cc13a8732837306e479e425d99a236e477a8dc284af12c43c442538cc24052127c6111c4d091e3038e288187385c28d83b7079a4cbc20987e11ed631a491383cd1c1902fe27081311289000e0618003017d077e00c835713c63cea0afc2631e8d055600c8fe317ce1bda049ca0f1e7a2a0a011c3d91d15007e19683788033097443e824702be0e341c3801f0046094c12b85570aba085400c401f849e007c0aa815f04c2455c2c981df0125008e471815f04c2093c6b1802311be007c0aa83e5070e23ac88984b90685094e00f81550e3a024e04988e482bf007c0aa8679048d024e2be830c8047007c0aa887d004619e433088e90b222392011c87d004611cc1234023852221f41278d63003e0e1c471825310b623b40af80931cea138c27380228127007c049815482bf21f4148824f1ac6094c00f815522ae238c0af850d057a024e0498465048f23a42cf8246857b007c1c386111d09094e43e88e30522093c6b1815f003e0e1c19f8253057a14343038e86857b0a4443e824f1ac6094c1c3815f11c6007c2888e7484a7007c0aa80930dd245720afc87d003e055437e83870d02057c239852908ea23a4739886f04a623ac32482bd105a1fa430886a884a7007c0aa872504a623420afc01f070e057c1a1ce73003e0e1c19f83278c0e3a020afc87d11c6007c0aa838d07121ad419f832708f611942b9886f11c2024c473834311da1c7c0af88d08687007c1c384e30bbe3a1a193c87d11d60f9472a801f02aa1bf41c6838b11d21cc439383271e6a22fc35688c8867f007c0aa86e710ad0b2e09885da8523007c1c3838917ae09841df8bde84c3007c1f3838707be19cc33891b111ce23b42ef8bea849f007c1c38b14848309647b9401987ce174c00c41b5836a17d20efc38d070e49ca0d4cc45194e387461741a3865a47b20b4ceb10fae327a05bc05d1721007e12e801e81270f941ef86e909fd01de80480ae804b046450b401990d20e1c012801900ed007e43e801e80ef068c1c0402391260dbc470401f803e234438288e310b20f9c1ef802300ee093c1258897116602dc2f8869502b2224a03bc70511c6007c46887150126008c396872f0ca623b41a1934d071a0e2c0d491570d6e1914340868f11921b8c45f815f052221ba011c01f0e0a238c468871501260f9c1c6838b004623ac398807702d216f42e782570caa225c79a82bb11920bd419f87bb0fd220bc31188df096a19620b4c01f0e0a238c46887150126008c398838d070e3d2447281690b2a225a0b4c0b70afa239a03bc02300ee007c38288e311a21c540498731269a0f9c1c6838b048a093c12588971166095c1ad85cf018a09043738f7c80ef007c38288e311a21c54049873111d60f9c0d4824f112e095c47285cf0b823002011c023003e234438288e30e2a024c38b81690b25008e38288e3003e234438a80930e2e23a40d4824f048d007e38288e3003e01dc0ef83510e36008c14c837e848f218c44b41df803e23b438288e30e0e024c39188610e0e024c391886680ef007c42c825b04c222cc454931903be2322011c71b0b26024c329871111d1007e42c88eb00ee1c2438f88e9003e098c425401f91d601dc384801f11661c7c4748389071a17bc2c288e6803f008c47580770e121c7c1a8801f06f20a7416382cb071a0e2c1c4829f053a117c375857a803f23ac03b87090e3e23a4324870506a21bf447183e705da209443782bd003e20b42e988a90fd217141238e190a36188a412c8eb00ee1c2438f83511049008e47580770e121c7c3828351004620964128860804723ac03b871f0919007e0128019003e008c192832b117e02cc442482590b2098c1f38fb70136031410b85d28e1320943848896861b0c34473482591d601dc3828727016e095c41288e68e0b1c1442f886791d2218e1c683890b0a3d74473485f8e0a0b3c42f88eb0e423ce242fc705016e239c34e8257104b15f44724705912e212c474870511d601dc38e8709861a16244734705909623a4390809310c623b4384858311a1094e0128019003e008c23a886f02b6094c4424169871a0e24317865b0e0a05a2337c66f26f51ee6344865321091b8e1778825015e07743dc86010dc5216e32e859284a70e1c1c584d5088505a61c6838b02d2094c339830d0cb63cda186c38d0712215c2b94169861a05a2165c2cb061a226a42bc3e70032007c1ef8023071206f45cd85f08e0b3d74382857d0b0a23fa42ac0c51ced214610f822719c9199e14f8e4c86df0e2c1c480d708bd0af615e866684af0f9c1c6838704ae19540cd8d98867f0cfc17a836e84af0e341c382568597167c16544838946120a427c3e922c112060338480909b00bc80f481b842e4b5a3f7c20d24cd1c3e1c28a648e1b019c7274307860e2922380c709161d0f5e89183d68d37148c9cb469584b22fca32bc1a91629160e32990688ae310142b8455f83522e7203bc69d00ed0046018801083830f2c8104085810a070202cc3fb1ca50006000805889ef3ba454644d9882e206a241c63b27b9120601d8e348723044c4c4431d8056476218dc02d09b1)) (q (ReplayFast.packedGroup 6 0x18446b548e1892e0fbc40b87df070a41b481c8c888f7b224439283ef0f7a238440b87dd0f9a41b4107905f00ba307458b804b17a61e846218c471aaa41f2470d06d18751ef624b8891041e0fbc1c281130a36205c3de87de9123187c44888e907de0e1424b881720da1f7c81c8c6a9123187c47188e107de0e1447588910fbe205a475c61f0e4a41b46304891892e3e945e385a7112123a63088d5091c3187c47088e3a0da30da470c61f11c2238c3088da491cf184470148e38062028447148e58c224c9a471cbb7097d238630f88e311c241b462548e1974a0fbc1c2851b102e38743ef87e11f4a1da45e38f6b262e15ac2d39227084e31a458e88e11841238e050861f0e4a366c0188d9b176e318246fc031022e07f4142928111bd23868f4840b22420faa46fc1fd050a40fa46ec28524fd07960b7803101420b5c91b82850ede1e143c8818b0492079246cc0311f31224686a908d0aa6040c213907f227d1c964c08891071618443928845985604a446d47258096181c5e980790e4a260444880330c220e2c10381a9194a211465448918716224246bc5b1114210242ea83eb06621b342548a970355224630f88908e4b260439288d70c0e0e2c30888db11b10e2e022816701ba1d0c89e87cd0715236e65387e91951236666b8c2b0a8a3f4a46bc607130222d430f861b1c460d245a688b28e4b26043928d3d00661aac6204725968e1d443a987c31ed6426439248d58c3e368239bc10b014205bc16b87370ed63f9a469c3cf12a1211683e884521791966025865891a31f0434f48cb8c22232a467c1f702de36b2466c6111a09232e6ef88c5194d232602289a30e8a1dfc463c1f71025231602289a30e8a1dfc40948c38c3e366c9138c60917b072c45e48c1988234f41ec8c411b1634f45be802d1aaa072c8dc8d86917f049c0e591d4917b05bc7ca48bb8c0e3b246ef909916ea211476148b78c3e388245ac61f13f122ce1d3805d071e0f3c1f788b3115e2fd430f86070c36391c7118287175a387c1a485b1081a104438a88a10dd62d5c6a682e924720b5c10a8aeb0a8a368202cc05911421b5a459c09b1e3a07547ea895087730ee466c48b1a2963942457c61f18cd228620488a0915b12ac1f548ab98b627b463e48a986fa21dc4c348a788164f7a44fc0450056037444f8166914b12b49b848a1895616e41f5489f9fde43ba44ec0c51cfd226e7908b929133012c4c08e391915225e1f788170fc23dac659804502cd225601792c89127311c29b8c7c91232604633488f85660ab40a28f8e81d71da43c580ea911b16c484a488b9b623de2444cd471aba38021dcc9ed01550e2602583b917a6379425084090a46464c3ee93910a3e0e246f348879a06357465f487b8942148c984908320a62042433c2d720dd206e43385150a3e142c02283b910f61c2440d8745216d206e01a875d0f8646a41cb84270a7a47e440d92cf01560c6c6c9487b818a21ea442ce3d11071d749d94881852a044450a487f8d8a165c9eb487d8eba0c6a43dc0350772011485b80dd0e8a3be43ae87c30a1614548d48d29084e4c248fc81dd0636331a188c21f062121e628a90c290ef1ed41a48367050d21ce250840b07d521be29486c5041e4b8c2e9859710db42d426b486b8b663d52434cd5d1ad9219e5fb93908d631b2c35848638da2085c5b68029272521866e1812919a1217e6a181291971216e368811f2341216615f828c8f6316ac0fd87b090af0e148c544c98fbe1f9c7d2875d0ef61324001830502d5212e4c08dc0905f0e3c2a08381079e264a3d8c6a700724a941d084270a7a1ec45c94495a24604641e0c09b0f6d06c69be914d0401054689c87dd1dda3bc43e69143036219ac1e083ef230e1f847b587df1f4a0a0c096812f00962f4c28d8385005a46b486e82610392054424a482d8466155a412c0dd1cc51f4e6178129196516be2d787d2844b3b240948d22814705bc11187350f52028c112414b884e0edc0a5480b88121a2c3cf47e9841e02646ad47bb8252417c74044e387720e1409480991bc232a40bf8035008a05bc00990b709c61d1472387351d8a02849bb8d8a8f6b0d8c609479f881246c478183ea8f0f04543da8db682971a740a547338d3a36da392cc5501ba2132391c3c521251c7e10686bb22dd006600c8bc08e3b00647cb40d58032035206cc01901b106ce00c81b28193006406444118032104238ac01921d113c600c84f08e1300644f1419980320662382c019217d1ba600c8f7e8d17006434546e3803245aa356c0192249136600c84d88d530064881469580324322347c0191df9067600c819c87d700641f540278032009a340c1f7203519ce72f918883234edc0c8457b8b5607dc2bd4393898e0e4a32ccf6721490c3610a85530619192621684c080b316c402c45c585ae1712311cd5523d117be1db85df884e288a2edc019210117160508fde8b831a64174459f8926143426245958efa3c540f545938f1e48543b693508af71e1c0c845578ce64d4a273c20b23b50e36375838c89c700b43ef87dd0fc21f0c7b58397072a017c0c08b8688cb37bc8f443e7805a1aaa1f2c1f703210f7e3ca847123d10e360228eed0f9a473c8359142871715f48a1438989422d8c2048f8c870f25e436a436f840e08cc04c840d0f3d099e119809904cd) (q (ReplayFast.packedGroup 6 0x3bb4778821b0fbe1f0c0258bd3013e030c0a89099031f063c38a8c86831f3a142f986eb01bf186c74640c387de205c3ef87c300962f4c04f884b0e2a1a7c6df40a38c22027c01c80a30186037c0b384332246442c08192210062012c86d922d01ba072c72b8745050a1d743bf8cf70006002c2138bab031d10ce05180df0c0e187c71141678c0e3b2206fc0c3014600e4308804b013e31bc06f91230866059a264c031245a072c93f44338e2a083c885907d01563294081853d00620a14130d22d01ba072c3a28cf70efe19b20b3c09f0c22028c0618c6f01be448c0ee816f03ee329c0e584331f29037e45b87150c3e387a061c0a30c22027c6ef80c31bba1c546f090db18a9030e025937d0ea63dac0b38c5481471844025809f07de333c40b8bd30c0e048c097812d0fba1f843e68f6b233a47cc335844509aa0544061912301be028c63e40dfa246048c3f08f6b088a135405180ab0e2a0772051c7df0efe04b409780a3084e47a429e83e481871f847b587dd1dda3bc422284d502a2030c10e88f881871f847b587dd1dda3bc422284d502a200e410e8c6b0e2a030c95284270146009414340a38fba012c1c2803104c2044c7768ef10fbe146c26480df01451356025860702ce316c26a8de5095a102430d85090dd6379a26ac71518ad10ce02591eb1345033e0e388de813f184404f862309aa1594067843326b2331c851838b197d10ce067856509aa027c31187eb041e10cc42f865107b2417c66447eb9a82331c01881cb244e02643a291990efe05bc0ee82850f4307dc0c54433841e16c483e87e9254214f465c88c91979033e26a809f0c46033c21986512146436c6ca46518716436c6b64433819e135402e809f0c4619445c1802b01ba0e2c7318d6b0866363a067c56509aa011404f8623019e00ac0b380dd0716436c3a28d6d1a861d743bf803920a2072c273853d1ac21d0614293b30cdb002c0c740cf89aa017404f86230ca235045c1803103960e2c8dc8d6b1b1e235c5a7861b019e420a328c56509aa027c311820f0e122c9c01580dd1cc6186c6c9456589aa027c30f86231aa22dbc2b2870d0716351a2b2c09f0c3e159465d8b6f1aa2135402e862311e6436c2ed8d528acb135430f809f0056354431180dd1cc6353c86d87091aa51356311809f09aa311410785650c0e311a2b2cb270c36312226ac61f013e30da219cf8b11ad027e308809e852316f441740c78b6e3d5204fc09f0522188c26a80c70fa635741c590db1d9e34bc745887326b24ee482840c78c46027c26a810501420a4425a83ef070a1e840228167113e3574015838b0e8a1d0c3ae87690f9a098418e91872286194433684150aca10cc3f58f330e82031c99a47a1814230bc9ac80991ef23f2c62c9199007a048c018816f10ce077226ac10501422d1c80986590ea632b43e887a123e6186c6598445068a32d204fc29100ba188c10788610072428c82f84e710f6027c462804502ce436c3a28cdd10fa33e204fc62300ba0a4443d88610072139c107927b20be0e9c85180a10c3e1c248b78b2709aa4a9404f8887008a059c6ae80dd0e8a220c66c48878c3630ca43dc1050142083c5a390130cb21d4c3e887a10c3621ec442c86f196d21860508291041e188c1d383cf1112221c47f9359013204a48cc8965120601140b3838b01ba1d1444288609207316c0fb836891ff083c44488ff0716240686d8d0691ff083c44488c58c0e30c2443c20f0c461fa4384907d0a7a23141c58886918b309498d8c2c911304140508b47202619643a987d10f42186c43d88ff191521ee3848b2719610a4630f82911112188c1f7905118d601140b3889f1aba436c3a184271c4e38b43e688a1230e111443d42918c3e222401c862316da0a1c851805d0522231448088f9008a059c86d874510fa369a480c7090bb62c746ae8bb0918b026c46281ef1e350a46050861f0072188c5b68287020e428c02590130cb20a4247fc033168e1d443a987c30fa233d247ec6071c0923ee3038da691ef181c67548f58a8a4b22444c61f11ea188c479861f21aa3c7410a809b1112318401988f711f3181c63648f78e121c949c08c6891e7187c47988f59c060e2c63548f38c3e188c47888898716436c44487091c0923c66308c4b0066181c2a28c6d25921c2463448c5a0a214f461088c5199923be91388d90e8923b60fb8545118912f625e8ce88523312c63481f705221c2463648e1848a0bb41b1837d14f1235e8288b4f11422b5c460c45110f51c962d884cf0821188e308861f00ba1c940d486231b1231046a6820f21b6170c6c58cc521c2230483e46238c3e017439280390352238431182070b862c6c09088eb1aba404c86d8d211a462d646928d5511ad23ae1038b33194e23a62a984648c47319c7108bad1aba227c86d8e1f084e188c71148e183521c9430f80a100ba23842e188e91aba227c80990db1a42109c6918b590c463492474cc5512822112470cc671b423f540158b288e771cec1ed921c912349dc3a9472583521c946b48c85008a357480990db02ce39f46808e810e86102c3e691430c22186c2b18e7f21ce3a0a3dec61f1bfd06a63de81a90c2241b462241a9912223842e183ef102e1f7c3de8385092e40e40d445c38132170c82f41a9a0da06a2471c369184523863de872511c2) (ReplayFast.packedGroup 6 0xa149e940a38d661ca204fc4a309ad02162d88a028047028c0428023006e081c92d8196804702140cd8611033e027c01187d3041e01d404c88c480470e2c011409f833e008c1d3819b077e027c051818f079e1844025860717a60e2c6598caf0d62148c08e8c5b110231f20cfc023077e027c30880850146222c0cf81a90416068c1c58c2e8353067c0518085077e027c44580230c223c240ee8cdb11da30ba0cfc02301460efc04f84a70c220214122818f0cae012c5e9819f0416139c0d1802907121aac84c8cad081242ba0cfc3a703360efc011809f010a028c0c783cf0c22091432b8f0903ba0e041c48545022228ba011c19b0c22063c042819f004602640948075041e3a2a011c19f07de028c042818f033618441df809f00462404612419f87de028c042818f033618441df809f0046222c4668f611e11008e25383a700f2067c0d487532212048c07d8015221609740118c8883533dac3e8923f245a322a0cfc04b033e082c273801500521b7409191090ea63dac0d190d91911068e368916e833f3c2464481dd1b8200ac91381cb119d066e051811b032f0efc04f418f810a028c01c818f040e496c9f3809e831f028c042803909ce0efc04f84a7023642445e490511e4e18440b3c43b1f5214a41c384dc810b0efc0c7861f0146027c08d808502ce4354478838b21b638120b3c19b010b028c04f811b094e0e341d380a302ce027c08d927b0f6e063c4ea819724ba02120cbc18f0c3e18446358e2d07b236920c7c61f031e028c04f811b094e065c0cf85bd21aa10446668c21103633820cfc1970337187c0c786110979065e051809f0236129c1c680a3013e046c93d87b70072187c4ea84a7013606a46d8840d1f160fac8288197004e029c7e8861117690216828819f033648947c584a708761efc7d484dd0a5211fc23e81a30daa3dd41698631010a4be20d4c0a3013e129c08d87b7013610341f585b724f6086482890410511063e30f80a3013e046c0d48079074e063c04d8eef050e0f3c0888938871b10ec5c5438981460e246e04289a2763ee20d4c0790146027c08d81a901360a220d4c611031e187c2b28e0307ce31aa0c7c07902cf028c04f811b0781033e44e8d2281470efc3088623019e028c0c7816703523c741c68099108a0e2c680438d8096104c3038bd3071a32a2209c38b21b600ac06e8e811cc60e3638a84328353329c1c58e7e82cf028c0c78611019e437c0b388451a46438486d8d2482cf028c0c7861100ba033c0b388eb21c2154c10390db182211920b3c04b077e18440678ca702ce00ac85b80dd0e86186c7318ecb071a3b0a0c7c3bf0c46033c05180370352063c01288b30f7906a602e80cf014622d42a9821503522ccc23241a98146033c1df862300ba22d478e809b21aa040c8468427042a154c01b804521b600ac85b80dd0e8a1d7400180bd0c3609fc04e9179034a47dc0d981d9054241d4839913f09621acc2088ecc831f22d4067c0cf0146109430883bf03520e440c7906d26b230920c7c3bf07de146c20987dd0f9a3bb49be804b00fe467491f821b0ac62264836818e884b033c1df839120da187c630430d886e1092067c61100ba028c1f780cf21be146c1df841303521f7c7d2906d09aa30bc589908d20ea0c3226ac3bf07de146c20987dd0f9a41b477687df1f4a01749be804b00fa47cc91f8123088a1354870908d061a2cfc83a44d58a6e017444b8b3b195a12b4450868f08123ddc28483df107a3ffc0538100819f184402e80a307de0efc0d4851b102e1f7c7d2811320da135427180cf0aa64234814830d07be109c231907518ea41c459b40cfa0da033a271c09b1e3a194226ac07901363c74067c61f18d5028e1df80a28187184469140a389aa033c06180a3013e0e9c33680990f420f3c3f5820f0fd2138c3dd47eb8702264c2a28a8a8f4304a404c803907ae417c0bf81ef119614f42a183a30f2a0f7c46d8ec301ba145423c89248cdb30ac308922707b2072c69187451a4a083c3ae877f0f8641f429e866d21323402336c031224649ec6798103050a19b418e47338c0e388a26ac4d50186187c6ff838b18cd135601c80c3115e027c06180cf1faa489c01687450eba1dfc06e88b5004a187c14382852766002c3d040cf8186028c66b80cf025237843f486111bbd033e46a80c381460fbc06184d5019e205c3ef87e10f863dac84c9227184a04a464587e90cd7184464440cf8186033a26ac0c3019e0fbc40b87df0fc21f0c7b590991185033e8368981189d030e051861109aa030c1f7809f102e1f847b592270fbe3e9401c80cf221605fc10781030132231438a916f0e6630b2067c09f185e1f4c1eb80991f96103465687b701e60fac2d388b081871354308805d0072028c04f83ef0a36205c3ef87e10eba1dfc7b59227019e19ac012861f050e045447c8b1d0e2a104463484af0962030c511466b83aa00e46358113006246dc46f81dd023249ec4fd81ef277a0f7a067c039092a30840678c228ca3187c67444d58c2200e405184d50ca202640bf906d18b119468368c1e8acb187c6d244d5a0da054630f8c4a8187455481e40a38c22028c06181510c0e3a041c58ca882a3184405180c302a2012c04f871517a610ce73e838b1949054645d8e7e8187181c44c83ef102e1f743e6919d0ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c1fd85b1004600dc86a80250ded188e1c480231bfa31941dd86228cdb0f3c50343898cda00e43a086b500f2091401183890e321e8604d8f568713012c1fd802318a60e2441347418d6a01e41228e4a8cdb19b435a824500460e9c1e78b0503aa0c2403c82450136254238cc0af03fa071c02583fb06c61e5a37bd16f02061a7437b80230afe20c420492c08def00944f48d668cdb1ad4011866d1ce60eec011821522de16c42e885510a962fe44058eaf21aa040c02590ed02621d547d3930f0dee3ad2336c2150b6217442a5855122de435408186b500960fec011866d07762f6c40588271cea1d5428881311f4e492498780af169a39ea336c6b5004619b437bcb4d015e0d8c1d4466d842a16c42e8853d0d6a012c1fd8023104e1d443e1861d0cd91ad62de801e8cff199c41586b48cdf4ab42cc43a983e60ea2336ceb5088e39ea328c4b30a72108c01345e593d234ea2cccfbb096618b42ae45918e3245b22bfd0c111a10ea602583fb104e1e5c3a987d1181d069660d85f4803f008c00f8d1b003e0ea410781a521c21d020d2c3a90b62083c2e8853d003e1f4c0d283a88acb173c13ac68b04ea1b5a1d4c01f0751139668187d718590eae66887d7183d0ea60118ce51a2e30a4022802b039a19bc80887450eba1dfc04d80391e3a3d5c66a88df015d0bfe34f87c71e221d843e08ee9085a00cc7d6831f1a321c5466141698f3a0faa02fc36312fd007e00f805f05fe008c64f802b078605a473b905f21be082c6eb81dd050a072c913816f24fd0bfe00f805f00460e9c7588e19193e01141e1802b20221d0c3a487cd1f4e0bfc0ee81ad07520cc6222811701ba0d8c210816102d63afc09184e51c923ada17fc023193e386401590110e923e9c3a287690eba07340228855070a037408984211d7e00646eb81d50efe327c46c8813014214f46c091e90f2a046423c899e803303740158c01180614dc6c090ef20ba15ac21381231d6e2a14724801908a23ffa0ddcdfd2336367a00fc7e9003d06961048564803f017c00f81a503760e9c17f81d5004602bc2d88309066247a43ca85cf0cba0edc14a84771bda158c2bf80450b2201ac2cc85e5244e1d0c3e683ab07ee194438a80768ca3045c75745e5822e374a2c8c9570b2225622bfc0af1936314c1428117129601ac4f84331874e0bfc20685b12362008c05780390822153c2e69239052a20f417987b7066201dc4174331927e1e72179c10300d60bcc3d64309903631940e38c5285ff10342d891b1082249ec78d85d102421e7415285bf1e7a021c2fa42f392960bec4a641bb842a1e820d2c01f007216c42068023070a0e9c10b8b4d004a1e848d885d122de14f491c866d0d161bdc6aa85bf016e21d45bb803d038e179200fc4110b62103401183a7034a02bc18483cf160a075442588450376206c406895100d627dc03b84b105ca29d417982f905fe29e45388a87057e007a0ddc1d5108a206c0dd85cd0d161b5c3298a0e861310442d8840d042a17448b7827b0aa21a2c32886d68377075454381d5015e0df4454806b13ee0c2453c40a98a72009c21180a8834b16c401183a7042e2d341e78b05109600dc86a885f227e2af43668331034a06ac33f81bb158215fc55f485f842e09ec5a685b1081a0e9c8d8916f247219b42fd868b0ded212e0ea8a61103621166328c8309d2314a418c42d0776131c34f482f940227cc17d89f0903707340e58d9e8fd707cc70a47dd83e637f22fdc411003247f202fc1ef0046017c2b285fb20be346c3a0c1e3004616c483e916f0a7a153c2a4927b1016040c68b8c2919aa346406e802b0786489c0e585110e8a20c43ae877f0256330c8918741015d17ee0f7805f0aca008c2fd8d1b03de41f429e87d380460e9c67f8c2919aa2c1402287d28bf7008c1d387e9070202641e78b051cee375c2a289928acb008c2b290e120be346a2b2c56500460e9c68b8cff18522c143eb456580460e9c3f48b0502d239da02fc56500be17ec3ee8023151d1f760228023070a1f7401c8d9f039600b477d816f03ee1d1439a80af014200946a547dd83de49ec08181f10056008c6e981f3202203740578749169a3e9c2108dda8bf7159401185fa80bf1594011805f0bf51f4e0e587bf805e42a41cb405f808a008c1d38b0500be1eee3118e1480bf073402f81f11ba5017e015805f0e8a1f0c34f81f11b7517ee63281f118a515962b285fb03de011401183850f423864758802b03e60f0c85b80af0e8a1d0c29b87691b0202847fd47a18b6245f235acac7035517ee2b28045004617ec337cd1719fe16bc672466d85523cf47a845fb804621540f7840d004609ec2d883eb0ca217ec70a861d1d6917ee1d38b05004617ec31146518b6243548b786b3169a46c42e89217095e0482311c7d71bf917ee86a8103074e2c1402280230b5e39ec85b80dd0e923e9c21045af885a41da2b2c02318ca159464f861d169a328a271c4e319c9159663284e383e602ba26ac5b51ea912663038c8a88cb187c14344398ea24422219c437073d109630d8d088827187c91d43ef8d6a444a1e0c5b10be10efe37785fa871b149c33784890cfa44b21c5c4990b5d0e260158890870f125c76b42898872423212ec5b5115906a62d993468347187c6cd419f8a523faa0cdc01521ad065e0508658831f) (ReplayFast.packedGroup 6 0x72c0c682bc8b33234c02e88df080a16c48d8820f21a64b8c34585d10cb61b5c36587e910fa1664869805d080a16c48d8820f25c61a2c2e8865b0dae1b2c259841b18bd21f608192e30ba2196c248805d02d203cc14a887d18e2321c6128131050a07dc520487d8ba214f401a88eb10fa3292475c51b078a31e2469c05d11be040c46948df880a16c48d8820f21a64b8c34585d10cb61b5c36587e9221649ec40a80130b32196c20291b1215a14c48e18f51104237dc06b80f891a7434c02e84050b6246c410792e30d16174432d86d70d961fa434e88d311ae236e259841b18be19ba46bc5b1236201740b490ad0a6217d410d88d707ea274a46bcd011a060f2c882859e91a7017420285b12362083c86992e30d16174432d86d70d960e3c2cc85b1041e174429e802d078e0e5c3e08eed0f921e1402e84052362434c971865b0fd2124485685310bea086c1c98a9d118e33ca1c9c3c70d3a10b41c944fb880a08cc27d8f9d01d20d748b648d1a15a434a467c95f12c20bbc4b148c5a4ae2ddc5bc88c48cbb0bbc17a894b2782256a1cec3cd080a16c48d881692172173c1d0839d002619741d9856d215923360fb8ff68b2b00d40b7910d05ae16520e0c02f0381232e1e584e8919300b45528d0e918b455453748c38c36374227dc405046610447ce84fb01d122b645687e0917f1b941e68013239922ee1fa8eed0fb2438c8de48b78c3e318a45ac183248235ea459c20d240122c630d8c98915b3dac06e9118915300fc15ec9a307960af244fd09d012122765e191c9257d22662a28e170327064c2234897878a0e42276c3f50262145427648918c3e3802444cfc90ae21164054488787e214547239301076e11147e44883806a1c8a440c0350a8a21f61e292c890f745141da486781561c8e1e28f6d0e4521868af926c90bf044450948558a3e1454753484b8a36049c8124845969a104a418c61f1b3920be4178d9d03e636aa417c1f703e20a1a40dc5b1135e101433785cf0d66194632884b3083e168a3e9c447204e192239dc42d24251c9679e85f28def0fc41fa8d0e8a1f143c249918c8d9716c42048b5707d5195e31393a8832305bc0fb8285006206422bfc41f0965138e2538410815b00c40b782d703ee1cdc050873a803f16c401180ad048a065c3f4820f20fa45bc32d84e3006e152c00f84e710162c9c78480af0afe30a468c8d1f198603741b3831689c702b43f48023070a16c400f92a10dc63c24057857f19aa30a468c8cc3005a0114271457f80460e9c025857f0ea21d4c3b48f6b258e42dc1db91271609138e24d87368987044c64d43a98a2e4ba20cbc8750cad02b601185b1015a435410a80370206007c92d91db0dc62c9c057827b032e2de46a58d7f1b0a130c28b92491985065e056827b003e00dc10a91db164e0df401188770b621b8c92d83a90e1a065a1d4c0af0cea0acc15082ad0c4e18c43388bff02923d0480c812b149e291417b8a50832f02b486a801f006e08548ed8b2706fa008c43b80af0b621b8c92d8103032e0ea4261c411241e1c921d4cd19028e138c0958a44832f008c1d481971c2d0ea601184c307760ea235ac06b12fd02b600f8023015a129c208811b0d69098614a86650d961372056c0ad004616c437b8d9f19ca352c43982610e32385a37bc0ad004616c437186f718a62e445ca8cd51baa34ec2ed8dbb005e404438ccb8d0e891bde2d880ad0dc6008c1d387190822129440d80af05d21f4c37b81c517fa2ffc6bf85db0f3f0b5c0ea879e90372db410b803903aa0c2458283cf13c11f5e08389f28def0e9c01180ad0b621b8c38c87d3038a02bc0fe87d716f22ddc2ed811103aa2c141e786f713ee01ac53047d7874e008c05685b10dc61c6405787d3005a4afc93b876a8fa7104425282e9015e2cbc5968c3f0bb60b5c0ea83090f3f2c143a0c3cf14e91c661c28c291986346404d8045005a126c7778737015d1bde0ea830908551ad65de86b5042e02bc04d887706fa044449b46b58236188e04d8074815b01e401183a7015a0754184811b01361edc21541939e0a064a2f2c09d20b102b62d886e300460c240ea8079028e026c49e81310159152610b9264898739d46b38e7b0a2e430a218c12b0262330a215cb0511a50e26215843110010166450879e803f008c02c8c9b00560f0c1c48e150b6216f400f84c31ba6072c9138743218210248dc8eae8987083c8b7907d0cb600ac5fc85b10a96202c06e8e631d5d0986011922718c902b61fd8023193a35fc6ea802d078622fa02cc38900b221d435a862321c2012c1fd8023015a179401c820f24f641f48b781210a92098435d83b707860e7c597907284c3012c1fd8023006227a461f8b7901ba35547318d7e815b438402580230e2a00e41079123221641f48b780af020614f434e80ad076e0f0c1cf8c9d084e124c28890ed229a130a056c04b00460e1437b828504c23274249851117e243b43a88fa5098602b446c42618062098237bcc53179a3752311c38900b21ad40118c65078600ac1cd80dd1a96398c38a8e168aff012c01190ed168e35fa02cc6230d6a0e9c582857f0096008c107907d22de196c02c871919062f3473a457f80960fec2d880230dee15fc6418dbb006227a40e58d6723721c5473a457f804615fc2048719a0663eb464e46f7841a)) (q (ReplayFast.packedGroup 6 0x14f41a3889519fa04c4141410d802e017407a810d046b00e43d0818d879a03e60288039004a03e4869410d802e017407a810d0f7a00b41e3861f11ea387a086c017169a14ac5a6851b00ba03d410b81d50396298c0f8923a81eb434c2028b4d042e16c438f907d22de46c460b86cd0ada157485686450072106c11a83ad2549005e07a801700ba007c0868c91031a05e445b418d803e22dc649818d184d09c661e8c7303ee3cac48f418d841e45bc34e907d0a1a124c595805d0b62220c640927b020604c4262861b0fea32643ec883b11761acc2768c3d07c2455422280a70619043600f801701ea043438a88a100ba05e4138846503aa2c141e7818d05d20be40e281fd14c10be601686ab1bf50ba60f782e905f1063667e8ce30a8a07140fe914082f316c420483eb1142083c8d88178821b03d400b801f021a0634705864b1a1906361ce8b2503de075437b851b0136063429e8325102506361ef91e9058606321cec02d160a09d493e84e919f9043600f801701ea043474d8d0d005a0f2c78343439a1e35d47328e6a821b083c83e801f002e03d41a1810c868f1d9473543438a7a1bdc28d88c7064b1e143f29284821b390c67788a9015503d620880f50e2a170400f80170fd220bc0868c9118e630f416b810f18c607540e38392821b043420880f50e2a170400f80170fd220bc17cc61f0649043617c803901ea1c5402e87e9002e007c5df8d55239a47a46ac8e4303aa0f7c23b810d0a3604842c742f9803e005c1a182f9119639a217cc343038a007c00b87e9105e0be40ea8b05079e10ac530806b022a27da1a1c01f002e1fa441780f505f2104438a85c1064b0e7470542f98fd238cc465828681eb03d43f4840d002e007c2d883431922324c6318b2b18e60c9402e82f886871fa400b801f06860d1c1e08d731c1621e474d43c188220d1c2e087e9105e187c1cecd49021e0b5c0ea81cb072727cc4a6806b14b90d1e3f48464868703d400f80170fd210342d8861f00ba2e8470582871c1a0be60b4811523d217bc3ca40f5803e005c3f480f505f2324c6318c73064b21e461e42f9803e005c3f4802d0c3e09d67058dfb0e46383207ac01f002e1fa445b802d002e1044258801f0fd220bc2d881d5160a0f3c07a8275038a0d8c4708a6112a229e4406806b064a023c4fb8a7105f229d213acc7b1bf503d672188671c65005e2cc8017010b01740c34017802e166404282710685021602e839d068500860288392802f014486980f5002e00e413a40178b32005c04280f50b32075400b834700410e4e556846907690086289837d0a5600821a3d0d30cde17040ea8051080a206c41c913700da1a2c35f806909660a544a6894b125e106c45782f912a610b463840f5a5ba101402e85b101ea0d0e00b8599015102167ea81c7010902a6457861f010b31844418c68802f1664054801700ba021420941bd81360df443b894e82f31b2c0bc4085880a16c48d890d30952228404286eb0be206f42b682390c8a0d3435f88650e5100063c2875f00010b4e8698275879a03e62028888802f166400b80a901f209c601c818981363fd207cc0a9002e166486984050b62026c09081d50cde173c13a86bf052a06240e58e59152902a607c90f701f2434c00b8051007208d420286930b6206f429c80a901b20f346cb4235880a19420d2c37d10ee27d207cc599002e075402e818721a610142d8866f01f2173c89b806d0d1601a4259862d08360a540c481cb12a602e44a54189926624ec0c4892e830f055420941798ba23d349714155880a16c437583c10ada016435f85cf0caa37aa07cc05121a610142d8866f1036159207ac16920c1008643b8a7a802f01742cc839d0b6203d400b853d004203e432d85d303de0d0c1e581791a0249f46ff40f98042434c20285b12362017400b853d0b320e7407a8103215a14c407c85cd0c4503e686984ad080a16c47a885f102aa07542e981ef068606940e585a30ae211a423684630e6212ec1af8d011bfe0fd401f8796804316642d8805d002e14f41ce80f501f2196c2e981ef068600840bcc61f022a0a1a07cc0510b32434c20285b12362017400b81d50a7a0e7407a8103095a42b4298921123863d442fa85f108c611bc234845902aa11b4898829505a61c6c2e981ef0686072c25d8021822238da00bc05d0b320e7407a84050b6246c486985cf004216c42e7810321a6166402e801681eb10142d891b121a612c425685990922017407a85d125c614f432d869d1e9a075485685311ea217d42f8821b0f721c6c07c88d707260d0c0c38cf303fa339a07cc051242208d48e1846f08b20ad414a82d281eb10142d891b121a612b407185990b7a017407c8179205e173429d856d215a191c32a866303961eb443e806b01e603d44ac893d129a0bcc385834704e121f60e589f10c3e0a14143453b880a3d442f881a502aa0a742d1857108d211b41bc873082f303e420285b12362434c2cc805d0b9e00860bc8021215906364bb8955031226620bcc4050ada14ec0bc81a481f3434c2cc805d0b6221f40c685cd002f005c010c6bf0825005e20291b109621b5c856880d0ada14ec41085f50042005c07c808900e1063686981ef0b6216642e7853d06861ef41e5818c90fb01ac0798834831b12b429e8343005a224472887df0efe) (q (ReplayFast.packedGroup 6 0x4cec2b682f90c890e4e0c380a90232482c04d8187002e02a401280390686434c2568b4d042e0c240ea92dd03120edc90890ad05f31b3497141898a561eec0f88a6309d2217473d4187802e02a40c38d9f1ba602bc18481d521a6062469d810f1a7602bc2e081f304e30b5c1c941bb8b5e36ea0c4c017030e434c25784b11ba62e5405b80af022a0be42568dd51ba61444248918f1b75061e0dd8187007209c4054818885a7298453c830114e109c60dd80a9030e055602885bf002e0c240ea827102aa048403b81a484e3014401c82d2830f005c0548343037602bc18481d50242061c03b8155034906ee00b80a90612075413881bb068f2c940f790d3095a005c057834704ee09e415182a510ea26142df8b5317fa08e401e83ff0f2e29ac1778a68868f16c42028f850347068c86943438abe2c541e484e88377005c86980a9037602ba192c03f07fe46b4186c74f00fd0bfe17f8dfd24fa33fa17fc3e709d233920ddc4ad002e06ea138d0d3095e12c400b80af0152014496e82710b7e0be61e68b8484e312b40ddc309030f00b40c381bb079237f473987dd022a14441b1816f038f0a1406e816b275e062a0ddc18702de07dc0dd84e91ce60454288836301ba3d2a0c3ce7511323aba054c017048a065c3f480a91ba633540c38b4d01ea376c38a80dd1a7614744e14187848a065c00b80a91ba6101410785b1236241f4869817911be3754090879d183236ea054c245032e1fa4107907d22de196c8698405002e16c405480f50e2a09d402c81870ada17c427c83af076e0f9c8098d66815309140cb8405041e45bc345907d21a605e446d8245032e05e400b87e9041e41f48b7865b080a16c48d890d3215a1e742b685f50be21ee40c3803f043602a41ff807f0ea63dac0e383b70766004c0bf82591505071e01f8f0a830f005c67f8d1707920bfa054c02d1a321aac73a4017802e02a45a68f61082502a6054801f002e061c62883cb10621fa47848cd3202634e20c3c0170b6215240548017003e061c45b801f0152005c38481c7005a061c0e5861f079638348dc8ce2838f007c00b80a9030e072c1e5861f0822005c27185c103aa02a402e801f17420a1c6a485db05ae1d020c3c7090fd23c24107916f028e2c9c42a8187192630f4613813504e1061e01681cb030e071c1e591b8838f35746604187868635d41cd8d0e8153017400b8085108a02a402e8017010a16c494d8709030e315c61a8c4b10f231320c3c0a9079616c400b929b00ba0214384861f050e368c699810d9c8e472c95f40a9802e02a4384805d010a187c634888112223182054c017021a02a20a8c463076904362d885488153005c488801700ba021420985b1002e4a6c016805d010a1c244468b270a7a07bc0e591410c3e0a1c6a3889d1c01021686984050e1216c4107916f23622c9c855856d182d005e00f8017015202145a688c2810b02a45a68017010a186c62e408582a2005c0548b4d0796104c8698491042e01748b780f5046a043434e87150026285c081808519ae404c69e415181522d343f484128153007c00b80a918a20f2c0a88cd3007e20c402e817917a6372a0a8c7e91061045e34c82e4815301740548179030d02a60548017022e307c62b815118aa14348698491080a01742d8820f11be45bc081869d0b3e1fd409888ba822f02a400b87e902a102a68698491080a005c02e85b10152045c83e927b0206071c6d78b971bba05a469e82f919ae2bc409a8f870ea10be66ee8daf0fd221e46d041c78152045c1e581c724f6040c8698491002e45bc34e851b098a3c443f190fd1c8e33620e3c0a9022e49ec202907d00ba16c496e81690241045e00b820f11aa005c054820f0796187c08b41a38f3a418208bc2871b46045c511842718bd02a600b80a911aa005c0548765034502a61e590d3092201743f4820f11be41f48b781030a7a1a740428dbd112a3772042ce130755005e02e801f0b62005c10b8b4d0152102438a88a107d612a4042830d19222cac64c8c3d0a320c940ea8c63038e0d1c8aa83df05f10d1e5828fc319010c9600f8715187a017410b87e9046a309c5828e1c861b005c5a68413010a017400b8217015216c42048715003e1fa483e916f046a48e4366880b160a0f3c27885310bea0c346b990131a190c3628d899104b245ea086c5b108120fac10b916f0d9a202c2b688712385021600b80a900ba09d4086808500ba085c2d8840907d612445a687e922de1a74366880b0ada17d42f8821b09f20ed41d78013007a0edc8858103061a186c655430d8a3613143fa87f91dda1f148e793291849043602e80170152043413ac217046b16c420483eb095241f48d88e24821b02a400b8b4d082616c420483eb095222845a6821700ba1fa483e916f236214f436686450ada17d42f8821b09f2470c1d7803d076e072c4d187bf0e863bb48e784248153005c5a6801f021a22c400b805d01ea043411a80a8821b005c5a6801f021a09d474d8ea1079622b4923428381ba00fc5f84275821a005c5a68217003e09d401c80250a56146c14181d507960ba40e282f983e2298a174ce0d18fe3522141c21724f6040c3f4916f0d3a0f2c37b88170fbe1f847d28f6b0b3e232213ac10d005a005c5a6801f160a0f3c14181d504ea0714295851b14fd0a0e10b87e920fa) (ReplayFast.packedGroup 6 0x392c0288d97083e034c25981990d320cda00bc00f058e084c5a5852b001e2ce420285b1236209140cb90a70aa223448eb869d058e084c5a584fb21c2435486981030922005c0a78271014e07946c68ec71aba32aa0f2c4c51e221f8c8f38e5109c9005e0078245032e10142d891b1214e0b1c38f921721a6106c20f849123ae43540818b390aa223441098b4b09f64384168840515ea45b4155801713520792168c69d0a7a3ce493182d11166121c10d83b7060e0ce628f851705f10c1e30d830705f20ce46be90131a2d0ce619c802f18f10ce66b38bcb19fd0c961db8484860f320c64e850f19350bfe63283c91bf90be6757873b1ce90bce01f81c115e10b1e00782930aa2435478e8b3905e609ec04d92dd058d0bce00782930aa2435459c84050b6209140cb91b1058f23440904293801e085483e427595622a841778aaa84e33e24053c5e31cf5028e053827d0dce028a11bc96912be0bec4b04235802a4c720c4c82b058e06220cfc19f119d079620f841b091107660698026838f28b451586ff145106f6202818d046d06ee41e88411e49053e0a7935d1cf506d6518938f144106961da84690765068e33a92d08147028c84b8728833f067c17b91f4833f25cc180897e8327064c7e38aee8327064c18282fb15cd064e56882f515b105460a88aac81cb039441482f5060a25ca0c4c667031207620c6c35d06b217da0c4cee10369061e51b8703147105ee22a8508815302a455c830715ba0bdc574414f87960f1464640e995f6299c380870b15f9005e118801681530d7c5698ab8802f03a41a88264801f16c40078549002e007c054800f0e123a4c6478dc7005a072c0a78d0b237205561db91272365053e00b801f0152371c64781cb015e003c5f78bed09c610443f485db1ae217043cf40ed850a1e1a007c0a9002e007c748800f002e007c0548dc7191e072c0768d0b002e007c0548c8f007e2d3474c821717da371c089851d01ba11247eb8e930e8a1c5411a8fa51ae23ec473340ed803e02a400b8b4d1d321fa430e8e08801f005c057801f01523a446e38c8f03ee03b4685803f029e35c400780ac829f005c00f80a9191e00fc0578dc703ee072c01685b10d1e3a4c1ff814f1c1249f441387510efe4ed20a7c017003e02a42d8868f1d2602bc6e381f7191e00b4107907d0a7a2f0c66f877c81db005c057801f0152371c0fb8c8f039610443f481d501da35c42e0810f04e103b600b801f01521fa47048411015e371c0fb816f191e072c01684ad1d2604541b18511038d02a605490d3094a16c494d80ed042e047c368937f026b03d417580f981ea0a6c1a58293067903d619d8339057e0a4a076c0170152021418481d50b624a6c38490d3015e03b461f8c9d18ca03d461481350b82401c51e821d14d63d7c1ac814f0b4503d600b80af01da314c054808518ca07f42d8929b187e0c240ea870921a6170480380f881db02a407690d3002e02bc25184a501ea042c46240f5815216c404280ed01ea434c94d85c1002e026c0aa8f1a81eb00e400b80af0152021418481d521a6128c25285b125364b744f291550b8222348f4887706fa1334220829514e503b600b80af0152021418481d50b624a6c38490d301da17040c381f702f62c9c07a41878612367c6dd8cd51baa00bc1e4821d064905ee057815502f6042c1e48d6682f7042c6a5927d19850556057830903aa026c0de892f129a1b1432e82f310b2253a076c017015e02a4042830903aa16c494d870921a617040768d9f1a7607cc16b80f994ba05543eb40ed8152005c0578085061207540768b2703ee03d643b837d14bd03b601690d30b6202a494d85c1002e02bc042830903aa12440f780ed01ea18bc3208b770aba151416b8a7681db02bc6b3871302de0a14050810b0316472407640f58792005c057811101521c242d8929b02aa005c042830903aa03e407a415580a21014035806d0de2024444f80d501ae46ec0bd40f9802e02a4042830903aa069496e80510d8a4bd40cf8463238503d602885712422365c4fb817b01a601b40134085848a065c04240a9880a005c0548b2d01f205540c38c83007209d407a87a0830f005c64d8c530a8a10b422387c71e22085c00b8c9b0b62130c34a4155802e02a464d8c53015e061c63281fd02aa079461f4155802e061c18481d502aa03e41a3418782aa005c05780a901f230a45978c53165a434c107907d02f21e7464e85c1028e04c480381f71485055600b80af0152326c6298c8302aa31942a2819282ab005c0548c531906151464d8b2d21a61244107916f11be1a74081873a81f3005c0548c9b18a62cb4869849101f22d342618ca30a3a05540c68c8282ab15143e940f981521fa407c8155002e2cb459781a281f3005c0548c5302de1fa463280af03fa326c6418ef70a8a1e143e484468153005c0548309030e06246e98d9f01f233543d0803f007206ea07cc017169a376c6e980b721a61244089851d01ba463c2108dbb0eee09d43a380f88313061c00b80a903121e8401c82ff0152061c0c487a10072004c1c9821721a610141db8fc9083e480c33784b30d164ad20c4c18700a206242df818d84ea06320c4c01701520d0c0c38393169a085c18481d521a6101417c866f03124ad41db868b0afe365a17cd2dd042e434c20288a10952)))) (q (q (ReplayFast.packedGroup 6 0x4d6403a8dd9023608e2126c6f3149a27bc26985d314b20d9417e8a52846b10c40a382350df2295211ac431028e295a116c245032e1b4410692a125b216d4133925d2332139c08f82b3055a03d404c8015029a1b7417540ed8c36003c11640bf8a2e186c37e800f0a5602fc0578367046a03b41be824d022a1a947d98af70fea1ffc7a787cd0ef62be457a86e10ca61b5c34583ed04b634742038e9719420ef48c384eb0751096e09883a8849b3acc3068e1481db08d430d80bf015e0d9c37e852b0a2e003c10786f301da3acc370827515f2093468b813110c2295a126d35903ee374a076c20f0dfa003c3798383015e0d9c28b8493022a3ecc3fa80ed0dc20ff457c87a50bba2b3412d899a81db1a9408a8367001e32841028d1d26b237640fb80ec846b186c05f80af0dfa14ac28b800f1cf239cc12686e1022a083c13a8c83040a33fc9ac81f71b7508160988e3f21f20ea205fc6fd0a56145c30d800f017e093410283fd042e183411a8e14840b145c0078eb31c360db4249800f180e085c08992fd0fa61fd429e8ee90bae17442b586cd1b0604641029319144909366fe860d1cf102fe10686fd0a2e186c007827d0de60a4c37083fd017e026490581030232093483c93a71af902fe37e852b0a2e1b8415b8d17193604c411380bf01ba295c5668d5f13bd0ade2269034852709140cb800f1d66301c650849302264bf47d687d30fea0edc1de853d1dda3a5c9c68e3f08a6365c68e427d841a1bf429585170c36003c73c8e730dc20ff43798113274e28e408c8d6684eb1bcc5644271880e163441a889f0456273414f81d704d909be08883a884cf152408f8217216a2c32131c09b1ddd08d6089823484b31fcc1b587a8849b4b0424d8d7c84831bf40e742399b06000614281f709361cdc16b810b1fce1dbc000876a846b124c83c41cf8826073a118c5790b0d061e0c387110e0e28ea116c6051cf1084e0d192b30769005e58c91ab002d07961f484a50946485c2e741cf8c0a187470d4117822e0faa0dec527268106ee1b281ba837310241df41a9878e22520cec52910fd036632180d8832b100c3614189894a0fba043c2a5010d0086203802082f3152c0d440478a2a011a0bac033063d054e45f87a681b318d487540d3856e09ba064c3832091028e0fc880e81270f248264087855e27fa02cc1f912cd007e37b8e9307fe342a00bc24912dd003e2d8800f002e154c63b401782a6005c02c801f20460794043871b0b62103491c85830192034a043c5b1001e31dc064801f002e408c0f280590d8e1b140078093037205d406c8e4b21aa3c742d8840d0bea028c043819c8147152c051812082eb005c04981b9001e3c7402c81e50e2e09042f940938b62005c02c81e5001e00dc2e685530d8e1b140a9840d24720f3c3dc809282a7003c0648e4a81b32e8430f8bee8193005c0f280590d8e003c8708209006e0f3c06480930b060362064c00f21c2005c1e78f1d003e408c0f280590d8a1b1c0bc85b118ee00dc0ca81b904b21bb42ab85f3272a1ee42c880c881b3007c00b800f21c2408c0f280590d8a1b1c0bc814f0b6231dc1e78037041209940498231045a1c8479e882122f60364162824c81b302ac28a80ae8193032406c4059802e079400780590b063c7486a832f06fa43848538263079e084c11c837a8127024c14e81752189034e1e78189141d0166149801f002e408c00785b10a96154402c8017003e07940e7800f006e17342a885530b62054c11a826724b606f430e80d284cf1b5c295868915ea034a11ac55301a614dc30e81bc82a73ce479f829d053645b40a941cf802e0794007814f0aa60f3c11a8f530372099c0e784d321a9073e00b81e5001e053c2a983cf046a3d4c0dc82670d72201c0e7827105560ab402b819d04fa1072133c52b014e2c042c28b02846b003c2a98017079e053c00f81e50b9a16c41328267046208b48b68f3d24720f8413a88210126207c79c8235049a457c08080ab18e602bc6778e3305e6356213acf610a56029c8bd4271802e06e48b685f304b2265c2c28994849b09d4169858915da0bdc5714239853a024a06cc0d90919084e1548351069a1c920f2c00f042a45ba0dece091bf60f1417441998ce21a4c322841f0836122a0a9d2390be6103411c414f876e40a458240d382a63a62042c0d908bd005e007808504f6005c0078b39080a16c406990ab002e16c42e7800f01a62ce42a8814e810b021400b414f85ce434a069c4050b6246c2053c1bd0a3e145c9d14017801e0b1c10985b10ba20b1c0538017001e00dc13d87a125ba17ea053c017001e09140cb84050b6246c486988a123fa429a00bc017001e0b1c10990d5065e45ba00bc00f058e084c5a5852b001e0b1c10985b10ba2005c00782c704262d2c0cc80d30aa6053c20980a6837b3e243b34199801e14dc16340d3801e0b1c10985b10ba2005c00782c704262d2c20285b10a7a154c06981e50d3a1aec01b89352362485c8698423083e12441388051037a06740cc92a905d617dc19a810304263c74044833915220be4310824d05a10be620987bb18c90b4652382f884e3003c01b87a083cb003c163821322dd034e0078017058e084c5a58405076e45a406986bb006e24d490b90d3083e106c1db83252456121a069c00f058e084c86983b7002e) (ReplayFast.packedGroup 6 0x54e201916902a50af66e682bd1d450a9620283cd0f2a4a948b482750cc2410418f82a485ff065c17f861107360c946ae906d001e34a46888b65063d01561e686e50f2a40ec02a9086864b008c689851b005603741e692a5084e4c5c89a90ee863f0f349528795207622845bd42ff832e184417f830b1992003c66342ff80560bfc28d906d01ba2e2418ccd13001e344217fc2ff061700ac28d8bb285ff044c01c83cb05fe34bc5b48153079a34ac2ef839e85ff003c5b283cd0f2a4a942138661086e288c3548d2885f30f343d842f3880e014422c8455113d063e30382f3031e184417f800f1a0a0f2c91882f8860f0e1c16b81fb0f250bfe68382ff079648c20c7c2f301320c1c011818f0616146c04c8051246620d49bb81231ada492c926418f8132008c0c7830b8c220c620c7c09902fa48cc74386111d16083c03a830b01ba38f40fb818e863339bc0079234860f02640118319060d0746919858d03a24cec2ad8f17034d0c6604c8f1d0046184491a430b823221a2183cdc3246636e217fc5e11a0d0ba6174849885fb115445242f98c220f2c87e8d0485e7322c174c00f0cd5055e0508033092e04243e984471fca055c79742e795322844035896e85a7151c88882d30f920f6c98142d3898e4442068c1150a2204c47e68b8e804f034401342cb888a048c724427187e209c2163c0231cd10a9e35d85d284e7008c73641ff804634320ecc3b12452076201ac03503fd09c61fa9388846b09c44c640838eb2020a058c2a7003208d41a48e1901620b1c11a8019054e09cc63540b19c32008c7078e2105a60f3405892a519d2109c249851502262e6426080090fea0b2c87284051c590b4e70c8e611c050b1e01c8023058b454470742739c32145425e82731c050a9e1638019069208d415382c5004600e48a885290876449c8fc83b705d10b1601c91510a5210ec8938e0918ca47e41db80451a9615ac77590b6854f184400c8e15054e0b1c1a48235058a02c61e680b104810b161628e0885a33f6c92642c598ca01141628745078642da162c3f710ad0a9e1638019069208d415382c5004600e48a8912719c646bc72d42c599ca14a421d8c6523f20e6c6a542a78c220b1c00c82351c2a33941538e0919ca04c41ff84930a220f349528427022613045cc87f50012439416284051c350a9e1c282a6858f08d400c86111bfa03146728c651c7e1d4c7b582ff24590b166728aff0eb2214404042a782620fdc24987fb22110a967dd878884e704c46da41d387964112067c3c3230d006600c91c10c3e033c11a861303a636040628d1b193e38fc5c6875083a703143d59091006e424408d801500ea415436e915f04e60abc0e98219063249e400b4273829a2b14715827283ff151c0ff911084e70d6400b408f811e09ca02bc2a7054a015c37440cf8032184c8df8613003208d416280cf1f223ac2162c61f018a184c11a8d1b07fe04c410e80810ea23e9497e4085891e021424642818ea20202138c73106a21c9a042c419010906660118e9c8033187c00c40b1879a00ec1d0839f0aaa0a0200cc613046a3afc00c8dd7193e066474a80b11d6210ec29491f9244e1c646c040b19d2a327c2888493008a0e146eb802d038a0374089805b0e8a3e943bf8a8f02de23640c580b10981066601c8c0118060f348a88795254a3ac421f81988033327c1388e95193e0064758925d087614a405791f906c63604149c0dd062d006664f83c3008a0fdc06e90db216e2fc475e87450e861d2468d875d0ed21f347d38019230e0cc405742718072300460183cd22a21e549528eb10aaa06660cc80dd022609c468d4281a5ba27940cc427d850a374a13ac62d0ab109c601f84488333101c0288d97155a2cd423084670a620664129425b8bd60ed2127c3630ff9093608889ac84731e2c0b788d90bca462211ac2350472093a120c795254a2ab429890408473187c11a41998d161184393869103320faa11ac3d11c2d081636d85610aaa0e8a0c3c209067d00060168000817f061c05f800f040a3ae43068e16840b02fc0c3800f0c1618847144187817e1bf41228197030e083c1028bff04ce02ac1b38111046a129c08d8b1b00ea205436e82611baa02648af82850c9a284a11ac0ab0222327406e800f1d7235fc11a81610246049c68c8129013220d474942358eea1dcc3ae8eed063608e46ea93591a3108160c3820f017e003c28f8205046a046c03a88150dba0264091860b195e36d469542358a3e1bf407c860b041e08d404c9359004605fc752801304e103e610786d125424b6492e811f01ea03e41404205817e003c102423988024522116c6d1041a4a84971886c830f02fc37e800f014e14ac10786f3045a39d47578c9d0472044c21680dd030e046405583670d4a1fda0c3c187146611ec4d54239993a4b046bf81090c9244d484d42359b2232bc7328d2a845b08143058ec50eca32ba102c60b1d0d03b608d84a700ea205404d86dd0276022c35640e986fe03a205fc0bf001e090205fc0bf0a2e186c37e800f01da08b40578367041e081437083fd046a04a404c935902fe01d4009811b04e24e9c6b84235801e083c37980af046a129c08d8b1b102a098436e915f24da28b455d830b15bd08d6057800f022210c40a3824d046908161c18ca1005e04441028d1d0132)) (q (ReplayFast.packedGroup 6 0x3e3412f80530c220742029c5230942281420b805306850abe01183c703fe3aa412390131b9e09cc6bc4297805e0f1c19f41d1a02635da0e4c00f0c0e34aa0e0c1cb03ee16520d7c3c70a8e3c340fc8569227a1f248a081af00821e440e440c38186032c01186110382003c91e87651d39070630880c301960f1c0cb83910382008c04c81d11d3a3a6c78e81a90a8a37220e8c1c101320f1c41a81230c0e3b24762820f0a2a391c03a87e702061dec77941c18eca008c911840b0132070401b820703a107061e386071bc203745989118821316ac08440d580a220d4179889f076a156c06a414b80a2101c41a889f01ae21ec06a40c383b2070400780cb0186003c1e3803f052e0fd4011800f005e0f1c3088e9d01ba404c8f290451b12142c0a542978c220a5a123c3f5078e151c7868edd0f821f1477687e126dd07663b280ca8383032c3b281d90382032c1e3803f0c0e091a14bcbd31d85091e5e98ec48383032c12381d900460dac01f802f078e181c0e08fcf2292048c6c58bb901ba142c8f2424787ea0fcc692414b82462ee2065c0cb02960c1c0a580cb11f9052e065814b048e003c01180390c220b12123c0231222091a0a5c0cb02960a5c0078e21057a008c7058bad032e0c7a14bc14b01961cca139c11b163507fe1ae82ae831f07dc87f40cb81960ba4065818f0196052c01c915101bf037c91041998c224e6206fc00f0c22329a065c14b032e032c00780df033209cc163802303fe33f47bc80991f96222c9ac803d23320b8c6b28db9067638ca0ffc03f17ae03740ff8d65094e046c12f8e6b0a2a113c08886151c660a5c738425f8dc6228429185b71eaa47e20ffc3f51aba07fc7354199801e176401c86110332139c0ee80230222097c6bb839b06323de404c8fcb21be00f43db90371b9a0cee1a880ac84bf00e427381dd094e046c848925b06762c6c12f82951b9a0a1419bc1cb13e1037e065800f029648f419b86111a0a39fc1fa83cb005603748228e6302463a143ea80de847307e411c4337832e00e43089151066d0cee220897909b90cde91e800f1a460f2c19b8ddf2026074c6c44337801e0f2c91e8d23007e0fd44d187431dda05bc8a48d89224607740fb82850991074e01c8405079a0bfc3ca9169066d059e08381271092263a065c14b02ce032c0e98099067646649ac80231cde38cc6dc80dd02220a141128d6502364f3a19dce81025239a20e9c09920be00e486f8335041618440ee81d32122008c6e68ea9064f35dc112c31b21424f320e9c33500f2089474e40cb82ce02640a58051080e163441a822b004e0c9c8cc8bd126b2136444f829f01960a341bf80991232355a0b3c14b03a6059c19d802319f90cee0118e6f160a0d1a0ffc0dd024e4524878810501421d443aa84270eba1da47d39309063a039c0b082ef1c65059e0ff8023067a0cec82881670046181c1bd41678072139c21d8bc9094e046c84884dd02ce2c6c31c913a867b008c19e8023224e0edc21d803f17a61804752852323f20dee1cd8d7883ff07fc011836b9d3e0f2c1a3c02b067d074e0a5819706d60dec3038d0707ea00ac1a380dd03a50dfe6df8d5d1a6d0dee1b5832686bb046c253849f080611542918b73230a3e34404852e855f100c22a84a1111e1a6c1a183eb10860d748798145055e1f3a1b5c03922a218440ec803922a2181c76481530056037476283cb1cc509969ca826486bf1844688422d8a5208b21acc407094209741f585b30a4611547aa91fb109d0d4616b8852868f048c098869b1d0d0d0e2919242865b0abc99241c983920cb219fc0dd1ee10cf63008d128677181c68941d98c0e34920d1c5d5255e068c866410b8142042c1428cf6829707640a5833b001e12fa19dc14b03b223e2185c79508f247a20ecc1d902960c2c007833980461844707430b83b2052c01182478c0e38420ecc14b03b2091c183c00f11cd04260848497060d091e0ec814b11f907660a5824703b243dc007861b01610766185840700a20f3401c81d88617239401c840725ba065c1e682ff02d305a43ca42a5879a0762123c14b048e003c18582a4857b18540584247829623dc0a588e5007e065c1e58bd302a6091a152c61119d1052e15e814b031f0644011818e8323008c3038c96831f003c3088c9482970af40c78027032e181c0a541878a8615ea0a5c14b0c22003c6178b3b07ea061c24a8c45092e20dc09389e91ec60c7c01e8769195a200c4434187801e30bc25a8187054a048458d4187801e07740c38b3b0072064462c83cd05fe1e5419bcfff0aaa095a0c3c00f167610143be87850fca43f41db831f273d052e3088b3f007232cc30d8cb702961fbc8ff85b505fe45520a5cc7d18620fd465980392216040c0a58c5b066e06420a5d029211a052c0c343378f061e1478887e521fa0edc0a992a5225232ba15ec607057905a62a78168822f0b9434b811685ff0f342194153879a054a0ebc67d03ad05a68668168857b063c17f82bd004f0f3455680510072437c04c92a500e245140138834866b026484742bd857a063c17f80230132423c9df42bd831e0bfc308923d081a003c01182bd1d46417c86f80991ef20f5c0f7820b1b9a00f46bb81dd09ee272a15ec00f09c2437c7bc803d05790cc634591a7064b3ca48f442bd80460af217fc2ff031d) (q (ReplayFast.packedGroup 6 0x3ec86b905506aa0b9408b86290c7245d2061c099080e2f42055c54707c9011e06f80430082032c023800f015633c400781c9033a041c0a283f5021a0b5c0fd85ab018504360078cad078a04320a2c00f070630bc61683f1265902ae02381970196010402180df033a008c055805318e502ae007819d0046051461e8c450156185462441458dc6169c007819d0046041c0298c27192a0fd40fd80eb85ae030e09380eb0ea2263c0038005275a07aa055c4a10812223c29283450faa1bac22e845b028a1b040614047832e032c020804301be06740118047033e30f46138c97048e31ca023c183163e2c8c61c88e318fa011c05541838306311c0ec860b1891076643781c98c2231120c1c19d04e20e0c08381c9186232bc0c1812709361dcc90683a9110a32ca0e4c10704e20e0c0e4886f03b230bc9828c2c8393041c13881c9186232bc0c18cb7024e1dcc1d441c98392182c6588b411686011a0e4cc2d1866145431e419f832e032c020804301be07fc0cec02307060da49ac819d247a3de461e8c51007a02b20ced35906d2008c0e4819d187a325c64993b118a1067604c935906d2101c028858d106a227c11582e3053e035c1468d97076a0edc843819d041e4f544e6819e839302649ac836900460e0c0e48c3d192e314408382d7015a4f34050803d0b25091e08381d985ae049c12340df8082076406f42478b5a089c93087510ed21e2c0f2d3c901cd076644b80ca83530edc9028c96833b06746228601188d06760ce8601115506766568c59276232ca0c1cc31107632ba036c40b04ba04f45b589c922660252021c041097e010400788f88083010491d804100861bf4058818300da0d14020804308aa0ce2061c34f0e5901b602088e50087010c02080cb001e026c78e88f707ce23ea021c06d01960104021838f048d01b602080430306032c011819700da38340d4853d033901b6362800f0186065c96e840700a201b421391a90f8a1f84768850b166a10f421a872b03b101b636281e5023601b20f2c6c5005e0f1c9c584df212a142c29e8a1c80db4b7401783c704b614f41cb87c50fc23b4428584d725c60794036425b8bae0854036c06d00d6052a123c0bf0691076638286391319010e00780230306010406583c7032e010c04d8eef1e3a0a1c0ff86b119c6367414a901302220a146a4811b1265010e0c188730b6a16cc02084a1001e008c0cb80431742148c0d78f551c81010e0c1800f032e010a0c1c0410196060c3b289f8830701040ec800f0e650336205805108aa096c7ce40c387e60fc47144041819600bc1e3838f032e030c0208099019a060c007820f02fe01d40098103004607440d783a510aa3b443ef87e70f861dec1cb853d048e4abc1e791e2848f447404841af894221cc20581ae83a31b149ea85290ba64b8c2cb84d70a6613520c1c1970196030c02080cd013246641e3818303a2008c42a824703ba3aac751811106ce494c723424781324d641e3829083a3065c06580c30082060c066809923324d641e380230a52066c0e88ea318fe35da0e8c3c701320a420cdc4a7023642440cd84da8307033404c919926b20f1c1c188730816169c5e88365004607442918247052e060c0ee8d771d5202b401e8f788307008c78687c90f2218540c1828f11690a5e0118601064e0772123c0231ba234e43d98daa83a3008c25083c70a4a3e340e8829116c63aa20e8c023078e0a440ee8d77044a3732066c099233248f402884070b1a20d427a8bd10456033410780750392052406b8ed9210e17ac26783ea819b02642c6822b2332101c5e8805109ea20d491e83c70392052406680d71db2421c303932b0a82037449341c981321634115805109b106be29186b109063e348664043a5ba0d62020c0c301960f1c0cb81d1048e01041078043006e497458d925b020603740d781a91c8e14546ae853d0fce32f49ea877b173e332a0d7c00f16c234ac8b3860b1a59010e107802f078e072472387df0fc21d743e18f6b072a218c21380dd1aba42dc0028043023644ac40a84cb2725010e65c93b31979010612381d101960f1c1c780410416081c15782968083032c06181d1048e00bc1e38383035e00dc58d925b0206037415e83f10352391c28a8d5d0fbe1f843f38cc716922d143e1838b1ed61dec29f8395216e01940b581630712010c02082bb06821ce215ec6111a5106be1c780dd035e0abe8ee81a8835f2d6c5af8d2919b218040d74297877234a2123c1d10186032c123803f078e2f4c107802f01ba404c8f28edd0a16147c29e8b8127aa0a5c6c94247807e074406180cb078e2f4c12382070c220f9c6f24247807e0f1c5e98247006e496c80986111b1d091e01f83c717a600bc06e922d202647943a2850b0f860e5421391f91b1e091c69f4297894e046c92d801501f6435c09184db0a1636d20e8c0c3032e074414b800f0046181c15e429783a2065c06184a1052e148c01182af1f1a0af412f80530c220c6215ec1ff1a250abe20484031a250a5e2ec81ff00460d7a0e8c1970196030c1e3802303a2003c10782970a4607fc80982bd1af10a5e107800f071e148c0ff82bd052e1b14157859722cd0af642d84a10236205486b91a0855f1ac43628df127a90a5e01183c720261b3a0e8c023032e032c06184a1078e0a5c29182af0812) (ReplayFast.packedGroup 6 0x3d5498481668473012c1c183c1026210e43b4844d02362c6c11c82ba8a1b02bc36c837d09d24032283c3c70ad60d42261c0a1020a47c224fc497024e41ea1b0c5ab26150bf643b894283070284082865881d70f2c2d5836080a703ac20c83bf0576151c1c1805305d2111c3e38f11085a044c0ab92fd1f7a0d1c1e082fd05c9014e2d5807903060d1c02983c107fe4bfa0c1d0030862127c25387890306130a27dc61305c103ae07584f985c213de309841881d703ac20c83bf0b5613dc1e084550a82183c1728e49114a048c7f2834689ef0e0c88387c1208d03ae17480eb05d201e41aec35d00a503ae20c83c124ba2c6c2d583ff015e046c0fd80ea89e30a14572436586ca17041f543258ac20c92276c617016113ae353849a89d31a8c35383ca89cb15042a182dc89c7183c1e540618a86072c0fc806089bf1a9c93744dd894e0faa26dc37d23221f5226ccfa50d4e226c59e44d7922e01ac4db44d5823e497489d84dc89a710cc1c88297015e01641b4416782ce02ba1b0c1fb0d460d82267c3c107360d5212ac8a10072139c92d909104aa155c5a791e923f24c1c2928810899b150c0fc881289931a2c10244c78b360ea2261c60f05c9130622c8080890f049c24342a7841a0a9a25fd0c7052a19948f444bda1f63f3a258c119015d1296773808089472c1c00140199eb2006224dc543005a072c93740d5880e0352102c03b040904365e4810c84bf275412f42679546099a12bc63b04ad060e294818286bb27541ae4019848a006206cc63b01b1021e14e8086837f45a40df4253928e094a220c44122c9095e318825682eb10b40ba4499834e3d0c0d5446d880211b2126c11b015e1234126448f823643fc24781ef05aa496c00a9054891f10042d6822702de2dc4040448d852a197c332930681d703ac1a342f5938a26f417a89ba89170b841cd8342833f0bb40938107033e4644173448782620d52241c37f20260efa186c347007e0c3491640bb824e028405d447b88320e6c1b5446f86be0e6c15d446d844e3bfc28340eb820e03aa234c1c52165119680d82c484fb0e5479686848047008c13e446380461f7222fc0230fd50c26011830888bb008c960445b8046401a22cc02310a101de011807688a7008c389444f80462a3a226c023258d112601190048867008c75e443180462cba215c023180510960118bfa815f008c057442380462ff220fc023181510760118c068837008c5aa44198046327a20bc0231bad104e0118e948823008c75b43f580463afa1f9c0231c310fc60118dfc87df008c70d43e7804638521f2c023174d0f7e0118ba887b7008c75843d180462fe21e5c0231d690f1e0118eae878b008c75d43c1804632721dfc02319050ee60118bd88767008c5ee43b1804639da1d7c0231ccd0eb60118e728757008c73a43a9804639ea1cfc02319fd0e760118bde8727008c73c439180463ae21c7c02319410e2e0118eb28713008c76043878046385a1bfc0231acd0dee0118cc286d7008c6c043698046360a1afc0231a750d660118b7686ab008c6bf4351804635f21a7c0231b090d1e0118c3e868b008c6b843438046352a1a0c0231d2d0cfe0118e92867b008c647433b8046371a19cc0231d210c9e0118e088633008c5f7430780463a62174c02319350b960118ca285c3008c63242dd804636ea163c0231ba90b160118d9e857b008c6ed42bb8046314a157c0231ba50a5e0118dd88523008c68e428f80463462143c02319a909c60118d1684b7008c6854247804630a20f5c0231a3507660118d1e8393008c67241bd809642c20d4c1770e09067e4948a3e833b1e2c3404191894e064205dc161250602ea0abc42d02ad066625085231f1a1af20c8c11b09b5060e21e933e80930aac02441459f4a4072087c6fd0161032e25481bc80bb026c928404380563fc403240238046187c0654041a56a135a011c61f0c22008c021810f008201741e284e724ba047c0148c590a8a4b246568bc50331043e308804100ba225c65340df8236129c536909080bb003c020805d0321030e1be885e80bb030c10b805d004a004c0a286d125260474230847125460ec202ec6070082003c061805d188e037c77780f90135037e3038041001e0174618884b1951030e30f802280bb181c020800f01be101c59f805d0186311c0128119002a043c253929320aa0fac170886a821f003c020860701be0bb4061889318b6311c08c920b0132010c0f8821719524cdc28d83910226282450583b71829030e06f838f0186181c020800f01420e9c654933707223e840d48cae81bf008c1228407001e01043038b3f00ba043c06f81458c0e010400788971951043e00780410c0e31f40118b3f00ba311c087887906b232ba087c607001e010463e82d71952043c24b851b108d037e25380ed07d6172c2d985b51eaa4c1a061d25d023e085c36885490bae2c342d980ab8cc21572020c61f0081011e09e88348047037c021804101960e3c011804702362c6c0618c7318a204340558c948187037c02380410186184494d85b7001e2cec16e81988187037c02180470082032c1c78197018631f4086900a8187030c08d8b1b071e04340ff81450156180462d40ab8a8e02ac2bd87850d3a1f2488f9306828b32cc62c8c2f195a07dc94b410d82362c6c253820f102a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc77a8081007a0cf4091840308aa0ed499c817a8353049c5e38280829f1a0405740ff8096089c200803f00fe1d4c7b587510f16007c2d681e3041e044c85b80dd0056016c0e18205095a0274213842d27b6053c01285370232005416e80ff02de4c8a04ec78b0eba000c05e81a9013a002c0f682d505ee12c407f4205844e100401f807f0ea63dac4f48cfb06fd053e1db8245032e02bc34082dd029e100c901825d078d078e25a807905660a8415682b10c4e18d41ce84310486038422180dd085a271a025c01f0096078c1028153083a10c42fc8318809701e400f823d0096089c1e8c09b1e3a0c240ea894886ef27a41a1404b8072007c60283ef02a60d041fd804b06ee02bc01289e906d10dde10e8ef10ea61f4402583fb03e60d8c3cb85a1181d081624081e302a6007c10280af06ee0e3c1a0829700560bc4913816f03ee23721bbc2270b5a0f4419e833b007e03740e58fd71ede0dda1e8c5ad044e3bd43a8878b06ee0a9e86d82ba840b007c03c8495040a0e6c2b38ef50ea61f440f1919d076e4a943ca843720ea0a9c8aa439b871e0e6c1b44083892e049c04140c98b5a03220bdc40302f5020e11380830e1d0f1e90b9000874f1a2c2dd433f8a6641ca178c1cb052d060e06e818280a7014c1c942cb876e0f3491f833c85470bb416b836513490a662198129082509e620c85fd071d09de1c781290679095e1c88129067d088e1df81bf85ba0ebc0e280451fad06a63ae878b21a202f2096c0992331033e0d4849880af0a14162401f801e04b400f805300ae033c0df8205079a40ec9528b7f0f29081619e839b0689033e02b80cf001e04b402981bf08f6122c3f6846e837f014c03c80cf01361edc25a805d0241015e03c80cf0136003c09684b5003e014c02b8495164a22840578219040a06fc13b827905320a8c1bc80e4837f1a3c2db88a103a60c640a2405780f2033c04d800f025a12d400f8053074e00e424a8b250f6e015c34788a103de040c2db8219028a19d421588a50445051683993db236904b600f8053025a051421283d1063e0ce20a2c01f00a62d740a2412d801e033c1d3812d028b014c03c85ed04ad04b61ed861307cd033e0df812d00a6003c1228875003e11ec0298145076e0f3406741458812014c0a29169063d0516029814507360d141e180cf828a48b48098743068a3bb43e683fb0c1e442406782cb069d05161a382f1067904b60df8053003e01e424a80af022a12b40078409025a19d421584311f1e3e3445281230a16051420f412d80a61a3c2db80af114212b425a800f048a21d418f9073254a4f6c8f483b70d5246d429e86551e5204b420c841703ee22f2096c40900a60f1c096850b1ef504b61e3850b0a3a0b940968306878f1a9c08a81fb0af6136415d8745245906fe029824510ea06fc029825706a20e6c1744257801e007c20480530a46128421d90831f1a1b8c98491e9114216dc408865b019619120dfc053003e12b4007824510ea10240df842505d20c7c19c83c3025a149c27183da837f003c029807904e5051606e924d097a1dd41e98144836308043fa8eed1c7e06c419e418383963f5a00fc01f037e014c0c184cf1c7e1d443b482830a0d060e0298183079a4a9421f800f00f2125405783c70506045420884230d4e074c12b84bf058e1584101828508090f1e02983cd254a109c1e883c701ba04440e98e3f0046128a202caa712fa01ac50c418380a610142678283030510160298079092a02bc2028283067e003c20886a7007e0f0c0fd85ab216e1d143a18f690f9a4e842e3440586720f1c01583c3104906fe00f8053090610141e6900307820ba401c92a50f2a044c1ff813105fe109c21f90710fea3ba43ec844d206211140df4483803e003c029807908320f04174833d036202bc24a8be3068d060e19c83c703060d420c9c0f1144e064a00fc0531222014c0078079003e449c13983b7090e0d847e7922f0ea50d8619e834703060f02139c43b0072414492d849523f24c1c848865b0a52026c36a82071e4d097e00783b084b30df443b8962803f01e41fd801e81470d441578547014508e61bf80af0d4e114c7fe8832844721dc28640a385ae028a0b3c54107924cf2097c383201d014e007825f00a60ec2096ca812459014e139840904be014c03c839d162a04b41fd83af08aa183c1d48527114a414c724848307d2210c0c683b7269504b601f8167075a27a41bf812d075e115445284c6825b00fc4f4837f095a044c06e83b3077200ac27083c3245a41143a287430e92048c097812d1f4a3bb43e68fa7164201fc06783a9044609620b3cb15073a102429182390dc622841bf85b702cd0bf62d0805a84e7014c12f802b007e0eac06e8e3f05061d443a983ad0ed23dac2b5805b06fe072c0e682dd04e60fc212cc51d1f7a05ac12c867684bf0bf40298361079210ac819901307b6097c1b5436185fa014c21c841085fb014c1e4836080e704e4280407180f201c48488073023e121c0a3925f05f910e601783c910490d8687a922c80a7014c1df423989ba47e4063c5b9018d014e20c84fb00a60cf411c82e906c20f041c183fb0b56127c1a384ad08720b94590812322121d443e192ef0d3d10e619e823905d2147435092ef0e7908e602583fb200610c411c86e304be22842db834702cf) (ReplayFast.packedGroup 6 0x15400f83ef0bfe01542de80b08107180c02a408182220a147fc8a1280ab0204004809d00aa0ba401f80830ea63dac0c1408380120154174801f1f5e0e2a02ac055013e007c0be807904c602bc04184a701da12340f780bb07de2ef41b18285018502ee03c8263015e007c11e8459177a0df443b811105cd020e03c809f04c602bc00f808306d218241a14083820e020a02ac11f015e046c081809f003e020c02a8368813f083c122819700f202f40e8809f003e0e3c01680dd071203040be80af050a04441b380bb06d212341268f5b1425030600f8103023e046c0578369050a0d9c05d405580aa100406840bd8182100405e80af021a0346113818f1f46049c1a340c18ea21e2c0a780bd80f209140cb809f89ce005408f86d1041e099c07c92a305660ab431986dd0332053204ec01f010200241ed843302de089c2d6809f0ea21e2c6d9868103da0fcc05782d509ce047c00a8013007241541d8809d06d5027e20c801f1f5e10ca04ec4190142041480990cf076e4eac90184108103020404e800907b64974057801f0866100401b8227013e496c1b582d7024e1294261409f803e020404e8433040e06f204ec009013a01fe1748009003e0e2c1138401007e01fc3a98f6b0056037417e90b6813b43540818215006e4974851925b015e027400f809f06d20dfc200822707920c3204fc01f013e30341c9409f8802049c8a487510ed21e2c16b82270b5a0792041c0a1024e01e400f823d05ae039c3b68755013e0fbc1b1821d0105027e03c84010981027692e80af042a00dc92d90d502060d1c0508127003e0e3c200834708b6089c5b340419eaa027c7aa92170081024e0bc81770a9612742b7867f034d020e0f9819e810302040048079003e0a5c05b82af03fe0a9c19d4081882e002415782c7003e0a5c03c813101020b145c787510eaa1da47d3856b06be046c253812f177a02bc13782bc81030b1c00482af016e083c15d81d1057a00ac41283b7224e02fa03dc0dd017901ce01c83a1067e4a9200cc84f003213fa024d219051a0afc136401989561a441f5400d83f2024a004c0730012121c03d8049044e10042524009801202bc03980490802089c00c800d01020f0401f807f0ea21d4c7b4878b1ed61a0491682c7076e40a4041809c8103012409885110506020404e82f9036102061138401031e020415d875320521f44165409d88320a0c208400980e6002400cc0490b5a089c1c18401022610b400c8da90781006601f807f0ea23e6c04e40098012448c006c3bf05060eaa004c00901e216f4006838705060b82004c0f10b7a006405780790012392c02480d1001a0b1a004c019015e012400487630f221a02004c363022a0124018828503fa1004340878f0f223eac3ab83151e02001400480c1096e2c2a078c019015e03c41f985fd009103c6024860301a200342084055833a1d42025c1f105b9006602a804b003e01e400680f1003204be08c809b241503c602a800d0092012c24382210ea21da402a800d090e01ee22e8f6306aa0a0c22640558096180c024404b8092100402a807b0232012a03dc2c521760fc402490d507e616a4200807908b201cc1c3812f0eb2273a039c1e30091015602a82e080970d0c24b80a127061dc402583f315fe00241bb404b8686012403c804b070e11645e5405580aa012c141838680ab0fcc01f846d0093007c158801f00920a5c1408369001a090c08981f9030e04641118393085a00d4504820b07dd012600f828106d2107460284b500f201541f683fb07fe0d041c8800d095a0e3c2de82a107de081c1e380dd023202bc35381fb0092086c03d80f10db2149c9b4819500e604fc38d826481e32714525813901e24d9c2c582c9015101261f582d3138a012454d42d39f820e9a024d2db00920382150c01f05020da402a83ff07220fec1a084ad001a01e4122821d03ea185c11e809b071225740ca8211015e1a9c1b1811512e21c6c1734055803e01541f7861305a5015600f838f003e0bdc169801f05020da41508391078e046405781fb0d4e16ac02a8341078648b43a287431ed21f342e3857d24110f1e103927b071e0bde56783928543007c15042d3803e0034158c39105430a0c1c74281803e049c24b8f630ed61d7c071838f0736426c1c94243884e003400f829703f216f425a8113030e04641118393006a0b4c1f7869d0416412c506422380f212520c3c01f052e02bc3538186840b3ed40f441e38bfa00320d4c0dd228e0c72041c5a90f2a14f404186030b8e1a9c05791230a6e0b12041c1ef03f612c493d400d803e012c21982270b5a003420981a901060dac25684190c4a3bd41d88751254a109c089809d8056037404e4083803e020c21941bd8c120fca0d4c3b700960034209801f037a10ca006c01f009610cc1138401083200fc03f87531ed600341db922c801b012c20c801f08661004113803f00fe1d5c40285ad207600342b184ad0bce181436f819507e9003601f801f086610041b59057001a06a207fc3f101ba088a025c04b01fe089c03c801f047a0f4207fc079003e08f41f7821d07a1012e025801f01fe0e4c0f1801f20660e3a0f1c01f07920e3a07fc04b003e100411385ad01fe0efc1c181a9068e12b40f187c30d3e0edc582920320762f845b941e38b5a089c20087511032)) (q (ReplayFast.packedGroup 6 0x51404c83f101fe02260448156832b07ec0fb83b11e3a0b720bac1451f9620d40ba418f828a04f40238fcb02eb0ebc0948392822f045c0a280ff07e2082c0998207015e050416e924502220384142893305360654792845312e5045e1df80dd028a102c08b83f1041604cc0578111121e06540acc36508a6246a08bc3bf01ba045c0ba818300d6047c199818f125624841d6836d09720ea42938924822f0efc06e81ef028a102c09e84ad032a1a3407d82d500360fac45385a704360d4c0f481170f1a14dc7b580cd037d03fe0a2840b048a0efc03281ef02b204f425681950d1a03ec16a801b07d6229c2d380cd04360d4c0f481170f1a14dc7b580fe832b12b409e840b023201ac39f83ea82b3019412283bf06fe05d40c18105065601ac08f821704220ccc1d683b105ba351481681c50752254c3d6852709722552099c099028901960a2806507e202640a080e101b70b34164826c80cb0efc06d8145081607340998455240a4cec1db847f00ca31d43a2874903061da47d3817508aa051463a837f01420914081811f075a416c210812307523e742818e4906b63e0a099c3bf039a091401583af160a0f3c975839304be07d48f78a60811304cc1b683a902ea0efc06e814503ea245429389c102b226c4044824b09ad04ce0ba8183031e07d4099418f877e03740a28211065601ac16e8141123a071407082cd129d04ce1df81750306037408f83ad048a0514205839d162a063c0ca82c926ce038415584571eca443c7248132832b05d40c1811f075a0efc06e837f092e041427083b307720e7458a8ab3085e10a40ca8f93036e0c8c55482d905b62adc42e83a901961bac35b8abb0a5a19a20cac6a109720ea42938ab4831f26fc4de832f138a1a8425c83a90a4e27020c1c17506fe04140c183be830f26ec8b989bc8307053c12280af08c60d8c1bf8145001e097c0c183ad0a1a042411c88330dd6142c0918ba30359060e12f80af08c6114c1bf814508160d9406e816102461f541be86b515510586194877502c105d61bf810502ea02bc1b1837f048a051420583bf02f618641d890d505ba0d9422981c514363d1c4f9417b801e47020bad30902f20ea40ba91c082f3185c306825f072505de582866c82eb0eb412283bf21aa1b1c16e8527038a075425d415784be053e3048392829b097c10f83928013002420d414580120e7a09fc00906f504e6004829082630024147412f80120a1a093c009202d043e004825a8203002412340f9801207aa078c00903b1039e00481c881bf073c00780c98c3a183c1f940c38dc20ff428b93a681830da40948344817b003c1f780bb858a0f64193407f801202ec20c824700fe0efc06282e9085a026405e84470f8e3c44089815725fa3ef41a383c105ca011c0418276817b01fc1df80bb0a82106205dc009048e02ec1e0840b001e0e3c174807f077e02f417080c1068e02840ab853d23a602bc10b913707d616cc2a282bb006e030c22a8051076a148476d859c81870efc19e8b0507f20322060c00905d2091c03f83bf01760f0405e842d081604f425680c10036004c08080c301a3009408b40c38012091c05d83c1027a01fc00782e9077e10b41c780bd0182006c256810105c2044c1a982df069602bc0f98363043e0b9a060c009048e12b409e82e10816229c9bb80c124ea0d4c1a6850527c21a34293806b023202bc3da81f31565030600482470182115400788a7095a102c1f585b31dbe11448018431219a097422b823b1fc20a7407080c30a4e19e41e7900304a61602061c00f05c20e3c30682e4818312b409e840b001e31d4284852706ae040400d927504ba1bd205ec40b001e09dc22a8051240a0ed41db869f0f821f1c77487611e2205d41a3813d095a229c9b492b702f608bc78b823f0bad02ee03f83bf05d2003c15b838e813b003c04e407f80fe1064004800f071e091c03dc33500f501fe00480bd0b7a01fc1238099017502f6174807f00120f04249824700723c6c3db80bd015e084408c814b089a16ac19e8771070a0fdc3ed40bd878208041e087f50b56427c19e80090b7a091c01380bb89da0b8204fc603083101fe004824700fe43dc13b82e100fe0276304838e81071bc41198ee3246614d4501407f8012091c03f82e107ae170a03fc00f09ed01f634785b7028901ee30482e080f300ac03d407180a2101c1524055877e0eac71d837e80a710b41d4403f8d8e085c2eb401f84e20026004861300a9006600c83ea8013014c0388009007e007c03c819703fe0e42038c00900aa007c2de8079068201c41c98273073501c602a801f077600cc2a083970f961d34916838e8013007c004838b00a717f402a403f801201fc02a805307060ffc00f803f00e20e3c2d4813125fe0d1c08d8b1b0576007c247838e80e310e4029403f89c201542de8079013601c402a801f007e0e3c30182e0807f00dc0298033003e00fc03e83ef052e03742348e3e80fb00fc02a8053070616a42f4807d0c060d0a03ec03f006e01e404d83ff0236037c03a812303de01f43a8878b01061192029c4e100aa01e404f809b013a02ec3018052817701542de803900e3043c038409f89c2027c1df80550b7a01e401c915104e60d8204fc02b007e01544128e3f076e1d44893876900a615ac1bf811b163611b416e409d89c2) (q (ReplayFast.packedGroup 6 0x444458bd1080e09da008c10101320a14176834708b600447e58f7905c600f445c80ac8023116c142810105da09dc203836512e50036080817d05da12349e0828d05860d1c14f829b21060f040a493b11f960e3a002cbbd10ee25ea001c0010062007c04a800900060444057800504ce03e2002c16f001a0402001c0010062007c04a817d02020374008811b000602bc126848d050a4c4407082cd066d000e08d809502020374019803501f2098c10688152526047436e84270a1611d4091816313421dd43bb875d1ed601e40018005030a016a01ac11b012a040406e812703f200d404d84e70416005478789a10dba0ef49b3810f018e457a01ac11b22c642448cc801501ce415401a8321084e3ee2008c0010062007c04a817d020200cc09f80110ed61d7c897831b084e02bc984811f0a8a04c40a3812b13d60e0408f8263041a2c32008c0950ad604c400880af0a8a00cc0809309084e0e6489740118ad604c4050810101ba00cc093838306361d843e380c7021e0ef40228397002206040854095825e040406e8033024e0e0c04a842724ba00dc02a80af027e044405080db2106031c34e810f077a011442687450eba1ebc3e18735063a05b413f811505ae00cc18981ef01fd045613f803700660d8c073820701ff42f40d540db827e028405781110202037409881470ad604ac3b58ee90ebe1dcc18e925506c60c14177830101ce081c5258f2b1485031e1ae81fe812b04bc04a80330202015409f912f1c761d8409887c706ba0e541de810e812b04bc08080dd0066049c02a813f225e38ec3b081310e9207fc426810e80ab00dc92d9091040e026a025c609070d00c600084b5159e01fa000c00705ba0514000935907e100060a7800705ba00c492e83ad022600c4007800705ba0004213839d162a051402580951f96026437880550d060a2a04ac17b07e1012e018800705ba0514025806582324192025c031077e097c00382dd000205141f881f50422046406e89a108f2119c0bb4031877e001c16e839d162a0514057836f07e20d8c018804b075a045403283ad04be051406e8823049e0eaa032c0af04be1a9c0fd85ab001e05141bf8453047220cc96682048097051458a839d000e0b74057836f07e200c41b18001084e012c032837f077e097c06e80551dca0582032c145081a2c541ce8001018e1372025c111015d00c605783f106c6097c0fd8145081a003c00083a906fa1a8c38e8f93022228aa005c233081a460c04a8f81009a04ec88040078062002c1f8800702f60efc1c98db30f1a1e040f881c5178605e40db853d075200fc1d8400b8096002c1bf404b877e00b40038001084e0374877875b1dd2051404c919902ea1abc1d6400b800e05141df8099031e03fc1d540078002109c0a280af000e0fc41df800b075a045414280dd00061d6c3af80991dd21fe40ba812320ba0dfc0c790710755002e0a2800707e20efc057817d0002109c04c81750246044414280dd00061d8c3ad87911dd2002c1d8936d06fe093423a819a80170efc057800f021a0e4c112837e800f000421380af077e0a14088803103fa071406e80e30006062c3b080070e92016a000c3bf00ca00ac06e804b015e00041f8846301b60b740e2828501c6062c003800b00b63fbc9d940e381ba1e0c3c287610e964ecc0028fd681b702bc23183bf01ba0eac1f88363062e0dfc088802b006e036c2de800f042a05341c9925b0b5a0eb4288816b0eea1ddc3ae878b1ed6079c003800b02da06a206dc11707e1000602580af02660654099804b015e01941d583bf0002083c10383b105ba01641bf84eb075a47e49839091002a132a000c13302ea048c0a2804b015e04441df80dd00ca0eac1ce8b1500020dfc09d813722c60eb428880e3206e036c16e8f1d272a0ec410087ff0ef6059413640db815e05f414280db13724f0414682bf05e9036e06d936681c702bc0a2906513420b749229356800304cc0ba804b015e01941d583bf01c60b5c17188a300023c6416e404b877e01941d5804b07e204cc07fd199075a044c0a2820b01120dfc08c9065241624c416e81f90761012e1df80dd00ca0eac0a2804b01fe0dfc08c8157075a044c0ac8183134211ac23f81779b2e05da0c1c245042e045a0acc157075a044c03283ab0a2203fc1bf811900960efc12280dd141626ac1088d45107e0b720abc065075603fc1bf82452526045e27683b081ff0efc06e856b0256041414980891dd20db41d687730752047c364919f02c5012e1df83ab009600dc92e83ad01120dfc0128158811314442b5812b05a1019608b806502ae0fc407f8089028a04f42568463015e046440a80fa82b307d41d84157877e03740a2840b0266021c0c7817506fe048c0828199121e05641d6905d1dd21dcc0b1885d0752020c1c9812902ad056608f815882af05141d780511242050c20584e107660ee458a84550a424cec1c68923210e14b431c86f5082a112c49382eb125a1fc4327891b0d0e2002032c3bf01ba045c0328157015e0efc06e8117028a102c1f880ff03060d8c09e84ad137a0fac1be80cd10460ebc86d839282af06740ab40658266019448a419d877e037408b8145027a12b45b58119013203ec1f8801501fe496c4d081130759055e1df80dd022e06640ab89148333045c0324157822e) (ReplayFast.packedGroup 6 0xd0a00bc01905da00fc088824506c607cc00b804902be3fb4029806b06120272029c309133d012600b801903e60d8c122803f0222012403589a71a8a0c244fa4049848a26f46a2830914bd00fe06e8004802f0064002836305da005c42c924501ba247200bc019002a0bb40068031007609141b181f3007e033c02480171e561b142e5897f10e602fc224401780320054176800d006200ec024824501ca3c941a98e2b002d0126122800f05da3d1c1be86c500a63c941bc829d04520122029c2ed048a3d1c1a5834d009301244a5824912d5012602482fb12b609244b8404992da253201fc2ed04b2258c36288591e8a08da00ac00d0002005403f802f001e02e401f8019009200c41f3845f01ba0d8c10f85ad04a21e643cd878b1ed6103c0f34049806207341f3403f802a033c007800d00320bb4122820f26b202640bf819700da01d400980cd080e4b7441a8087206e04dc07983eb007e02d41768f1f009202a201fc5b30b6a09140cb800f017e025c78f86bf04da3b6c109401580320bb4086801905da046c86a84a704c2003407681ef00a600fc86b86c5002a02fc43b837d2122020415e403f819e006417680ed00a6046c86a84a704c200340009307007e0642029c0cf1b62129c08d840b00da04f4453806901fa0d4c068403f88ea129c00782ed177a11c4239846110ee0df46cb803f03be477c97c403f807e014c56a8add15be2b6c37f936480a70c3c05989da807f06d40e39364804b0d6405b9003044a3012006c039019e003c00682ff080e4b741e689e502d201c2006c00f001a0d04067800f071e0cd41f78c05083a009414b821511d100960e6802b00320a1403c87850e964042006c0cf066a0064176800d1e3a12fc0ea83091296009402b802b050a4bac19d402580f6033a006c0cf066a0064012800d05c1009601f806b001e033c19a802b00a6009403388e8804b033c19a801905da12fc0ea8309004a0a1452d81fd017900fe067833500320bb486a84bf03aa0c2406e8111133e27c47f6828513ea0d8c1624025a1b60cea00cc0cf00320cd401c80af042e476c012800f00fe01c401f91e90ba216d42d9802b00a641cc43a86091809014e18c83df25d6107201fc00f00e201fc2a9803f0c1202ea01fc00f052e0da41a080a1070a01144774019803200fc05786bb0b6a085c2ea800f019e02e4956935901e900fe00c85b5015e085c92e92ad26fd00660678019015e085c8ed8eef24ba047c3688015007e0f841f192af011604d201fc019015e085c368811f24ba00fc26e93070b6602ac96b80ae807f02bc36885d7015e1b4409a401980a616c40578019007d033605c812900620ce201fc031067201fc86d80b8803316c406780b9042e16cc1f1803f0b92006406680f50132068437d80cf26b2026492c84d1010e075a066c0b907c64cec78b8edb26d603d200cc5c9019e01442d885b307d20f8c04b80bf267611549028521019a3c5c00c829d055247842c6847d013203a201fc0cf0b6216cc1f180e3267645fc2c68099007e037c04b40e3842e038c2eb40f5806218241f340e38d8e02d605f809780620f2a029c053015d022e1f5808b01f5014e067807f0002085c007805301c614dc01281190026482c04c85d10cae025c97780b4812f101c556809707d5038e06780e3080e365c9028baf07d5038e00780b90062436c19c40b980620e2a05ac53702320c240ea89f7016a29f405180aa816b02e405a8a711c6226d2029c0cf042e003c8e883cf07d6014496e80e30a6e046425684af2416026418481d50ba2413c04b81a50ba61b1c05380bf1512014c1e540978a6218dc856917f0d9a025c2ea80f701e9038e06783cf25ba01448e883eb001e038c254933b08aa18dc07f904f1e2e421c2988097053a191427993670caa122207fc2170ba1038e02884b31f7618b4321821322fe15d4196809681c3044c8c740cf815a003c09c40ad8bfa176407c8101015a039c04d8f1d025e07140678217015e08f422c836312923d1c4b740cf81363c6c00140ad8bfa03e40568101024e000c01590db021e054c1e6813120520224097813f0396448c057828501c601e2056c5fd01f20404004801f000600e4386812f07b202b2063c09b0f6e000a056d151021d028e31f9206813f19f40b9409d9366057c4de409587b613a4051407983ee49a202dc0110b5a070201dc00f015e004409083510716435411282ae806b11042db84dc802300440808005015e04b403f401189f2004404e82e080230044080800f04ee01442038005015e083403f86d10862400c21a843d0e0a068c2988150802310c400280af00fe400c008807f000a02bc3688fb9068e003c1c780c321060f02008c22d05c900160808005057600349ac82e0801b04040068001048a0274062400d801a003c20c84fb000a0aec9ac8100801b001415d803b00fe3e2c080843120060bb4006827704f2101c84682890aa60824067400d80fe001415d90a305c2027c1c74007a5ba0c62002c07f02fa0bb400682e106c6001424693c1051a0a5415f82c3068e0a7c14d8629210640640a483c10256116c5284005801a0b841b181fd050a0444080807f05da00141a38007001e0c441c7400782fa0754184821914b5001608d84a7142600141be80c50a523ea4003400d80fe04041768099001a)))) (q (q (ReplayFast.packedGroup 6 0x2c05780090022005404c801f040e005c01d87b707ae12fc36c852b014e009c27480dd003a27740c98fca804f0fd420b83db0d4a13c200bc003003e081c04c8015001602bc0048001004e00bc36c8016805f000c00a809900162f444458407007e00f2013c01f040e005400580af0042004200fc0030132005400580090022458c82f8001004e0fd41ed83c9003e4dca013c0030022417c000802f002a002c004809922c61b6405784e907921504013868301d610b40fd8ac2804f13a40fd8aca802f13a41c084e51339002e001800b01323de408c820b00dd002e0018009048a065c00880170082101c0288047027a04dc00a8099025a009c08c8065103a029c000803107020dcc00540478006010404c8834808300f400a803f8c1e1814219403d8006002401e8388802f005c001403d82520c1a01dcbcf00050026004852900060264096819a80473fcc3a190b68043233420b400b80060044000809909ca002c1e48992801724ec4c5815d02b6266423f89268013000c04c80150012002c00e8041008e00849ac80028043000c00080110a16149c0188007048a065c78f803f07020ad433e8023004216348bf86390df61ca434e83c90bfa1cf41c54023879e08c200ec0030132005400880271e32448c02580af0bfa0e2c27582968017000c00380090a4e142c04c8015048a065c008918324661bc41198fcb00163e0401e921b07aa09ac0f7820b03860b040578023003a0ce420984eb0675008e1e78b0507020004008803109ca2b845798023060a0c0c2d2403188220f6c24980e0803b000c1c280af0de20f5433e8123081a00543db8331020603cc39483eb0dbe1b9c2d38073076e007420884ef07b50076008801d055e00ac06e8060803b004426c874500c5001e0018007025220b420e40098006005401d8099048a065c008801d004e3c6c78c83d7224602bc01f80091f02468c01880490a7a012c2fe838b052e00ac17884de80970a640014049a3d211dc3ca4031809215cc0188ded1e4e08d2024c6391f8208d2018cf291bd900260018099003a3c6401f912307ae1edc01c801500764d14004826b0062075c02780ef036500c6397873121161b9c1924009800609140cb8233045600c4052808d001100fe001822f06e23c4a00ec003002a00ec04c8245032e00fc0208047003a3c7c117826b04d2081c7914047800602643788087080e0332020c0030132013409b9183106a033200ec003013209140cb8f1f056a19f404f872f0d1201040189183246608cc0058013003a09ac8ca80848083000c4e48b6b011d00fe0018245032e0f3c8e88051008e48cc043800909ea00c201dc6270c624d341ee859680630ad478f867d2115007e35286a103b90026001804d026e0242001c003007e040406e803b081200c400f800f01f2049c004804100722d4402588a1015e0e8c0fd81110092026c12a813f06ca0b5c029884326ce01541514053815e00fc08080dd00a600ec00780f90062007c25084090a0a1f5423f80f110221a8c4eb4049807e0104057803900761024018801f212204fc1b282d70092039c26d805e809300ec0078f19009204ba02ac06b1375014e01f803b0dd61bbc0078031003e012c020800323d22044841404b807e00ec018801f024e00245a78002807f00ec01f812f001e012602080af0202072c018801f0006037401c915104e6043c0aa813f008a042a020c031003e047c06380030072139a01fc031003e497402a80da806300c401f8101092a04fc0448131008204bc01d800f01f2049c004810103f205bc18f9159021d010602080f10076032c450803f024e002402e854d236a0dd423b8778807f00ec00780f9096a02bc353804b028a014c01f8049040e015c09884090992016c09f81bb05ae2aba02dc8a1024e002403e40578092012c0a2803b001e03e42d580af024e14449868109021e074c09f4049809202ba029c0e70076003c30980f88097040401780af0076003c07c86a7007e059a024c12f0076003c07c84eb0201010601d800f0c1e03e201fc00f03f603e201dc0ad027100ce20584a108762b5c7f4865b074500961938343070a4d5200cc14325bd005e0038129083900160678017002a4d640028343001e18241b440058032033c00b8005042a4d6400a800f05da0b5c01283ef06c607cc06e82930722102c12e8365030e3fb4554402580320014006800101ba00941e4803304f900960678019002e4d6410a827b21aa00541768121000a037401b800f084e009418b917710ee0f7c36285290312024c02040258032033c00b801505da43540909359004a47ec0254025819e005c00a801905da4354090935904f6003c00681af017e0f1200bc05b0032003c00a80170092083c02980cf001a00041768031007600fc012811103a206bc02b835f069e07dc1b389bc80b700640078015002e01241078053004a0bb400680310076000408880cf248a07440d7805706be0d3c0fb828506ce2a7a02bc00f00ae0a5c15e80c3058d015e0508005001e0c6c3ad8ee9222a016c1c840538032003c00a802505da0034018803b00a607447ad405380320bb442c800f002a005c024803f002a006402b805306bd015e06780990032005400782ed00a60a5c09482d70676101c1b2891a80a70a140fb89b8809300141f782c5044a) (ReplayFast.packedGroup 5 0x6c1fb8011008a0e1400180210926003c01783c30045009e00280270bfa00ba001c0050066000c013804316ba0052021d0db0021000e0cb801d169e47a401c88a1001e148c4608002806701240214025804a105a016c037076100960168bc30f462762001c0330005001e00380248093001c06440478482000a021c00701610106003844e807f43dc001403d800e0d2201dc823000500de0018007018900c62068002805f001c1f94029800e0fc2013c00707dd008600383e6803f001c1f2401d800e0f7a00dc007070d00660038342802f001c10c4015800e0c9a009c00703a9002e00382c48013109c1db8042800f00140018099048a065c0048013002a001c2038051247a20d4043889f09ea002c9558ed91b2e0edc00b814b005200e400c812d00060004057801b0706026404380090f9e13941f5839709221f0426983fd1fe500660018099000e00240098407106a002c0438245032e014427a92ab113e3b6491e87cf0aea3eec1f54017800648f404c8009002d001e00180991e32000c00a8013000e0264122819700120064025836b082e10347e58f790de205bc005804d056a06840c681ef0416169c05782d7243e4afa00cc003002a004c04c800900320e9400e80011e36082c05784d30252007a00ec021003a00441c180270f823c341de83410b564e92013c38326410086001829702520cea00cc0030026001c04c8245032e00241198fcb00323de200fc34500b20cea00ac0030026001c04c8245032e0024208801504ae08cc7e58f7906de0066378800b009a0ad45498f12802b000c04c8009247a005400bc03701a900560018835080e014444f80d71b2e0edc2c6821b058e052c2b480390001004e0018007013209140cb80090816050400c8087056a004c00a80af233237cc10583730b8609b416082cd059e0e0400b8051106a0bcc290862b0c72028c175838d0da5005e0ed82b8802b000c9ac800300260264004801b002a0a5c1af85ab03f604a4083833b106a1634091821b0b89005600a801d040600440b782d7002d0076001800901810056001820301320024008858d043617f41b481072666005200dc009002210cc1b58225082d005e33984cc8027000c91e8013160a0f3c00080990816021c0038245032e08cc1b78017015e020c00480110036025403b81210db233b4010401b800648f400983cf000e09140cb82330132102c04381b91ef2006c0418fcb0032050415a86e30b6e15dc2f98df909fa03647e88f550cf61212009c003000e09140cb836f1ef2004c00485c320a209d42918032802f000c04c820b243500563be84cc80170a7c88b40098006)) (q (ReplayFast.packedGroup 3 0x1ac4cf400d879a0032007c1ef0006006c016804124f607cc00881dd0056497408c83db06d602840448411007e104c1c28045001e1d143b481e10e69006e0fa8002803300940014015806200d2006c00d008d003e0038efa8017184c0014007839a000e0018005006d000e01480270022006c01f8015008a000c010800f005e044c06e802b003a007c0cb88a1078642dc3a287430e923e943ae8fa7004600647e293cb000e00f401d90ef0196109c25c91b50936002a01dc49702c605ac09284c502e205bc06940238036003c017803b0c1e00f200dc00f0006008400881970036022400c8023002a0f340e980468047) (q (ReplayFast.packedGroup 2 0x300401b80010072006c4d98113020a005c1ed836b094e137400a85b709aa0e8a004c00900920fd2004c0310022001c2158c01006e0004004803316c61bac45080cb099215348da84771bd5002600880dd0856300401b800124ba42ec29b83db02060dac04480a108222284065854d001246d200dc9131366) (ReplayFast.packedGroup 1 0x1400580030002182421940018022002c00380370002003c00480130616003429e8413008a0f0c00c40138022003c0058009002600c400380dd0856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34236 : (runProg 6 (evenMask 217) (s34236,get4 s34236 0) p34236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h68 h70 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z5086,Z1110,Z1110⟩,⟨(R u37 Z1974 37),(R Z6618 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2862 56),Z7647,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4144,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u10 Z1319 10),Z5376,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2268 108),(R Z6839 u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3105,Z7757,Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4688,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1511,Z5769,Z1511,Z1511⟩,⟨Z2430,Z7131,Z2430,Z2430⟩,(R u56 Z3266 56)⟩,⟨⟨Z887,(R Z4842 u8 8),Z887,Z887⟩,⟨(R Z1658 u80 80),Z6282,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2650 52),(R Z7374 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨(R u121 Z2106 121),(R Z6736 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2879 56),Z7675,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4320,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),Z5433,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),(R (R Z6861 u68 68) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,Z7786,Z3172,Z3172⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4742 u8 8),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1535,(R Z5986 u68 68),Z1535,Z1535⟩,⟨(R Z2456 u44 44),Z7158,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3302⟩,⟨⟨Z929,Z4906,Z929,Z929⟩,⟨(R Z1761 u102 102),Z6460,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7506,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,Z5209,Z1199,Z1199⟩,⟨Z2160,(R Z6773 u68 68),Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R Z7697 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4444,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1422 91),Z5470,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z7059,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,(R Z7817 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z768,(R Z4772 u8 8),Z768,Z768⟩,⟨(R u27 Z1559 27),(R Z6025 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2553 52),Z7317,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3341⟩,⟨⟨Z985,Z4959,Z985,Z985⟩,⟨Z1825,(R Z6501 u104 104),Z1825,Z1825⟩,⟨(R u56 Z2764 56),Z7528,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3632⟩⟩,⟨⟨⟨Z165,(R Z4044 u8 8),Z165,Z165⟩,⟨Z1241,Z5317,Z1241,Z1241⟩,⟨(R u108 Z2250 108),(R Z6819 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),Z7730,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4560,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1483,Z5611,Z1483,Z1483⟩,⟨Z2382,Z7108,Z2382,Z2382⟩,Z3219⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4801 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1609 16),Z6152,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2593 u116 116),Z7351,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3417⟩,⟨⟨(R u21 Z1047 21),Z5058,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1895 101),Z6546,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2813 56),Z7555,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,Z5093,Z1134,Z1134⟩,⟨(R u101 Z1998 101),(R Z6626 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z7652 u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z334,Z4188,Z334,Z334⟩,⟨Z1329,Z5383,Z1329,Z1329⟩,⟨(R u108 Z2272 108),(R Z6845 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),Z7762,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4708,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1516,Z5780,Z1516,Z1516⟩,⟨Z2434,Z7136,Z2434,Z2434⟩,(R u56 Z3273 56)⟩,⟨⟨Z898,(R Z4852 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6354,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7385,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1173,Z5145,Z1173,Z1173⟩,⟨(R u10 Z2124 10),(R (R Z6740 u68 68) u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2931 121),Z7680,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4332,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),(R Z6872 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3179,Z7794,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z727 16),(R Z4748 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1539,(R Z5994 u68 68),Z1539,Z1539⟩,⟨(R u108 Z2473 108),Z7164,(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z933,Z4912,Z933,Z933⟩,⟨Z1787,(R Z6464 u104 104),Z1787,Z1787⟩,⟨(R u37 Z2703 37),Z7511,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3976 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1208 56),Z5215,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2188,(R Z6778 u68 68),Z2188,Z2188⟩,⟨(R u57 Z2947 57),(R Z7706 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4476,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z5493,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2355 u38 38),Z7066,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3200,Z7840,Z3200,Z3200⟩⟩,⟨⟨(R Z773 u80 80),(R Z4785 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1571 27),Z6107,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z7334,Z2573,Z2573⟩,Z3355⟩,⟨⟨Z1003,Z4972,Z1003,Z1003⟩,⟨(R u52 Z1834 52),Z6514,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2784,Z7533,Z2784,Z2784⟩,Z3639⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4072,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1251 u120 120),Z5327,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2254 108),(R Z6824 u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7735,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4580,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),Z5661,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2395,Z7115,Z2395,Z2395⟩,Z3240⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4811 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1623 16),Z6164,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2604 52),Z7356,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3443⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5066,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z6562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z7566,Z2843,Z2843⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3811,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1138 70),Z5104,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u56 Z2028 56),Z6668,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7658,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R Z348 u69 69),Z4212,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1356 u74 74),Z5402,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2276,(R Z6850 u68 68),Z2276,Z2276⟩,⟨(R u121 Z3142 121),(R Z7770 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4734 u8 8),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1521,(R Z5958 u68 68),Z1521,Z1521⟩,⟨(R u16 Z2439 16),Z7142,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R u56 Z3281 56)⟩,⟨⟨Z908,(R Z4861 u8 8),Z908,Z908⟩,⟨Z1726,(R Z6370 u104 104),Z1726,Z1726⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7390,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3524⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3861,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1183,Z5155,Z1183,Z1183⟩,⟨(R u10 Z2137 10),(R Z6746 u68 68),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2935 121),Z7687,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z469 10),Z4368,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1391 91),Z5454,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),(R Z6877 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3184,(R Z7805 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z733 16),(R Z4753 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1545,(R Z6006 u68 68),Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z7171,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u27 Z954 27),Z4922,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z6476,Z1813,Z1813⟩,⟨(R u101 Z2729 101),Z7517,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1222 u8 8),Z5247,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2197 108),(R Z6797 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2956 57),(R Z7711 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4516,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z5591,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z7085,Z2368,Z2368⟩,⟨Z3204,Z7847,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z778 16),(R Z4789 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1586 91),Z6130,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z7340,Z2585,Z2585⟩,Z3384⟩,⟨⟨Z1026,Z4989,Z1026,Z1026⟩,⟨(R u37 Z1878 37),Z6530,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7538,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4095,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5342,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2260 108),(R Z6829 u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7740,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4616,Z647,Z647⟩,⟨Z1502,Z5710,Z1502,Z1502⟩,⟨Z2411,(R Z7120 u104 104),Z2411,Z2411⟩,Z3257⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4824 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,Z6250,Z1641,Z1641⟩,⟨Z2639,(R Z7362 u104 104),Z2639,Z2639⟩,Z3449⟩,⟨⟨(R u21 Z1096 21),Z5075,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1960 37),Z6578,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2853 u120 120),Z7637,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u85 85),Z5125,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),Z6704,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2875 56),(R Z7664 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u70 Z382 70),Z4292,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u91 Z1378 91),Z5420,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),(R Z6855 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3150 121),(R Z7775 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4738 u8 8),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1528,(R Z5974 u68 68),Z1528,Z1528⟩,⟨Z2449,(R Z7147 u104 104),Z2449,Z2449⟩,Z3293⟩,⟨⟨Z918,(R Z4883 u8 8),Z918,Z918⟩,⟨(R Z1737 u38 38),Z6450,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2662 52),Z7501,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1195 u85 85),Z5177,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2148,(R Z6768 u68 68),Z2148,Z2148⟩,⟨(R u121 Z2939 121),Z7692,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4423,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1398 27),Z5462,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,Z7054,Z2341,Z2341⟩,⟨Z3192,(R Z7810 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z763,(R Z4758 u8 8),Z763,Z763⟩,⟨Z1550,(R Z6018 u68 68),Z1550,Z1550⟩,⟨(R u121 Z2532 121),Z7311,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3323⟩,⟨⟨(R u91 Z971 91),Z4953,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,Z6492,Z1819,Z1819⟩,⟨(R u101 Z2740 101),Z7522,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩⟩,⟨⟨⟨Z149,(R Z4012 u8 8),Z149,Z149⟩,⟨Z1233,Z5312,Z1233,Z1233⟩,⟨(R u108 Z2205 108),(R Z6803 u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2976 121),Z7722,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4544,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1461 21),Z5601,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2377 u102 102),Z7090,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3208⟩,⟨⟨(R u16 Z787 16),(R Z4796 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1596 91),Z6148,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2589 u116 116),Z7344,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3390⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5003,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u37 Z1883 37),(R Z6537 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,(R Z7544 u104 104),Z2806,Z2806⟩,Z3668⟩⟩,⟨⟨⟨Z300,Z4120,Z300,Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5363,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2264 108),(R Z6834 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3090 108),(R Z7746 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z665 u69 69),Z4668,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1506,Z5737,Z1506,Z1506⟩,⟨Z2420,Z7126,Z2420,Z2420⟩,Z3262⟩,⟨⟨(R u65 Z872 65),(R Z4832 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1653 u80 80),(R Z6264 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2645 u116 116),Z7368,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3472⟩,⟨⟨(R u21 Z1102 21),Z5079,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1970 37),(R Z6606 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u120 120),Z7642,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,Z5089,Z1113,Z1113⟩,⟨(R u101 Z1995 101),(R Z6620 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2863 56),Z7649,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z326 u5 5),Z4148,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u10 Z1321 10),Z5377,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2269 108),(R (R Z6840 u68 68) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),Z7758,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨Z1512,Z5771,Z1512,Z1512⟩,⟨Z2431,Z7132,Z2431,Z2431⟩,(R u56 Z3269 56)⟩,⟨⟨Z892,(R Z4843 u8 8),Z892,Z892⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6284,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2651 52),(R Z7375 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1160 21),Z5139,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2109 121),(R Z6737 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),Z7676,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4323,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1383 91),Z5436,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R (R Z6862 u68 68) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,Z7788,Z3173,Z3173⟩⟩,⟨⟨Z724,(R Z4743 u8 8),Z724,Z724⟩,⟨Z1536,(R Z5987 u68 68),Z1536,Z1536⟩,⟨(R u108 Z2462 108),Z7160,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3303⟩,⟨⟨Z930,Z4908,Z930,Z930⟩,⟨(R Z1763 u102 102),(R Z6461 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2667 52),Z7507,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1200 u85 85),Z5210,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2168 u74 74),(R Z6774 u68 68),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2944 121),Z7699,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4464,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1423 91),Z5479,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2352,(R Z7060 u104 104),Z2352,Z2352⟩,⟨Z3197,Z7834,Z3197,Z3197⟩⟩,⟨⟨Z770,(R Z4773 u8 8),Z770,Z770⟩,⟨(R u27 Z1560 27),(R Z6027 u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2554 52),Z7318,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3351⟩,⟨⟨Z989,Z4960,Z989,Z989⟩,⟨(R u52 Z1828 52),(R Z6502 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 Z2766 56),Z7529,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3633⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4048 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1244,Z5320,Z1244,Z1244⟩,⟨(R u108 Z2251 108),(R Z6820 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),Z7731,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4564,Z618,Z618⟩,⟨(R Z1494 u85 85),Z5612,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z7109,Z2388,Z2388⟩,Z3233⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4802 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1620 16),Z6158,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2594,Z7352,Z2594,Z2594⟩,Z3418⟩,⟨⟨(R u21 Z1053 21),Z5059,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1896 101),Z6550,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2815 56),Z7556,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1135 70),Z5095,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1999 101),(R Z6628 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2867 56),Z7654,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z335,Z4196,Z335,Z335⟩,⟨Z1344,Z5388,Z1344,Z1344⟩,⟨(R u108 Z2273 108),(R Z6846 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3136 121),Z7766,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4724,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1517,Z5851,Z1517,Z1517⟩,⟨Z2435,(R Z7137 u104 104),Z2435,Z2435⟩,(R u56 Z3275 56)⟩,⟨⟨Z904,(R Z4853 u8 8),Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6362,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2655 52),Z7386,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3858,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1180,Z5146,Z1180,Z1180⟩,⟨(R u10 Z2126 10),(R Z6742 u68 68),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2932 121),Z7681,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4344,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1388 91),Z5444,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R Z6873 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3180,Z7795,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z728 16),(R Z4749 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1540,(R Z5996 u68 68),Z1540,Z1540⟩,⟨(R (R Z2485 u80 80) u104 104),Z7165,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3313⟩,⟨⟨Z934,Z4914,Z934,Z934⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7513,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3984 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1210 56),Z5220,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2191 u44 44),(R Z6794 u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2950 57),(R Z7707 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4488,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5497,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z7067,Z2358,Z2358⟩,⟨Z3201,Z7841,Z3201,Z3201⟩⟩,⟨⟨(R Z774 u80 80),(R Z4786 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1580 91),Z6114,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R Z7335 u104 104),Z2574,Z2574⟩,Z3357⟩,⟨⟨(R u52 Z1005 52),Z4979,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1837 52),Z6522,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2788,Z7534,Z2788,Z2788⟩,Z3641⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4076,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1252 u120 120),Z5328,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2256 108),(R Z6826 u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7736,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4584,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),Z5666,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z7116,Z2401,Z2401⟩,Z3245⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4813 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z6238,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2606,Z7359,Z2606,Z2606⟩,Z3445⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5067,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6564,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2845,Z7633,Z2845,Z2845⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5116,Z1139,Z1139⟩,⟨(R (R Z2033 u8 8) u38 38),Z6678,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7659,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R Z349 u69 69),Z4216,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1357 u74 74),Z5403,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2278 37),(R Z6851 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),(R Z7771 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4735 u8 8),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1524,(R Z5960 u68 68),Z1524,Z1524⟩,⟨Z2443,Z7143,Z2443,Z2443⟩,(R u56 Z3282 56)⟩,⟨⟨Z909,(R Z4862 u8 8),Z909,Z909⟩,⟨(R Z1733 u38 38),(R Z6371 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7391,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3525⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3864,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1184,Z5158,Z1184,Z1184⟩,⟨(R Z2138 u44 44),(R Z6747 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2936 121),Z7688,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4384,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1392 91),Z5455,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,(R Z6881 u68 68),Z2325,Z2325⟩,⟨Z3186,(R Z7806 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z734 16),(R Z4755 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1546,(R Z6008 u68 68),Z1546,Z1546⟩,⟨(R u121 Z2519 121),Z7308,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3317⟩,⟨⟨(R u91 Z964 91),Z4937,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z6482,Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z7519,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4003 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z5257,Z1229,Z1229⟩,⟨(R u108 Z2198 108),(R (R Z6798 u68 68) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2973 121),Z7718,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4520,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5596,Z1446,Z1446⟩,⟨Z2371,Z7086,Z2371,Z2371⟩,⟨Z3205,Z7848,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z780 16),(R Z4790 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1590 91),(R Z6138 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,Z7341,Z2586,Z2586⟩,Z3385⟩,⟨⟨(R Z1036 u68 68),Z4991,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1879 37),Z6532,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7540 u104 104),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z4096,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5352,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2261 108),(R Z6830 u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7742 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z648,Z4620,Z648,Z648⟩,⟨Z1503,Z5711,Z1503,Z1503⟩,⟨Z2412,Z7122,Z2412,Z2412⟩,Z3258⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4826 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1643,Z6254,Z1643,Z1643⟩,⟨(R Z2641 u116 116),Z7364,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3469⟩,⟨⟨(R u21 Z1097 21),Z5076,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1961 37),Z6582,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2854 u120 120),Z7638,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6706,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R Z7665 u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z4296,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨(R u91 Z1379 91),Z5429,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),(R (R Z6857 u68 68) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,Z7782,Z3155,Z3155⟩⟩,⟨⟨(R u70 Z706 70),(R Z4739 u8 8),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1529,(R Z5982 u68 68),Z1529,Z1529⟩,⟨(R u16 Z2450 16),(R Z7149 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3294⟩,⟨⟨Z922,(R Z4888 u8 8),Z922,Z922⟩,⟨Z1752,Z6452,Z1752,Z1752⟩,⟨(R u52 Z2663 52),Z7502,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u85 85),Z5191,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2154 108),(R Z6769 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2940 121),Z7694,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4424,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1399 27),Z5463,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2342,Z7056,Z2342,Z2342⟩,⟨Z3193,(R Z7811 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z764,(R Z4762 u8 8),Z764,Z764⟩,⟨Z1551,(R Z6020 u68 68),Z1551,Z1551⟩,⟨Z2537,(R Z7312 u104 104),Z2537,Z2537⟩,Z3325⟩,⟨⟨(R u91 Z977 91),Z4954,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 Z1821 52),Z6494,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2748 u85 85),(R Z7523 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4024 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1235,Z5314,Z1235,Z1235⟩,⟨Z2207,(R Z6804 u68 68),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7724,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨(R u21 Z1467 21),Z5605,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2379 u102 102),Z7092,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3209⟩,⟨⟨(R u16 Z789 16),(R Z4797 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1597 91),Z6149,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u116 116),(R Z7345 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3412⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5010,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u37 Z1885 37),(R Z6538 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2808 56),(R Z7545 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3670⟩⟩,⟨⟨⟨Z320,Z4124,Z320,Z320⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2265 108),(R Z6836 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3094 108),(R Z7747 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4672,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1507,Z5750,Z1507,Z1507⟩,⟨Z2424,Z7127,Z2424,Z2424⟩,Z3263⟩,⟨⟨(R Z878 u85 85),(R Z4835 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u80 80),Z6270,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2646,Z7369,Z2646,Z2646⟩,Z3475⟩,⟨⟨(R u21 Z1104 21),Z5081,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1971 37),(R Z6608 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,Z7643,Z2858,Z2858⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,Z5091,Z1132,Z1132⟩,⟨(R u101 Z1996 101),(R Z6622 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7650,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z331,Z4152,Z331,Z331⟩,⟨(R u10 Z1324 10),Z5379,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2270 108),(R Z6842 u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3116 57),Z7760,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4700,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1513,Z5774,Z1513,Z1513⟩,⟨Z2432,Z7134,Z2432,Z2432⟩,Z3271⟩,⟨⟨Z894,(R Z4847 u8 8),Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6286,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7376 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1162 21),Z5141,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2112,(R Z6738 u68 68),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z7677,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4324,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z5437,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R Z6869 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,Z7789,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z725 16),(R Z4744 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1537,(R Z5988 u68 68),Z1537,Z1537⟩,⟨Z2464,Z7161,Z2464,Z2464⟩,Z3306⟩,⟨⟨Z931,Z4909,Z931,Z931⟩,⟨(R Z1764 u102 102),(R Z6462 u104 104),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u52 Z2671 52),Z7509,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z2170,(R Z6776 u68 68),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7702,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4468,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),Z5481,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),Z7062,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3198,Z7835,Z3198,Z3198⟩⟩,⟨⟨(R Z771 u80 80),(R Z4777 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1564 27),Z6105,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2557 52),Z7332,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3352⟩,⟨⟨Z1001,Z4964,Z1001,Z1001⟩,⟨(R u52 Z1830 52),(R Z6503 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2768 56),Z7530,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3635⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4052,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1249 u120 120),Z5321,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2252 108),(R (R Z6821 u68 68) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),Z7732,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z634,Z4568,Z634,Z634⟩,⟨(R Z1495 u85 85),Z5636,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,(R Z7110 u104 104),Z2389,Z2389⟩,Z3234⟩,⟨⟨(R u16 Z800 16),(R Z4803 u8 8),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1621,Z6160,Z1621,Z1621⟩,⟨(R u52 Z2597 52),Z7353,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3420⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5061,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z6552,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2821,Z7558,Z2821,Z2821⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1136,Z5096,Z1136,Z1136⟩,⟨(R u101 Z2000 101),Z6654,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2868 56),Z7655,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z346,Z4204,Z346,Z346⟩,⟨(R Z1354 u74 74),Z5391,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2274 108),(R Z6847 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3137 121),Z7767,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4728,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1518,Z5854,Z1518,Z1518⟩,⟨Z2437,Z7139,Z2437,Z2437⟩,(R u56 Z3278 56)⟩,⟨⟨Z906,(R Z4857 u8 8),Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6366,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2656 52),Z7387,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u10 Z2135 10),(R Z6743 u68 68),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2933 121),Z7685,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z463 10),Z4360,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1389 91),Z5447,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),(R Z6875 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,Z7796,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z729 16),(R Z4750 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1541,(R (R Z5998 u68 68) u104 104),Z1541,Z1541⟩,⟨Z2488,Z7166,Z2488,Z2488⟩,(R Z3314 u120 120)⟩,⟨⟨Z935,Z4915,Z935,Z935⟩,⟨Z1801,Z6472,Z1801,Z1801⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7514 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3988 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1214 56),Z5221,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2193 u44 44),(R Z6795 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),(R Z7709 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4504,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z5571,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2362,Z7083,Z2362,Z2362⟩,⟨Z3202,Z7842,Z3202,Z3202⟩⟩,⟨⟨(R Z775 u80 80),(R Z4787 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1584 91),Z6122,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2577,Z7337,Z2577,Z2577⟩,Z3359⟩,⟨⟨(R u52 Z1008 52),Z4980,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z1846 108),Z6524,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2797,Z7536,Z2797,Z2797⟩,Z3642⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4080,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1253 u120 120),Z5334,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2257 108),(R Z6827 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7738,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4588,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1500,Z5667,Z1500,Z1500⟩,⟨Z2404,Z7117,Z2404,Z2404⟩,Z3246⟩,⟨⟨Z830,(R Z4814 u8 8),Z830,Z830⟩,⟨(R u16 Z1626 16),Z6246,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2632,Z7360,Z2632,Z2632⟩,Z3446⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5071,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1958,(R Z6570 u104 104),Z1958,Z1958⟩,⟨Z2847,Z7634,Z2847,Z2847⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1140 70),Z5117,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u57 Z2067 57),Z6682,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2873 56),(R Z7661 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z350 u69 69),Z4256,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1358 u74 74),Z5405,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2281 37),(R Z6853 u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),(R Z7773 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4736 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1526,(R Z5966 u68 68),Z1526,Z1526⟩,⟨(R u16 Z2444 16),Z7144,(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R u56 Z3284 56)⟩,⟨⟨Z913,(R Z4863 u8 8),Z913,Z913⟩,⟨(R Z1734 u38 38),(R Z6372 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7395,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨(R u108 Z2144 108),(R Z6765 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2937 121),(R Z7689 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4412,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1393 91),Z5457,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,(R Z6882 u68 68),Z2329,Z2329⟩,⟨Z3187,(R Z7807 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z739,(R Z4756 u8 8),Z739,Z739⟩,⟨Z1547,(R Z6010 u68 68),Z1547,Z1547⟩,⟨(R u121 Z2525 121),Z7309,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3319⟩,⟨⟨(R u91 Z967 91),Z4942,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z6484,Z1817,Z1817⟩,⟨(R u101 Z2734 101),Z7520,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1230,Z5261,Z1230,Z1230⟩,⟨(R u108 Z2201 108),(R Z6800 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2974 121),Z7720,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4528,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨Z2374,(R Z7087 u104 104),Z2374,Z2374⟩,⟨Z3206,Z7852,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z783 16),(R Z4792 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1591 91),(R Z6140 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,Z7342,Z2587,Z2587⟩,Z3386⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z4995,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u37 Z1880 37),Z6534,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2804 u102 102),(R Z7541 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z4115,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5353,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6831 u68 68) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7743 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z654,Z4652,Z654,Z654⟩,⟨Z1504,Z5735,Z1504,Z1504⟩,⟨Z2416,Z7123,Z2416,Z2416⟩,Z3259⟩,⟨⟨(R u65 Z859 65),(R Z4827 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1647,Z6258,Z1647,Z1647⟩,⟨(R Z2642 u116 116),Z7365,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3470⟩,⟨⟨(R u21 Z1099 21),Z5077,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1962 37),Z6590,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2855 u120 120),Z7640,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1151 21),Z5131,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2100 121),(R Z6732 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R Z7666 u104 104),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z406,Z4304,Z406,Z406⟩,⟨(R u91 Z1380 91),Z5431,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2294 37),(R (R Z6858 u68 68) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3158,Z7784,Z3158,Z3158⟩⟩,⟨⟨Z707,(R Z4740 u8 8),Z707,Z707⟩,⟨Z1530,(R Z5984 u68 68),Z1530,Z1530⟩,⟨(R u16 Z2451 16),(R Z7150 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3296⟩,⟨⟨Z925,(R Z4892 u8 8),Z925,Z925⟩,⟨(R Z1759 u102 102),Z6454,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7503,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R Z1197 u85 85),Z5196,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2155 108),(R Z6770 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2941 121),Z7695,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4428,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1404 27),Z5467,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z7057,Z2345,Z2345⟩,⟨Z3194,(R Z7815 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z765,(R Z4768 u8 8),Z765,Z765⟩,⟨Z1552,(R Z6022 u68 68),Z1552,Z1552⟩,⟨Z2541,Z7314,Z2541,Z2541⟩,Z3326⟩,⟨⟨(R u91 Z980 91),Z4955,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z6498,Z1822,Z1822⟩,⟨Z2753,Z7525,Z2753,Z2753⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4032 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1238,Z5315,Z1238,Z1238⟩,⟨Z2214,(R Z6805 u68 68),Z2214,Z2214⟩,⟨(R u121 Z2978 121),Z7725,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4552,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1470,Z5606,Z1470,Z1470⟩,⟨(R Z2380 u102 102),Z7093,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3210⟩,⟨⟨(R u16 Z793 16),(R Z4799 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1598 91),Z6150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u116 116),Z7348,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3413⟩,⟨⟨(R u21 Z1043 21),Z5040,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6539 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2810 56),Z7552,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4136,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5373,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6837 u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3097 108),Z7754,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4676,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1509,Z5751,Z1509,Z1509⟩,⟨Z2427,Z7128,Z2427,Z2427⟩,Z3264⟩,⟨⟨Z883,(R Z4836 u8 8),Z883,Z883⟩,⟨(R Z1656 u80 80),Z6272,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z7371 u104 104),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3488⟩,⟨⟨Z1106,Z5082,Z1106,Z1106⟩,⟨(R u37 Z1972 37),(R Z6610 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z7644 u104 104),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1133 70),Z5092,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u101 Z1997 101),(R Z6624 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7651,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z332,Z4184,Z332,Z332⟩,⟨(R u10 Z1326 10),Z5380,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨(R u108 Z2271 108),(R Z6843 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),Z7761,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4704,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1515,Z5776,Z1515,Z1515⟩,⟨Z2433,Z7135,Z2433,Z2433⟩,(R u56 Z3272 56)⟩,⟨⟨Z896,(R Z4849 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6288,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7383,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3496⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1164 21),Z5142,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2117,(R Z6739 u68 68),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z7679,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R Z6871 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3178,Z7790,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z726 16),(R Z4745 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1538,(R Z5990 u68 68),Z1538,Z1538⟩,⟨(R u108 Z2467 108),Z7162,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z932,Z4910,Z932,Z932⟩,⟨Z1765,(R Z6463 u104 104),Z1765,Z1765⟩,⟨Z2700,Z7510,Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3975 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1205 56),Z5214,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2181,(R Z6777 u68 68),Z2181,Z2181⟩,⟨Z2946,Z7704,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z531 27),Z4472,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),Z5487,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),Z7065,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3199,Z7836,Z3199,Z3199⟩⟩,⟨⟨(R Z772 u80 80),(R Z4784 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1565 27),Z6106,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,Z7333,Z2560,Z2560⟩,Z3353⟩,⟨⟨(R u52 Z1002 52),Z4970,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1831,(R Z6504 u104 104),Z1831,Z1831⟩,⟨(R Z2778 u38 38),(R Z7531 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4064,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1250 u120 120),Z5322,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2253 108),(R Z6823 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4572,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1496,Z5656,Z1496,Z1496⟩,⟨Z2392,Z7112,Z2392,Z2392⟩,Z3239⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4810 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1622 16),Z6162,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2600 52),(R Z7354 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3441⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5062,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z6558,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2832,Z7565,Z2832,Z2832⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3810,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1137 70),Z5100,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u56 Z2019 56),Z6666,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7657,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R Z347 u69 69),Z4208,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1355,Z5401,Z1355,Z1355⟩,⟨(R u108 Z2275 108),(R (R Z6848 u68 68) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3138 121),Z7768,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,(R Z4733 u8 8),Z681,Z681⟩,⟨Z1519,Z5872,Z1519,Z1519⟩,⟨Z2438,Z7140,Z2438,Z2438⟩,(R u56 Z3279 56)⟩,⟨⟨Z907,(R Z4858 u8 8),Z907,Z907⟩,⟨Z1712,(R Z6369 u104 104),Z1712,Z1712⟩,⟨(R u52 Z2657 52),Z7389,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,Z5151,Z1182,Z1182⟩,⟨(R u10 Z2136 10),(R Z6745 u68 68),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2934 121),Z7686,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z465 10),Z4364,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1390 91),Z5452,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R Z6876 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3182,(R Z7803 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z732 16),(R Z4752 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1542,(R (R Z6000 u68 68) u104 104),Z1542,Z1542⟩,⟨(R u57 Z2503 57),Z7170,(R u57 Z2503 57),(R u57 Z2503 57)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z941 27),Z4918,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,Z6474,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7516,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3996 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1219 56),Z5236,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2195 u44 44),(R Z6796 u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7710 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4508,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z5587,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2365,Z7084,Z2365,Z2365⟩,⟨Z3203,Z7846,Z3203,Z3203⟩⟩,⟨⟨Z776,(R Z4788 u8 8),Z776,Z776⟩,⟨(R u91 Z1585 91),Z6126,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,Z7338,Z2584,Z2584⟩,Z3382⟩,⟨⟨Z1016,Z4981,Z1016,Z1016⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6526,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7537,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u70 (R Z294 u69 69) 70),Z4084,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5341,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2258 108),(R Z6828 u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7739,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,Z4596,Z645,Z645⟩,⟨Z1501,Z5691,Z1501,Z1501⟩,⟨Z2406,Z7119,Z2406,Z2406⟩,Z3251⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4815 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1628,Z6248,Z1628,Z1628⟩,⟨Z2636,Z7361,Z2636,Z2636⟩,Z3447⟩,⟨⟨Z1095,Z5072,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R Z6572 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,(R Z7635 u104 104),Z2850,Z2850⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1141 70),Z5120,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2086,Z6702,Z2086,Z2086⟩,⟨(R u56 Z2874 56),(R Z7662 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z352 u69 69),Z4276,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1377 27),Z5409,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),(R Z6854 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),(R Z7774 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4737 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1527,(R Z5968 u68 68),Z1527,Z1527⟩,⟨(R u16 Z2445 16),(R Z7146 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3291⟩,⟨⟨Z916,(R Z4865 u8 8),Z916,Z916⟩,⟨(R Z1735 u38 38),Z6380,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2661 52),Z7396,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1194,Z5175,Z1194,Z1194⟩,⟨(R u108 Z2145 108),(R Z6767 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2938 121),Z7691,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4416,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1395 27),Z5461,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2335,(R Z6883 u68 68),Z2335,Z2335⟩,⟨Z3188,(R Z7809 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z761,(R Z4757 u8 8),Z761,Z761⟩,⟨Z1548,(R Z6012 u68 68),Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z7310,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3321⟩,⟨⟨(R u91 Z970 91),Z4952,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z6490,Z1818,Z1818⟩,⟨(R u101 Z2738 101),Z7521,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4008 u8 8),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1232,Z5297,Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R Z6801 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2975 121),Z7721,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4536,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1455 21),Z5600,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2376 u102 102),Z7089,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3207⟩,⟨⟨(R u16 Z784 16),(R Z4793 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1592 91),Z6146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u116 116),Z7343,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3388⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z5000,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1882 37),Z6536,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7543 u104 104),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4116,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5357,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),(R Z6833 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3075 u44 44),(R Z7745 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z660,Z4664,Z660,Z660⟩,⟨Z1505,Z5736,Z1505,Z1505⟩,⟨Z2418,Z7125,Z2418,Z2418⟩,Z3260⟩,⟨⟨(R u65 Z866 65),(R Z4831 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,(R Z6262 u104 104),Z1650,Z1650⟩,⟨(R Z2644 u116 116),Z7367,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3471⟩,⟨⟨(R u21 Z1100 21),Z5078,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1969 37),Z6594,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u120 120),Z7641,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1152 21),Z5136,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2102 121),(R Z6734 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7673,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4308,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1381 91),Z5432,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),(R (R Z6860 u68 68) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3166,Z7785,Z3166,Z3166⟩⟩,⟨⟨(R u70 Z717 70),(R Z4741 u8 8),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1534,(R Z5985 u68 68),Z1534,Z1534⟩,⟨(R u16 Z2455 16),(R Z7151 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3297⟩,⟨⟨Z927,Z4905,Z927,Z927⟩,⟨(R Z1760 u102 102),Z6458,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7504 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u85 85),Z5208,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z6771 u68 68) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2942 121),Z7696,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4432,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1421 91),Z5468,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z7058,Z2348,Z2348⟩,⟨Z3195,(R Z7816 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z766,(R Z4770 u8 8),Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z6024 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,Z7315,Z2547,Z2547⟩,Z3339⟩,⟨⟨(R u91 Z982 91),Z4957,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1824 52),Z6500,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 Z2755 56),Z7526,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4040 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1239,Z5316,Z1239,Z1239⟩,⟨Z2222,(R Z6818 u68 68),Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z7726,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4556,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1476,Z5607,Z1476,Z1476⟩,⟨(R Z2381 u102 102),Z7107,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3211⟩,⟨⟨(R u16 Z796 16),(R Z4800 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1606,Z6151,Z1606,Z1606⟩,⟨Z2592,Z7350,Z2592,Z2592⟩,Z3415⟩,⟨⟨(R u21 Z1044 21),Z5041,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1894 101),(R Z6540 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2811 56),Z7554,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4140,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z5375,Z1307,Z1307⟩,⟨(R u108 Z2267 108),(R Z6838 u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3100 u116 116),Z7756,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4684,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1510,Z5752,Z1510,Z1510⟩,⟨Z2429,(R Z7129 u104 104),Z2429,Z2429⟩,Z3265⟩,⟨⟨Z885,(R Z4838 u8 8),Z885,Z885⟩,⟨(R Z1657 u80 80),Z6274,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2649 52),(R Z7372 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3489⟩,⟨⟨Z1108,Z5085,Z1108,Z1108⟩,⟨(R u37 Z1973 37),(R Z6612 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2861 56),Z7646,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34236 ok34236)
