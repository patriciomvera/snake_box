import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s42641 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 10625756967207516225560) (lf 1144030866671910996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592315) (lf 1135039060378615872) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012120989734) (lf 8781587002582412951560) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 147336437276682) (lf 3391859) (lf 147336437276682) (lf 147336437276682)) (node (lf 828759099802173576) (lf 1026915282704957484) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 954875284410613892) (lf 936847138179645452) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16174948529) (lf 7231844330904412749838) (lf 16174948529) (lf 16174948529))) (node (node (lf 5704687641) (lf 131951596429336) (lf 5704687641) (lf 5704687641)) (node (lf 132503030849705) (lf 6862945485923151052828) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412361) (lf 10737836064) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372081034554964132026) (lf 8117360113933724549152) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51129237069837) (lf 1035935128222482476) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 9297996775047603634216) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 16577593424) (lf 14698569883) (lf 14698569883)) (node (lf 3195157) (lf 130855172161606) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 131956831969382) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 98418102820912) (lf 17114325179) (lf 17114325179)) (node (lf 131956832239784) (lf 7305604284502109274124) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 81605370723245044522893318) (lf 3375485) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288702989) (lf 131954281414720) (lf 3288702989) (lf 3288702989)) (node (lf 44535120453701) (lf 882803942785318926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 8781496933888400261134) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827363070096) (lf 9371720694350722990108) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6107619411) (lf 12013928496) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141422) (lf 8781541979780278698016) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845873339) (lf 6862999537914772619308) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218709) (lf 7305541231908302716936) (lf 139103322218709) (lf 139103322218709)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (node (lf 3557138467) (lf 1134990678645768216) (lf 3557138467) (lf 3557138467)) (node (lf 106115691421857) (lf 882780301741817864) (lf 106115691421857) (lf 106115691421857)) (node (lf 200118230614060) (lf 8117360102938608271372) (lf 200118230614060) (lf 200118230614060))) (node (node (lf 114908697059465) (lf 107212853870620) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049777679) (lf 1035951069262037088) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679555) (lf 1112492472388780058) (lf 1679555) (lf 1679555)) (node (lf 16980549813) (lf 6936696432321592819738) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 1008913529518686238) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098981675520925874) (lf 9298113862040845713436) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12544308438262509879364) (lf 891820490371940420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139654890127584) (lf 8117504237917893689392) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 86440483642843358226989070) (lf 954870335869190202) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 9298023798844391161900) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101305041) (lf 7231817306008113594376) (lf 15101305041) (lf 15101305041)) (lf 3244337))) (node (node (node (lf 84122371432583) (lf 3457383) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503515811) (lf 1026907586123563038) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 9127780360) (lf 565315) (lf 565315)) (node (lf 140203773452463) (lf 8781541968785162420236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638247921714299016) (lf 16107307019) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16040452239) (lf 6346436649659320827928) (lf 16040452239) (lf 16040452239)) (node (lf 990906280989720716) (lf 846764694902824992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523849851) (lf 7674728324857902694426) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008776339) (lf 131952670171176) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 7084324435803647606824) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 990900781685899334) (lf 14430150809) (lf 14430150809)) (node (lf 3260681) (lf 130854501072956) (lf 3260681) (lf 3260681))) (node (node (lf 855771350710796430) (lf 1135014321366990912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 8412526041208705155118) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 8117360100739585015816) (lf 15772475619) (lf 15772475619)) (lf 3277117)))) (node (node (node (node (lf 155659) (lf 3408201) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 1135024766928781398) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 16107110472) (lf 4228341807) (lf 4228341807)) (node (lf 16040911047) (lf 5903597691702104670220) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772115117) (lf 864786795630952494) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 1112510063635562508) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 87970459942926) (lf 811091) (lf 811091))) (node (node (lf 1243039680132481042) (lf 1144021517937393688) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 97318390276241) (lf 8412471988117571960860) (lf 97318390276241) (lf 97318390276241)) (node (lf 184724396580942) (lf 1071955128343183392) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389566525) (lf 7305757417884556427296) (lf 8389566525) (lf 8389566525))) (node (node (lf 6241394717) (lf 107213927415852) (lf 6241394717) (lf 6241394717)) (node (lf 12953526441) (lf 9298023796645367906344) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057755) (lf 14765416540) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 130856648556636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 138554572824700) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 806222407751811080) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227))) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009357) (lf 123154966773832) (lf 4094009357) (lf 4094009357)) (node (lf 1477224663142154308) (lf 936847138313863182) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 131954482839580) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 810733699665920028) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 882808893070671932) (lf 14698586323) (lf 14698586323)) (node (lf 17114816703) (lf 8781641058972081029152) (lf 17114816703) (lf 17114816703))) (node (node (lf 121508719763613) (lf 954870335466537012) (lf 121508719763613) (lf 121508719763613)) (node (lf 16845856923) (lf 8412526040109193527340) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811344076) (lf 8781280757807751200776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3244321))) (node (node (node (lf 10134610055) (lf 3293533) (lf 10134610055) (lf 10134610055)) (node (lf 6778429481) (lf 810733704497758236) (lf 6778429481) (lf 6778429481)) (node (lf 12953575585) (lf 891787500996575240) (lf 12953575585) (lf 12953575585)) (node (lf 1957999) (lf 7305757406889440149516) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 107213927612460) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819243183) (lf 1135032460087623780) (lf 12819243183) (lf 12819243183)) (node (lf 1794255) (lf 1112497969947000858) (lf 1794255) (lf 1794255)) (node (lf 1135041811574325428) (lf 7231916395095520575514) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 828750302635278472) (lf 107212987891742) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 9298185919634883772444) (lf 516153) (lf 516153)) (node (lf 14832804037) (lf 936856486645727300) (lf 14832804037) (lf 14832804037)) (node (lf 138554573062336) (lf 8781641067768174051376) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 88521357615255) (lf 107214866939962) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 8265096202707324796972) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 8781343808202534502408) (lf 123709890896033) (lf 123709890896033)) (lf 3359031))) (node (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 837761899331797032) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 806222408020246540) (lf 1614019) (lf 1614019)) (node (lf 9372026984762365821102) (lf 120955675049996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1204243) (lf 138551552508028) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 6641602569237720039448) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 1112496870838009888) (lf 5436465167) (lf 5436465167)) (node (lf 8523833435) (lf 8117459189826991996954) (lf 8523833435) (lf 8523833435))) (node (node (lf 981886983952629915) (lf 1135014319756378152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023591) (lf 6862999535715749363752) (lf 2023591) (lf 2023591)) (node (lf 123159665344664) (lf 13289021510) (lf 123159665344664) (lf 123159665344664)) (node (lf 3195149) (lf 8781541999571487998020) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793629) (lf 125357412614216) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 1135002771931463726) (lf 139101174472885) (lf 139101174472885)) (node (lf 827491) (lf 7305757404690416893960) (lf 827491) (lf 827491)) (lf 3408193)))) (node (node (node (node (lf 9518817198302440800262) (lf 3539273) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 106113677910161) (lf 123158389522528) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341871) (lf 1080989269122383956) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 7674485122781442850828) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344107682) (lf 1026919680751468596) (lf 128655344107682) (lf 128655344107682)) (node (lf 98530627489893313900199942) (lf 1071955127001006092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 1677910035) (lf 878297595318222876) (lf 1677910035) (lf 1677910035)) (node (lf 106114751733905) (lf 6641602571436743295004) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898670284) (lf 1112497971423395888) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16980598973) (lf 7305793446681575456800) (lf 16980598973) (lf 16980598973))) (node (node (lf 4093878285) (lf 878307492130979886) (lf 4093878285) (lf 4093878285)) (node (lf 1531963) (lf 9298113868637915480104) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 15973376110) (lf 68725987057693) (lf 68725987057693)) (lf 3490073))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 711652313672171544) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 720650710592782344) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 7305631306099873546252) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837191354318991) (lf 3441023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103915728511117) (lf 9664659528) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 12013649934) (lf 647235) (lf 647235)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143619768329) (lf 878294296917508126) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 990895284127760444) (lf 1744981) (lf 1744981)) (node (lf 17114833121) (lf 7674728336952530599984) (lf 17114833121) (lf 17114833121))) (node (node (lf 990895282853224602) (lf 131954483036212) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 6936615357632695353352) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 1315106070263595042) (lf 954848892573876252) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 12953559217) (lf 936823497270362120) (lf 12953559217) (lf 12953559217)) (node (lf 13503584176538450182190) (lf 7305793435686459179020) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114909770817677) (lf 105562780491840) (lf 114909770817677) (lf 114909770817677)) (node (lf 131403519221927) (lf 139654084034686) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 1112503467505221658) (lf 1925339) (lf 1925339)) (node (lf 974935) (lf 96767358402586) (lf 974935) (lf 974935))) (node (node (lf 50031738740763) (lf 878300894658461736) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515699) (lf 7084306415907579953182) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364932) (lf 13153894451) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3252619) (lf 107764756545596) (lf 3252619) (lf 3252619))) (node (node (lf 105014166282383) (lf 963877535526600768) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714816837451367415836) (lf 1080987067414741036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843361) (lf 7305631303900850290696) (lf 1843361) (lf 1843361)) (lf 3506487))) (node (node (node (lf 756683911430455428) (lf 3342701) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670217) (lf 131952670801960) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 1112477078286237708) (lf 1613893) (lf 1613893)) (node (lf 16175194321) (lf 6936669404126758780942) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812127763) (lf 878296495538143256) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 8265006119719660945432) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448519) (lf 936836688792412192) (lf 14027448519) (lf 14027448519)) (node (lf 16980599019) (lf 114359544709146) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830107) (lf 878304193461829676) (lf 2214830107) (lf 2214830107)) (node (lf 4362543157) (lf 810740299956912168) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 1071965570952183878) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 120959433146436) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 13087211592) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 1080989266974900276) (lf 139100905971869) (lf 139100905971869)) (node (lf 827461) (lf 7674728314962298044424) (lf 827461) (lf 827461)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 131956697751652) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 9298185957018279116896) (lf 12953575583) (lf 12953575583)) (node (lf 16175128745) (lf 5903651734897633214476) (lf 16175128745) (lf 16175128745))) (node (node (lf 25840603750407) (lf 3539321) (lf 25840603750407) (lf 25840603750407)) (node (lf 3288702989) (lf 131953878761530) (lf 3288702989) (lf 3288702989)) (node (lf 963883583311200390) (lf 1112477078420455438) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023651) (lf 7231970431693979353102) (lf 2023651) (lf 2023651))) (node (node (lf 2080563207) (lf 878307490923020316) (lf 2080563207) (lf 2080563207)) (node (lf 8855301943827497320616) (lf 8264916049926136627228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080987069898670224) (lf 990888681219186736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980353213) (lf 8781532972581023940640) (lf 16980353213) (lf 16980353213))) (node (node (lf 88521223397517) (lf 1026927929101942830) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104750433446281242) (lf 1135039058768003112) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839492372788973043740) (lf 5682227753418909384712) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3277083))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 1859747) (lf 954846693550620696) (lf 1859747) (lf 1859747)) (node (lf 11806208975238779502624) (lf 1112485874110955528) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1925347) (lf 8781370831999322030092) (lf 1925347) (lf 1925347))) (node (node (lf 97316511015053) (lf 107214463729675) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060967) (lf 131955623592020) (lf 61026184060967) (lf 61026184060967)) (node (lf 745539) (lf 806232304564568090) (lf 745539) (lf 745539)) (node (lf 7852564533) (lf 8781587005880947834894) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428900450345598984) (lf 878304192522305566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466997) (lf 9298023790048298139676) (lf 466997) (lf 466997)) (node (lf 64327672045637) (lf 12617441340) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980517089) (lf 7674737344151785357360) (lf 16980517089) (lf 16980517089))) (node (node (lf 18144022454287) (lf 1135014320561684532) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 8412553061706957799468) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556802128) (lf 78074452492296) (lf 193520556802128) (lf 193520556802128)) (lf 3457321))) (node (node (node (lf 1188972293469052934) (lf 3342691) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 6912548903) (lf 1134992877669023772) (lf 6912548903) (lf 6912548903)) (node (lf 12953526433) (lf 990866692798906376) (lf 12953526433) (lf 12953526433)) (node (lf 140203907735783) (lf 8781532961585907662860) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114910844559497) (lf 117660831580246) (lf 114910844559497) (lf 114910844559497)) (node (lf 11745419407) (lf 7084252369413516525592) (lf 11745419407) (lf 11745419407)) (node (lf 14027432077) (lf 12013748250) (lf 14027432077) (lf 14027432077)) (node (lf 206716307161204) (lf 8117414153830718210074) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590957988797898440714) (lf 954855485616971816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 1080969474288910366) (lf 2023609) (lf 2023609)) (node (lf 14430134423) (lf 1071964475467087940) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 8781541995173441486908) (lf 3383707) (lf 3383707))) (node (node (lf 720663361889681550) (lf 131954280783936) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557187741) (lf 131952939040812) (lf 106115557187741) (lf 106115557187741)) (node (lf 106993846205060452603936802) (lf 8781370829800298774536) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3440955))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 837764098355052588) (lf 11342766217) (lf 11342766217)) (node (lf 1459221260487139394) (lf 882803942651101196) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507191877809) (lf 84671925010446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5704458259) (lf 954870333587488792) (lf 5704458259) (lf 5704458259)) (node (lf 1369129474381414440) (lf 6641539521041959993372) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 13893165199) (lf 990879885126164512) (lf 13893165199) (lf 13893165199)) (node (lf 17114816731) (lf 130852219371546) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 954870334929666092) (lf 1946378253) (lf 1946378253)) (node (lf 4362543129) (lf 8264979106917989695528) (lf 4362543129) (lf 4362543129)) (node (lf 12765696388745191374874) (lf 1112510068198965328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260687) (lf 114362497499206) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697948) (lf 1080989267377553466) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 10625756967207516209176) (lf 1008923977362178134) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 131955623100488) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563297027211302) (lf 120955406614536) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 147337511018506) (lf 3424627) (lf 147337511018506) (lf 147337511018506)) (node (lf 12550791341) (lf 131952939237420) (lf 12550791341) (lf 12550791341)) (node (lf 1026932878448541828) (lf 1112503466565697548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007733) (lf 7305631307199385174030) (lf 1007733) (lf 1007733))) (node (node (lf 5704687645) (lf 131954482806808) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783057) (lf 7084306414808068325404) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513262256791076936) (lf 12013797408) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569883) (lf 131952938418187) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 9371783751342576058408) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1071971072536854608) (lf 16846119067) (lf 16846119067)) (node (lf 3227925) (lf 120960238452816) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 126456924405862) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226783) (lf 630578718045208584) (lf 12819226783) (lf 12819226783)) (node (lf 15436906664) (lf 7674539165976971395084) (lf 15436906664) (lf 15436906664))) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094009357) (lf 1135012668878323776) (lf 4094009357) (lf 4094009357)) (node (lf 40136939708425) (lf 1112496869630050318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 7305793436785970806798) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 1026927927893983260) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 8412499009715336232988) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 11812134960) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902529086) (lf 114359947362336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121508719730843) (lf 878304193998700596) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 7084360466799689891884) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 7674476113383164837896) (lf 123709890928797) (lf 123709890928797)) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3195229) (lf 10134560903) (lf 10134560903)) (node (lf 6778429475) (lf 711654512695427100) (lf 6778429475) (lf 6778429475)) (node (lf 12953575613) (lf 1112496869227397128) (lf 12953575613) (lf 12953575613)) (node (lf 200119438622764) (lf 96766418878476) (lf 200119438622764) (lf 200119438622764))) (node (node (lf 97317584773263) (lf 107212988088350) (lf 97317584773263) (lf 97317584773263)) (node (lf 61027123585039) (lf 131956428898400) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 882803943590625306) (lf 1794253) (lf 1794253)) (node (lf 16443547861) (lf 7231844337501482516506) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780617) (lf 1026927928028200990) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675520925874) (lf 1080987066340999196) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804051) (lf 891820486345408580) (lf 14832804051) (lf 14832804051)) (node (lf 139654890127552) (lf 114361021104176) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 10551816850933027127318) (lf 1008913531397734458) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723839311917) (lf 131952938647596) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843421) (lf 7305604282303086018568) (lf 1843421) (lf 1843421)) (lf 3260721))) (node (node (node (lf 92919001325703) (lf 3506535) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503581351) (lf 131951999713310) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 16577003528) (lf 581699) (lf 581699)) (node (lf 9372026984762366017742) (lf 8117504218126684389388) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252850316) (lf 16107307075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 882793492458659872) (lf 1695823) (lf 1695823)) (node (lf 8389615723) (lf 8117450182627737239578) (lf 8389615723) (lf 8389615723))) (node (node (lf 120409073901723) (lf 131954482937896) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 8264916056523206393896) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 990900777659367494) (lf 15101255833) (lf 15101255833)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 116561319460936) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 8412553062806469427246) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 96766150443016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309885)))) (node (node (node (node (lf 286739) (lf 3424585) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 1026943873429831776) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 138554572243016) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 6493893502061884063756) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259734690) (lf 131953073455150) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630151028807) (lf 9395658764) (lf 56630151028807) (lf 56630151028807)) (node (lf 111830139851395718072385586) (lf 8781370833098833657870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243039680132513810) (lf 878288799225069596) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 132503030833321) (lf 1080956280014962716) (lf 132503030833321) (lf 132503030833321)) (node (lf 184724396580936) (lf 1071944680231256096) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389369917) (lf 8117414157129253093408) (lf 8389369917) (lf 8389369917))) (node (node (lf 33537319477261) (lf 1135014320024813612) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 9371810772940340330536) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 16577691740) (lf 68725718605909) (lf 68725718605909)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3342675) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 138551552344184) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356260913) (lf 1112467182413004808) (lf 35738356260913) (lf 35738356260913)) (node (lf 909419) (lf 6493974566855176880140) (lf 909419) (lf 909419))) (node (node (lf 783713206245908614) (lf 3359103) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685025453) (lf 125353990062152) (lf 12685025453) (lf 12685025453)) (node (lf 1477220814650114056) (lf 990890333842407438) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8389599349) (lf 8781532962685419290638) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 107212853674012) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 8412526031313100505116) (lf 417811) (lf 417811)) (node (lf 14698602707) (lf 1112496872717058108) (lf 14698602707) (lf 14698602707)) (node (lf 17114718399) (lf 130852622024736) (lf 17114718399) (lf 17114718399))) (node (node (lf 121508719730829) (lf 1008913530995081268) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 8486313016404165951532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 5682236760618164142088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277089))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (node (lf 6778429485) (lf 837755302262030364) (lf 6778429485) (lf 6778429485)) (node (lf 106115557171377) (lf 1112497968739041288) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076833839) (lf 8117414146134136815628) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 97316510998665) (lf 107214061830190) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702671) (lf 131956831551590) (lf 11879702671) (lf 11879702671)) (node (lf 1925327) (lf 936833390257528858) (lf 1925327) (lf 1925327)) (node (lf 991351) (lf 7305703371390492999706) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 1135039057962696732) (lf 516135) (lf 516135)) (node (lf 16443482325) (lf 936856482619195460) (lf 16443482325) (lf 16443482325)) (node (lf 3162371) (lf 130853695766576) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 1135014320964337722) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570745373) (lf 8412670155297269645356) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304993) (lf 6493974564656153624584) (lf 15101304993) (lf 15101304993)) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782921) (lf 864783497096069160) (lf 2751782921) (lf 2751782921)) (node (lf 1630403) (lf 806229005090111500) (lf 1630403) (lf 1630403)) (node (lf 9372026984762097385646) (lf 8781641047976964751372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 188435) (lf 139651064135806) (lf 188435) (lf 188435)) (node (lf 26941189365801) (lf 8412490000317058220056) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 891800691847618592) (lf 7449731143) (lf 7449731143)) (node (lf 8523833403) (lf 108861986488346) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983818403986) (lf 1144021519011135528) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023575) (lf 7084360464600666636328) (lf 2023575) (lf 2023575)) (node (lf 14363033752) (lf 13288529990) (lf 14363033752) (lf 14363033752)) (node (lf 3244301) (lf 8117504248913009967172) (lf 3244301) (lf 3244301))) (node (node (lf 35736342749209) (lf 126456924258376) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 9297996781644673400884) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778806341) (lf 8117414143935113560072) (lf 6778806341) (lf 6778806341)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 1135030264486920288) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 1026937271326900308) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 8117206980551277395980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344124066) (lf 131953476108340) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217785703672605851654) (lf 806229005224329230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 8117360104038119899150) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 810733699330375708) (lf 2080579607) (lf 2080579607)) (node (lf 132503030800529) (lf 6862963500321660567580) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322190992) (lf 936847140595564592) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139105067049149) (lf 7674728328156437577760) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6241361933) (lf 107214061240366) (lf 6241361933) (lf 6241361933)) (node (lf 11584834534455804051482) (lf 1008898683561574440) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725718556701) (lf 15972884590) (lf 68725718556701) (lf 68725718556701)) (lf 3162395))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 774702708455473176) (lf 319523) (lf 319523)) (node (lf 35737953509409) (lf 806232303356608520) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943843) (lf 7674566187574735667212) (lf 16040943843) (lf 16040943843))) (node (node (lf 927837191354310790) (lf 3539327) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103365905588364) (lf 138548129792072) (lf 103365905588364) (lf 103365905588364)) (node (lf 745551) (lf 9530433550) (lf 745551) (lf 745551)) (node (lf 8389566565) (lf 8781541969884674048014) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797321) (lf 878296495940796446) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 8265006121918684200988) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 1112510066856788028) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114734817) (lf 8117450194722365145136) (lf 17114734817) (lf 17114734817))) (node (node (lf 990895282651873420) (lf 107214464286772) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311931) (lf 9371756731943835041836) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 7231763262812585050120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106070263595048) (lf 1008892088102420508) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 12953559201) (lf 1112503466297262088) (lf 12953559201) (lf 12953559201)) (node (lf 13503516619794991923246) (lf 7674728317161321299980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114910844559501) (lf 107215269789760) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 5829873772398985314328) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220994) (lf 990876586591281178) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2089207) (lf 8781442897289941483546) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 864783491928686632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 6641602572536254922782) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 13154803780) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 8781532987974186729532) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 1008913531800387648) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 9298167914032467279916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101206689) (lf 7674566185375712411656) (lf 15101206689) (lf 15101206689)) (lf 3522871))) (node (node (node (lf 756688309476966532) (lf 3162479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825541129) (lf 92368641392680) (lf 3825541129) (lf 3825541129)) (node (lf 55531042054213) (lf 806241099718197260) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194289) (lf 7231817309306648477710) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 878297595049787416) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 131951596470296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040730831) (lf 936847139521822752) (lf 16040730831) (lf 16040730831)) (node (lf 16980599003) (lf 8781587012478017601562) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 864785690951942188) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 9297969753449839362088) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 990906273405468723) (lf 6241869907) (lf 6241869907)) (node (lf 3162383) (lf 8781641078763290329156) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 138551552344136) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 1135039059573309492) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789637) (lf 8117450172732132589576) (lf 15369789637) (lf 15369789637)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 125357412778084) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114341567) (lf 1135039062794535012) (lf 17114341567) (lf 17114341567)) (node (lf 16175112361) (lf 6493947545257412608012) (lf 16175112361) (lf 16175112361))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 401453) (lf 102264246042682) (lf 401453) (lf 401453)) (node (lf 1035941177349128326) (lf 1112485874513608718) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056419) (lf 7305757407988951777294) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 107212853280796) (lf 5838725143) (lf 5838725143)) (node (lf 8855234388183685070992) (lf 1080958479038251036) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080987069898653840) (lf 990890336124108848) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 139104664395965) (lf 7674737335355692335136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638235) (lf 1035935128356700206) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819341499) (lf 1134999473396580392) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441811996) (lf 5903588682303826657288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 3020234787) (lf 1008889889079164952) (lf 3020234787) (lf 3020234787)) (node (lf 11806208975238511067168) (lf 846775145363636232) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2056427) (lf 7231916387398939181068) (lf 2056427) (lf 2056427))) (node (node (lf 114908697059469) (lf 13086818315) (lf 114908697059469) (lf 114908697059469)) (node (lf 34637904994319) (lf 1135023663994601556) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 806241100657721370) (lf 876635) (lf 876635)) (node (lf 7852433461) (lf 120955809267726) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929289) (lf 878307491057238046) (lf 88520954929289) (lf 88520954929289)) (node (lf 499765) (lf 954848888547246108) (lf 499765) (lf 499765)) (node (lf 6241820741) (lf 16577429564) (lf 6241820741) (lf 6241820741)) (node (lf 16980517057) (lf 8117459201921619902512) (lf 16980517057) (lf 16980517057))) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 837764096744439852) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556802080) (lf 8781289765007005958152) (lf 193520556802080) (lf 193520556802080)) (lf 3440943))) (node (node (node (lf 1188989885655097350) (lf 3359079) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 6912598055) (lf 756691608480841758) (lf 6912598055) (lf 6912598055)) (node (lf 12953460897) (lf 1112510063367127048) (lf 12953460897) (lf 12953460897)) (node (lf 132507192058031) (lf 7674737324360576057356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114910844690577) (lf 123158389719136) (lf 114910844690577) (lf 114910844690577)) (node (lf 16040452263) (lf 7822122132363240767512) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 16577151002) (lf 14832738501) (lf 14832738501)) (node (lf 1693419988264583224) (lf 103364428267546) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102815008792731) (lf 954870334661230632) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 131951999123486) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 936857586157355078) (lf 14430036119) (lf 14430036119)) (node (lf 3178761) (lf 114361826410556) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802187414) (lf 131954483134528) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103916399665325) (lf 1135001672419835948) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (lf 3522875))) (node (node (node (lf 122891) (lf 3342703) (lf 122891) (lf 122891)) (node (lf 12416589993) (lf 864785696119324716) (lf 12416589993) (lf 12416589993)) (node (lf 117111747289221) (lf 891789696731340812) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974481) (lf 8781343811501069385742) (lf 1974481) (lf 1974481))) (node (node (lf 5704687635) (lf 1008913529116033048) (lf 5704687635) (lf 5704687635)) (node (lf 97318524526737) (lf 1080950782456741916) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 990890335050367008) (lf 16040714383) (lf 16040714383)) (node (lf 17114816699) (lf 7231916398394055458848) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 963877534184423468) (lf 4093878299) (lf 4093878299)) (node (lf 8120705081) (lf 8412553059507934543912) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 13959299123) (lf 14832853203) (lf 14832853203)) (node (lf 3293455) (lf 8781587036667273412678) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652056) (lf 131955624009812) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 1026922977675739194) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400242012121219142) (lf 108860778528776) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293509))))) (node (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 131955758227542) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 131956428505160) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 8781641045777941495816) (lf 16040911075) (lf 16040911075))) (node (node (lf 1206988891270258698) (lf 3473779) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15772016813) (lf 94567664648236) (lf 15772016813) (lf 15772016813)) (node (lf 1026937276495052932) (lf 990868890009886732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 958547) (lf 7674566188674247294990) (lf 958547) (lf 958547))) (node (node (lf 1243022086335823890) (lf 107212585238552) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 132503030849681) (lf 7822176177757792567324) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513262256791076936) (lf 16577200160) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389615709) (lf 8781442900588476366880) (lf 8389615709) (lf 8389615709))) (node (node (lf 2214830093) (lf 131952938606636) (lf 2214830093) (lf 2214830093)) (node (lf 12416622761) (lf 1080969474959999016) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1112519963803762768) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8781641085360360095824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 7084274890716363292816) (lf 1135033563021803622) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 806221308240166920) (lf 17114325167) (lf 17114325167)) (node (lf 16108011688) (lf 8117261023746805940236) (lf 16108011688) (lf 16108011688))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 499757) (lf 1144019868133081152) (lf 499757) (lf 499757)) (node (lf 44535120453641) (lf 891811142040076302) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 7674728318260832927758) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1035935127148740636) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 1080959578549895196) (lf 434227) (lf 434227)) (node (lf 102157552558725185994768402) (lf 16577331248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1720444884832141374) (lf 8781587015776552484896) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 103914654638221) (lf 878307492533633076) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325083) (lf 810742495758942252) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3244381) (lf 11208302727) (lf 11208302727)) (node (lf 3557138473) (lf 756690508969213980) (lf 3557138473) (lf 3557138473)) (node (lf 106115691323553) (lf 891787497708085256) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441198141484) (lf 8781442889593360089100) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 114909770817679) (lf 107213659177000) (lf 114909770817679) (lf 114909770817679)) (node (lf 11142328850567662002214) (lf 1135030261064368224) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925325) (lf 1112496870435356698) (lf 1925325) (lf 1925325)) (node (lf 16443547829) (lf 8117288053041151606810) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 1035935127282958366) (lf 12416458905) (lf 12416458905)) (node (lf 134152768102578) (lf 1080989265364287516) (lf 134152768102578) (lf 134152768102578)) (node (lf 14295916741) (lf 1112497972765573188) (lf 14295916741) (lf 14295916741)) (node (lf 139654889996480) (lf 8781587024572645507120) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 10551816850933027127310) (lf 1026927929907249210) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723839311901) (lf 94566053642284) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 8117261021547782684680) (lf 15101304993) (lf 15101304993)) (lf 3309873))) (node (node (node (lf 84122371432581) (lf 3539303) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503515783) (lf 774711504548495400) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 1071955126732570632) (lf 680003) (lf 680003)) (node (lf 9372026984762366017710) (lf 114358605185036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7674638256168252850312) (lf 16107724944) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 131404458745999) (lf 8412471985918548705304) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 882803943993278496) (lf 5436465223) (lf 5436465223)) (node (lf 8389615707) (lf 107762474844186) (lf 8389615707) (lf 8389615707))) (node (node (lf 837756402579759250) (lf 92367030345768) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 8412490009113151242280) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 1112510067527876678) (lf 15101239449) (lf 15101239449)) (node (lf 3326217) (lf 8117459212916736180292) (lf 3326217) (lf 3326217))) (node (node (lf 18144022470681) (lf 117660831105096) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 131953072865326) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 1035951072684589152) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341883) (lf 138546787582024) (lf 8523341883) (lf 8523341883)) (node (lf 15503777959) (lf 7231763265011608305676) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128654538801314) (lf 864790094165835828) (lf 128654538801314) (lf 128654538801314)) (node (lf 56630687899719) (lf 12013633548) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 7231916388498450808846) (lf 2023669) (lf 2023669))) (node (node (lf 1243039680132513816) (lf 878294296783290396) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 106114751766673) (lf 756690507358601244) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1112519960582537248) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020088513050675216444) (lf 103364830920736) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51129505521677) (lf 878300895061114926) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416524441) (lf 131952670212136) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 1071977669606621276) (lf 68725987057749) (lf 68725987057749)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 139651063988344) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356162593) (lf 806229004821676040) (lf 35738356162593) (lf 35738356162593)) (node (lf 876643) (lf 6936696424625011425292) (lf 876643) (lf 876643))) (node (node (lf 927828394321764486) (lf 3383707) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686285) (lf 126453501706312) (lf 11879686285) (lf 11879686285)) (node (lf 1477224663142154248) (lf 1112510063769780238) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8121131109) (lf 7674737325460087685134) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 1080962877084827676) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 891816092325429308) (lf 14430134419) (lf 14430134419)) (node (lf 1148555360443678910) (lf 103365904662576) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 846764701413228684) (lf 1026927929504596020) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548349) (lf 1080962878158569516) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 5903597689503081414664) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326241))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 1315079681447624738) (lf 864776900026302492) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 12953559225) (lf 936823494652878856) (lf 12953559225) (lf 12953559225)) (node (lf 69826438291503) (lf 103363488743436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114908697043081) (lf 107214464483380) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040468655) (lf 16107307128) (lf 16040468655) (lf 16040468655)) (node (lf 1794243) (lf 936847139119169562) (lf 1794243) (lf 1794243)) (node (lf 1040503) (lf 7674638252865355120666) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 6346436652957855711262) (lf 516119) (lf 516119)) (node (lf 16443416773) (lf 990899682174271556) (lf 16443416773) (lf 16443416773)) (node (lf 3195139) (lf 7305793462074738245692) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 107215269199936) (lf 105014166282395) (lf 105014166282395)) (node (lf 95507501207548606221221916) (lf 9298113870836938735660) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843409) (lf 6936696422425988169736) (lf 1843409) (lf 1843409)) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3260781) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 1008898685172187176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 720652909616037900) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 130851279847436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 221203) (lf 878287699444989976) (lf 221203) (lf 221203)) (node (lf 35737416622125) (lf 1080958478769815576) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 891811143248035872) (lf 5302181903) (lf 5302181903)) (node (lf 114248139091603012690067514) (lf 8781541976481743814682) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 981886983952621714) (lf 878297596391964716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361316282518) (lf 8264952085320225423400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15034138776) (lf 16577511494) (lf 15034138776) (lf 15034138776)) (node (lf 3260685) (lf 114362363281476) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 16106717195) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 8412580087702768582708) (lf 103915996946589) (lf 103915996946589)) (node (lf 7852564549) (lf 103363220307976) (lf 7852564549) (lf 7852564549)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 1144037463741677664) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575611) (lf 9298185950421209350228) (lf 12953575611) (lf 12953575611)) (node (lf 16175128805) (lf 78074720927756) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 1135006071808557108) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 1112473779885522958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 878300893853155356) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607889) (lf 7084324429206577840156) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360118928) (lf 936845487502917680) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549853) (lf 8117450185926272122912) (lf 16980549853) (lf 16980549853))) (node (node (lf 6241624093) (lf 954870335063883822) (lf 6241624093) (lf 6241624093)) (node (lf 11585104751533025091634) (lf 9298167911833444024360) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839366271999406669852) (lf 16577839214) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195163))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 811043) (lf 837753103238774808) (lf 811043) (lf 811043)) (node (lf 11806208975238779568176) (lf 1112477078017802248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16846282987) (lf 8117288045344570212364) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 107212852920331) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 139647641436232) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 16577052686) (lf 876623) (lf 876623)) (node (lf 8389566549) (lf 8117504219226196017166) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410057) (lf 878297595452440606) (lf 3825410057) (lf 3825410057)) (node (lf 1482805) (lf 8412580074508629049372) (lf 1482805) (lf 1482805)) (node (lf 6241820755) (lf 12616958003) (lf 6241820755) (lf 6241820755)) (node (lf 17114734785) (lf 107763951239216) (lf 17114734785) (lf 17114734785))) (node (node (lf 990895282853224588) (lf 1135006070465789963) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 7305550239107557474312) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 1026906486611935260) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 990866690986631176) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538449985582) (lf 8117450174931155845132) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 97317584773257) (lf 13087408200) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458762415) (lf 6198808653873847435288) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 990890334647713818) (lf 14027432133) (lf 14027432133)) (node (lf 2023655) (lf 7231970438291049119770) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 878307491728326696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 8412490003615593103390) (lf 1515687) (lf 1515687)) (node (lf 1540295949585891350) (lf 13154312260) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3514795) (lf 8117459208518689669180) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031887) (lf 1026927930309902400) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 1026915281094344748) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 8117288043145546956808) (lf 6913040483) (lf 6913040483)) (lf 3359035))) (node (node (node (lf 756688309946753158) (lf 3211631) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 10920724719606218145800) (lf 1134999474738790440) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463588810818) (lf 1112485874379390988) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16175194321) (lf 7305604285601620901902) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 878300893584719896) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879528) (lf 1080980469002698776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448463) (lf 936836691409895456) (lf 14027448463) (lf 14027448463)) (node (lf 16980598971) (lf 120956614574106) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 878307491996762156) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 9371756729744811786280) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 990906279244038224) (lf 8255152219) (lf 8255152219)) (node (lf 3211535) (lf 130855037943876) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 139651063988296) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 8412580091001303466042) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 1135032463510175844) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325103) (lf 1135032458745413732) (lf 12819325103) (lf 12819325103)) (node (lf 16108011748) (lf 6936669403027247153164) (lf 16108011748) (lf 16108011748))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538393350157) (lf 1026926277821235264) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035945575395639430) (lf 846775145766289422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056403) (lf 8117414147233648443406) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320592) (lf 774704905868115996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839167571) (lf 990888683031461936) (lf 5839167571) (lf 5839167571)) (node (lf 1139548161054572732) (lf 8117459193125526880288) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506840682651) (lf 131954482987054) (lf 121506840682651) (lf 121506840682651)) (node (lf 105016045559963) (lf 1144006672785539112) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890977949) (lf 6493884492663606050824) (lf 123709890977949) (lf 123709890977949)) (lf 3326235))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 3557105699) (lf 131951597060120) (lf 3557105699) (lf 3557105699)) (node (lf 11806208974138999439392) (lf 1112492471180820488) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 8389435437) (lf 7305703363693911605260) (lf 8389435437) (lf 8389435437))) (node (node (lf 88520417992841) (lf 107212585435160) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123601455) (lf 1008923973939626070) (lf 61027123601455) (lf 61027123601455)) (node (lf 12175328519692063621130) (lf 1112485875318915098) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980549861) (lf 8781641049076476379150) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 107212987498526) (lf 10805780631) (lf 10805780631)) (node (lf 134702859493557) (lf 131951864905756) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852499029) (lf 1071960077420576828) (lf 7852499029) (lf 7852499029)) (node (lf 16980385985) (lf 108863462883376) (lf 16980385985) (lf 16980385985))) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 9297996777246626889772) (lf 35738221977645) (lf 35738221977645)) (node (lf 193520556703776) (lf 6493947543058389352456) (lf 193520556703776) (lf 193520556703776)) (lf 3178801))) (node (node (node (lf 1188989886728839174) (lf 3408231) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11745435815) (lf 774706006990356510) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 9127223304) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735727) (lf 8117459182130410602508) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6493974569610265067656) (lf 125357412974692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819226767) (lf 8264843990133075312664) (lf 12819226767) (lf 12819226767)) (node (lf 13758931085) (lf 1071955127940530202) (lf 13758931085) (lf 13758931085)) (node (lf 206716307161144) (lf 8781496940485470027802) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 120407194837147) (lf 963877533915988008) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 6641602578033813061672) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 1112503470458011718) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 120958896275516) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187406) (lf 105561169879104) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399665309) (lf 1144008871808794668) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 7305703361494888349704) (lf 15772459235) (lf 15772459235)) (lf 3195197))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 11879653513) (lf 954857688666898476) (lf 11879653513) (lf 11879653513)) (node (lf 125908377182341) (lf 891811141905858572) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974449) (lf 6493974567954688507918) (lf 1974449) (lf 1974449))) (node (node (lf 3557007385) (lf 1026927927625547800) (lf 3557007385) (lf 3557007385)) (node (lf 106114751783081) (lf 6346436651858344083484) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071971074416623758) (lf 990879886938439712) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846250171) (lf 7305703374689027883040) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 1008913530458210348) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 1080966176425066536) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 13960110160) (lf 16846135515) (lf 16846135515)) (node (lf 3326223) (lf 120959567364166) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820312) (lf 116561319755860) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808193998979228) (lf 1135039059975962682) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13208400242012121219110) (lf 8117504215927661133832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3375433) (lf 548871) (lf 548871)) (node (lf 88521357631633) (lf 117660831383638) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 131956831207496) (lf 8523358271) (lf 8523358271)) (node (lf 15504007367) (lf 130851011411976) (lf 15504007367) (lf 15504007367))) (node (node (lf 1206988891270258698) (lf 3506547) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550774947) (lf 1135001673762045996) (lf 12550774947) (lf 12550774947)) (node (lf 8412670172895966150788) (lf 990890333708189708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007715) (lf 8117288046444081840142) (lf 1007715) (lf 1007715))) (node (node (lf 1243039678521868306) (lf 1135014318682636312) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 106114751766697) (lf 8264898035527627112476) (lf 106114751766697) (lf 106114751766697)) (node (lf 184723389923400) (lf 1071944679626792992) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389566557) (lf 7231970441589584003104) (lf 8389566557) (lf 8389566557))) (node (node (lf 4093911069) (lf 131954482970668) (lf 4093911069) (lf 4093911069)) (node (lf 12416622745) (lf 864783495485456424) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817045) (lf 14764703795) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293461) (lf 130855843250256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 873787397950718084) (lf 3293521) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8264866511433774596240) (lf 16107724920) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 1112466082901360648) (lf 17114325151) (lf 17114325151)) (node (lf 16107995304) (lf 84671790792716) (lf 16107995304) (lf 16107995304))) (node (node (lf 96217938927759) (lf 3441021) (lf 96217938927759) (lf 96217938927759)) (node (lf 368653) (lf 116557896908872) (lf 368653) (lf 368653)) (node (lf 44535120437257) (lf 1112497969141694478) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056518695862450) (lf 8117450176030667472910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 131951864864796) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 1071955129416925232) (lf 14430150867) (lf 14430150867)) (node (lf 17114816751) (lf 120957017227296) (lf 17114816751) (lf 17114816751))) (node (node (lf 121506840682637) (lf 107214463893556) (lf 121506840682637) (lf 121506840682637)) (node (lf 16845889723) (lf 8264952087519248678956) (lf 16845889723) (lf 16845889723)) (node (lf 139103053717661) (lf 76974940848136) (lf 139103053717661) (lf 139103053717661)) (lf 3211553))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (node (lf 6778363945) (lf 774704907478728732) (lf 6778363945) (lf 6778363945)) (node (lf 12953575601) (lf 891811141637423112) (lf 12953575601) (lf 12953575601)) (node (lf 200119438573612) (lf 7231970430594467725324) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 114910844559503) (lf 94567664214060) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702695) (lf 131956697333860) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 891811142845382682) (lf 1695939) (lf 1695939)) (node (lf 16443416757) (lf 87971265249306) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393353) (lf 131954482855966) (lf 12416393353) (lf 12416393353)) (node (lf 134153036538034) (lf 1026906485001322524) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510330785989) (lf 936856480001851443) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654084690112) (lf 120958090969136) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 10551816850933027094542) (lf 131954483085370) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570810925) (lf 1135001672419442732) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305041) (lf 84671522357256) (lf 15101305041) (lf 15101305041)) (lf 3326257))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 810740301567524904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 811075) (lf 1112519958971924488) (lf 811075) (lf 811075)) (node (lf 8855513644349823500462) (lf 8781587004781436207116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674638256168252833928) (lf 13087408248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715618958) (lf 1080956279746527256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 882793495881351200) (lf 7449747535) (lf 7449747535)) (node (lf 8389615675) (lf 8781532969282489057306) (lf 8389615675) (lf 8389615675))) (node (node (lf 981871590655615122) (lf 107213658980392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 1080958479843557416) (lf 1368215) (lf 1368215)) (node (lf 15034138836) (lf 13288128563) (lf 15034138836) (lf 15034138836)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 123158389325896) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 9298185929530488422446) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806341) (lf 7231970428395444469768) (lf 6778806341) (lf 6778806341)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3490121) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 131956429316192) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 8412724220483030745172) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 7305550241306580729868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128655344124076) (lf 98965710766132) (lf 128655344124076) (lf 128655344124076)) (node (lf 56630151012359) (lf 16577036300) (lf 56630151012359) (lf 56630151012359)) (node (lf 2056437) (lf 7305703364793423233038) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 9297915703657241051164) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 882803945067020336) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980599005) (lf 8781496943784004911136) (lf 16980599005) (lf 16980599005))) (node (node (lf 51131384602653) (lf 878304193596047406) (lf 51131384602653) (lf 51131384602653)) (node (lf 864792845361676440) (lf 8265096200508301541416) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555767837) (lf 15972810803) (lf 53332555767837) (lf 53332555767837)) (lf 3473689))) (node (node (node (lf 107761535877253) (lf 3490133) (lf 107761535877253) (lf 107761535877253)) (node (lf 8265006124671490523280) (lf 702645114417414168) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222010417) (lf 1112473779482869768) (lf 35738222010417) (lf 35738222010417)) (node (lf 1007723) (lf 7231844329804901122060) (lf 1007723) (lf 1007723))) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12684992653) (lf 16107307080) (lf 12684992653) (lf 12684992653)) (node (lf 1477224663142137864) (lf 9529876494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8121131093) (lf 8117459183229922230286) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910025) (lf 1144021518205829148) (lf 1677910025) (lf 1677910025)) (node (lf 1532083) (lf 9297969746852769595420) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 1112497972228702268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114833137) (lf 7305793455477668479024) (lf 17114833137) (lf 17114833137))) (node (node (lf 990879889489084556) (lf 1035935128759353396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026805) (lf 810742498980167724) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 6493893499862860808200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 1315106069726691362) (lf 85771571232796) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 106115557105825) (lf 936847137911209992) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503584176538450182222) (lf 8781496932788888633356) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97317584773261) (lf 107214867136570) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524477583) (lf 138554572406908) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 936833392875012122) (lf 1925315) (lf 1925315)) (node (lf 974951) (lf 8117360110635189665818) (lf 974951) (lf 974951))) (node (node (lf 50029859659795) (lf 878296496611885096) (lf 50029859659795) (lf 50029859659795)) (node (lf 93696104730989123072213014) (lf 6641584558137745408030) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206597) (lf 1112510067393658948) (lf 134705007206597) (lf 134705007206597)) (node (lf 3227907) (lf 8117450201319434911804) (lf 3227907) (lf 3227907))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919622172) (lf 8412724198492798189612) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101206689) (lf 7231844327605877866504) (lf 15101206689) (lf 15101206689)) (lf 3473719))) (node (node (node (lf 684626317392527492) (lf 3309933) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825606697) (lf 1026913083681701928) (lf 3825606697) (lf 3825606697)) (node (lf 1859779) (lf 720652914179440652) (lf 1859779) (lf 1859779)) (node (lf 1974511) (lf 6493947546356924235790) (lf 1974511) (lf 1974511))) (node (node (lf 679955) (lf 878288798956634136) (lf 679955) (lf 679955)) (node (lf 35737416622121) (lf 810731503863889944) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 891800695136108576) (lf 7449731087) (lf 7449731087)) (node (lf 17114833147) (lf 8117504225823265783834) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 878300894926897196) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 1080962877890134056) (lf 1515577) (lf 1515577)) (node (lf 15034122392) (lf 1071965574978715718) (lf 15034122392) (lf 15034122392)) (node (lf 3293453) (lf 8781587035567761784900) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293663) (lf 16107724872) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 131953475518516) (lf 139100905971885) (lf 139100905971885)) (node (lf 958565) (lf 8781496930589865377800) (lf 958565) (lf 958565)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 1135023662652391508) (lf 12953575599) (lf 12953575599)) (node (lf 15504023721) (lf 8781289767206029213708) (lf 15504023721) (lf 15504023721))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 4094042157) (lf 864793392700719162) (lf 4094042157) (lf 4094042157)) (node (lf 1035945575865442498) (lf 806232303759261710) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056439) (lf 8781442890692871716878) (lf 2056439) (lf 2056439))) (node (node (lf 2080563219) (lf 878304192388087836) (lf 2080563219) (lf 2080563219)) (node (lf 7084346957107568115856) (lf 7822194192156302082076) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8855446076609906966672) (lf 1112503468981616688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980549821) (lf 107762877497376) (lf 16980549821) (lf 16980549821))) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9298185926231953539112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 5239505895649074839560) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3244315))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 864774701003046936) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568160) (lf 806241099449761800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1958123) (lf 87970325725196) (lf 1958123) (lf 1958123))) (node (node (lf 88520417992845) (lf 107213926793227) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941189316623) (lf 1008922874427998292) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 1071955127135223822) (lf 647179) (lf 647179)) (node (lf 8389566517) (lf 114358739402766) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188937) (lf 878300893987373086) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094107701) (lf 1080969474154692636) (lf 4094107701) (lf 4094107701)) (node (lf 5704933445) (lf 12617932860) (lf 5704933445) (lf 5704933445)) (node (lf 17114603713) (lf 8781532981377116962864) (lf 17114603713) (lf 17114603713))) (node (node (lf 1302559) (lf 1135006070465912884) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 7822257251347178405932) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 8117206978352254140424) (lf 53332555735073) (lf 53332555735073)) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 131951865495580) (lf 3154452519) (lf 3154452519)) (node (lf 12953526449) (lf 990890333439754248) (lf 12953526449) (lf 12953526449)) (node (lf 13503584176538181550126) (lf 107761535320076) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 114909770817673) (lf 116561319952468) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403519221903) (lf 6346382606463792283672) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771277) (lf 990876588403556378) (lf 14832771277) (lf 14832771277)) (node (lf 2023639) (lf 7305757414586021543962) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897477251082) (lf 107213658587176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 1080958479172468766) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 16577495108) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 108864268189756) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 1035935129564659776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187757) (lf 9298185928430976794668) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (lf 3391803))) (node (node (node (lf 756688309946753156) (lf 3285391) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879653543) (lf 810742500590780460) (lf 11879653543) (lf 11879653543)) (node (lf 1459221259681833026) (lf 846775145632071692) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16175194289) (lf 7674539167076483022862) (lf 16175194289) (lf 16175194289))) (node (node (lf 945853788618670227) (lf 107212584845336) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369129474381430828) (lf 131951596863512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714439) (lf 1112503467907874848) (lf 16040714439) (lf 16040714439)) (node (lf 17114816747) (lf 8781641055673546145818) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521691) (lf 107213927022636) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 7084387486198430908456) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 990906275217506384) (lf 6241869851) (lf 6241869851)) (node (lf 3244303) (lf 8117504250012521594950) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 131953878171706) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134155788370116) (lf 8781532959386884407304) (lf 134155788370116) (lf 134155788370116)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 1144039662764933220) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325087) (lf 1144039658134372452) (lf 12819325087) (lf 12819325087)) (node (lf 131956832239784) (lf 7231817308207136849932) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 9961593105864873598986) (lf 3342715) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094042157) (lf 1035933477075992640) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 1112492471583473678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056371) (lf 103363622961166) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497287824) (lf 9297933718055750565916) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6107603027) (lf 11811577904) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 108862389141536) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186381) (lf 107214061633582) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107355) (lf 9372080988917983051816) (lf 12685107355) (lf 12685107355)) (node (lf 121510733455517) (lf 6936606350433440595976) (lf 121510733455517) (lf 121510733455517)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3539291) (lf 4764852231) (lf 4764852231)) (node (lf 6778331171) (lf 83572548370456) (lf 6778331171) (lf 6778331171)) (node (lf 106115691421873) (lf 882803942382665736) (lf 106115691421873) (lf 106115691421873)) (node (lf 200119438622820) (lf 7674638245168773726220) (lf 200119438622820) (lf 200119438622820))) (node (node (lf 97316511015049) (lf 85771571191836) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026184060943) (lf 131955757809750) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695949) (lf 846775146571595802) (lf 1695949) (lf 1695949)) (node (lf 16980549845) (lf 130851414065166) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893321) (lf 954870333990141982) (lf 10268893321) (lf 10268893321)) (node (lf 103366442524850) (lf 1080980469271134236) (lf 103366442524850) (lf 103366442524850)) (node (lf 7852433477) (lf 891820483057057843) (lf 7852433477) (lf 7852433477)) (node (lf 16175079617) (lf 8781541988576371720240) (lf 16175079617) (lf 16175079617))) (node (node (lf 17044242358287) (lf 107214866546746) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 9371783753541599313964) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401323032608) (lf 6936669400828223897608) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211569))) (node (node (node (lf 1188989886728962057) (lf 3424615) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15503532199) (lf 810734804009386014) (lf 15503532199) (lf 15503532199)) (node (lf 1597507) (lf 12013600776) (lf 1597507) (lf 1597507)) (node (lf 140203773485287) (lf 108861046964236) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7674566190327676371080) (lf 126456924602470) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040583343) (lf 1080950782188306456) (lf 16040583343) (lf 16040583343)) (node (lf 14832738445) (lf 1112519960179884058) (lf 14832738445) (lf 14832738445)) (node (lf 2056315) (lf 7305793443383040573466) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 1026927928699289640) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466519) (lf 6862963506918730334248) (lf 1466519) (lf 1466519)) (node (lf 15101255893) (lf 990900775847247923) (lf 15101255893) (lf 15101255893)) (node (lf 3227913) (lf 8781641074365243818044) (lf 3227913) (lf 3227913))) (node (node (lf 855771900802154638) (lf 107215269593152) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399599773) (lf 9372080991117006307372) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 7674638242969750470664) (lf 15369789603) (lf 15369789603)) (lf 3244349))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 12416524425) (lf 1008900884195442732) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964839618) (lf 1112497969007476748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16174948529) (lf 6936696425724523053070) (lf 16174948529) (lf 16174948529))) (node (node (lf 5704491033) (lf 131951596077067) (lf 5704491033) (lf 5704491033)) (node (lf 97318524493969) (lf 6641584557038233780252) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712209) (lf 1112510064977739808) (lf 1712209) (lf 1712209)) (node (lf 16846119099) (lf 7674638256163890004000) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537051025421) (lf 1026927928967725100) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 837761897721184296) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 13959618640) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 8781641079862801956934) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225564) (lf 1135023667417153620) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 131954280824896) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 114358336749576) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p42641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1824850c6730ccd427e0d4822ea13b030c84dc2d7015d42661cf8168a12f114c3a2509582e641cc076904a8f3321dc3cc5093805601ca848c7110e2e1a9a847c0471ff532d626284bf0cde1824331460f90de21343b7808089c31ecc041447b89ca140427384e9096e12d425985b509c2137426d860f08f6004c8488051009a013c75d8e15196232d475f908b211e064c26080810ede1dc442687e510de212c31f85990bca14c4242508f8b6a423a848c4db09ba35b47588f811efa35a472f804b00920a9c0c9908b010a1dbc426886f211e190a23dc4db09ba16d423d8f811efa397c1538193010a1dbc426849b10de3d5c3218453211f1c0c59d449b8e16126a59dc66f0e91126e15481970c863ecc042447b89b613742da84c1097e12642ab855b167614c423d85610a9a420c24d508da0d62122845c44908b20db2844c4c1210f0ccc19880268f673ecc321449b898212fc24c86d7093639b47c48d91032602043b787710ed621343f2888b0f66212c3c185990e061c2c7b084530e8a1d24306867d1e960a8430386190d4e01cc3948e0706da0e3c19a810b0016300e138824c9677130425f84990dae126c26d84dd180639b475f8f890c1a16d42b78d91097e051483880ad0326030c10a80811e962cec3b782a10b1a21344378642980712fc841460f89b61374272850109ce13a425b84b5096616d427f84c1097e42242db8f1f1e5634146818e89009a126424d85570ab6183c3089087211615bc84686590e4e300c353858d0b1e302c59e8717036942366818d0509ba42341b681470716039c33b8746a11b137471b84c5098212fc1728fa30cd2075433b8ec71e06039c0c082a120ce1794836508b89ba38dc6818d05098a130c298854d0d4e064c39380810ee21f9442585990e061c2c3a287011e1a1054226836ca113136c25f8f891efa3aec0269082a10f02bc32d8aaea10b050403750838c123fea270c4e71eea19bc2705081825a07dc039907f84d20be283ec7030c85138625f84e51ece13a4754907d09c2139c7ba84c50cce19a430786110e4e1cac0268d531aae16d426084bf0932155c2ad86a706da1c542a58749071615ba83ec4e71eea13a41708ea8a0f71d2432e874489c313947b384e91d5201342738f7509fe12fc2708f710b6e3c5c05b907985c202ba83bc84d0f8941d6414884b0a0a12cc2ca507380f206140405071839e07441b64f8b84b23e2a837c5b70a1541b60438fb30c8141ae426886ea0d3137404a5067805612121a1c32d070e0d0a832c6750a2d418e33d8516a0c30d5c1a981e0903b207425e505f8fea208282ec0830a0a416e3b887e510511d7e445875ea0630e2403948aba06222aa82cc77520af22744344397864e05341cb5055864e0e5a829c8ad115541460768154a09f411404147f5913a1fd2826c5490901412e0aa90499f6e1d9a823c08108ea41163b887e50ff9410e3678f8a8fab22b43ea5041828601ba81fc143045140f62a186a6a077109433348318d961abc28e86db206220c281cc6c106893ff60e1834f1ffa1e8281bc257205d20b6452882ca06b38c471784a11c6540ce0be8ec2a06322b4446502f86fe409e36590268f7321f43dc502d8fd622464498890a05704e4814c755112d0d1e1968346a04f09d436d87b910fa22520eec32d07060d0a0ecc1d906c60772812c17d1c311fbe3b4889d0f4d1d5e3ab87eea043408409c478d91261e3243fc83710c321f443047598eb221fc34547c98eb21f241a750238fd61ede44987b690b722b442d50218f1a224c3f5478f86fa09d409c87b910fa1e3a80fc6ef0d4d40763628344a037050c03947918942311a3aac7550f21406619786d30df61a9a809c6cf0baa404a1a0c32d06810d161968344a02f1b9c1cac327072940564568830a02712342ff501188ea041c3fc878590ee1e12807c57f02cd0cfe196833ea01b2c0c5b583b716ed402e1bd837516d5402635f871ca00f100c21d8fc3869e3f0c3f35005834e400e016808ea003115c223836c9fff21ac3fbc88b0fed3e860168fa09ffb224c3e64ffb88d6126a7fcc02d09ba02427fbc29901063fd617a8ff38ed222743df4ff1815a02bc038806f0252108c7f7c38d1f4d3fb616686668ea3020c3b587510fee11da7f5c76d1fd321dc4234fe788c217c423b4fe588c211dc1288fe38ff63f8642687b29fbf0e740e681649fbb0afc04e4fdb89ea14527d7cfaf01053f6627986710a293f5e3858644810701e40414fd581a63f327e9c2711fa3128c7e7c03900b9027603d809c9f9b0ab47d84fcb859602ba7e4c01d002e3f1e13e8070906715543458833114a22023ffc89b0ffd3f1644e875c9f8722b43e44fc1804a0074304849a9f7f04cc0fd4fbd807e02727ddc4f30a293ee63b3877391361dca09dc13b06d93ede44d87929f6b1e5444e87749f6721bc426876e9f6313640484faf849e3eb63b587b191161ec27d5c4f5015d146e26284cb0a25146628c84bf0a353ea62c686b50e19214e42a88528a3b14742aa4fa78daa097c1b64fa588421bec1d54fa389f602ca7d0c4dd09053e7e20281ef08753e7636986611f37098c3094f9986ea0dec5f64f978aba04842b74f95842a06d27c9c3091f2302241594f8f84f609dc1b64f8d86e20ebc21a4f8b8baa17f236cc6cb0db12bbe1b8837915dd) (q (ReplayFast.packedGroup 6 0x172c042870307661d9c3b5889b11161e4c3c187e11de206742bf85ad201e08a429880e9025a041a3f0c4b709661f82862c4e5218713ac7c350ad8a4e1a9a3f0c0ed02b112c630784b10fc1220686186428fc313947ad47a791021a2a258c60f09d613b427284e3096a12cc2588f831f0e3adc791870b031e0a7c218864310d221b444e88770f4e1f8442383d3079e166485681b7020207e2856c39120230b8431b911c90df3e0c24d8e648963170c30784ed09ca12c44378eb7096a0a7c3218869113a1efc3d384e51e46061c21884e3202206dc17b81f9056a446c0998dfea02310c485b90c51bfd21be25a829f0962190c437884d0ede183c2728e65215a3c8a258c60f09da139475b91450e06183c27284df1e46451c2188d811afa13ac7c384e321aa06dc2588f6d202244da258c4e51e4643540db84df228e10c42758f87053e138c25890118afe3bc4170911b224a37fa258c4df09ca16bc25881a11bfe404477850d589ca137c6c08d7d09d63e1c27190d51eda44dc268857f05c202cc00e866f1afa443c33450d589ca137c8a384eb1f0e19bc86a514782de05d42d7857f1de1435627284e3216e37fc6be84eb1f0e12c4268857f05c202cc334801d221d12c626f84e50b5e16a40d085311de203b4258501189c642dc88d81b7056a414417b90d50f2512c62588133094640428a2c60f053e13ac2728f871cca3c8c21890ad0ede213433787c505f209a425a886f0c82450e2f28626a283179413486268c1f183c7ab513f8b2a210c410512190d2227441050eb8eba1e0644e87808c1f183c8759120a27b19ec26a8510a2770d8c22e513788d244dc2d450eba1d6170487584d709c6449a89cc76d0f56080a89bc54f0a8e445a405c893101544d63388510a267222c3c1513191222142897c79311361fca41ac893106944b6237863909a544a631d9128a2571a9c2378239004d44a631c86a6a24f19ec28850eba1d63de2892c13320a207e43c9889b0f4943ae30790eb22431c2c7be511b808202d4057510185c2433a875c4e921d6138c88090e71d62438e85580b721c5440687584df0536183c3818f1f223606dc8809120a247010401480b500e1440621884e91d6205d4828879311361ef43d282f903f209a40968133220237ea88dcf1f09be1c0c88d91219dd606842bf85c30b5d446e2748eb12236439a3d6c7e50f59446e0ba84e3216e37ec07681332236222c3c1911f8676041288dc7c10f2e18dc88f51178c66134a886c66f0e8118ce31a86330d4d44060208029016a01b2875c60f21d6443425b84b5220144363858e5c83ff10c40ff50eb8c1e443488b8f79053e12dc2748eb11cbe172c88d84d10afe43ac77580850ede1d9c426889b0f8a1e4c88fc4e3096e12cc076905102b206dc1c883b305ee0ad488ec293003a02ca88dc703096e12cc2d785a902de067429880851dd603b43b3876b1136222c3c9878302b20ee4085511789b6445a88cd08b0e91445e14f84b51cbe3d9c87d8082a22b08443a2511387220a4a887cfa5052544368878f79053e138c2748f1f1d62397c21890ad0ede21343e282f705f20ad488680af008209c46fd510d896a3c7c72f90ad0ede213443786410bca062c17480e7221a4446234802b0905443e26d829f1e3e397c0c5910d896e12d472f8f67010a43ee3b7884d10de43de2f88640a1cf3de4872c4e71f01183e3078f56a15303b4082460f853e439427184b321ce183c26c80d121ee42a47be886d032a21dc42390fa9f8b3f1443450fba1f6165a87bc0d109b2138c87b460f8c1e3de2885c53b0b3144261c88290a20f08e414951058d221a6c38e51038ba619d428c510189363df287fc4d721ef172428950e5a1ca43da87ec46f0d4d43de14f90f6a1f716d428950f7a1ee3c7a87cc12d00b143de21884b50c8621b443b87e121eb0cec1e950f382660162876c19921da023a3eec89d0fb943c65c083af16e543be1c5845ca1db130c0b350d991361e4c86c8156a0c7174c2719062a0cb135c2e49064a1d7397c0bf8eeaa1d310a417b50e7a14a397a872c1871e3d438e0099078a1c300540b550df89a20a4a86ec5310b313eae02080c11f55436e43b87e08ee31f943b8460f8c1e431e2748eb0a17315242d550ad896e42b2307d0b9036e139c25b90c703963e047ab90a91dd6219c44d879321b6183c72f50db89c612dc25980b721b205ec0ab50d987220b8431b8293003a02ba863d0c71ead414625b84b320a1431e14d84e3096e3c7c854843110d221bc44e884d0f7e1dbc17b82b5218e37ec02080af016a42b472f50d78cde1c9c33447ab90ee1eaa86ac89b0f79434e44d879302ae0b841c890d18c6e0acc147460f82fe183a421c89d1085433e31b8668a17313a47588f572172139c14d84e31f02429472f80b7219b0b8405850cb90be224c45850c9816e42ac00980aca1730a6c27190b9216e37ec863c29b1e3e10c48548869113a1efc862c27105f1430e4368fe90b2d430631b84d2a17313fc17484e31e3e10c485c889d0f7e0bdc15a90bf816242f605990bb8082039a85cc4b510d2190a85bc041016a02b285ac18f0b2d20c608d8830a167010405e80aca1630e44857c637052542b60c58084a15312d48548f56a157137c05b81a7011d42a614f8642a14f41dc41350a5896a1382851c4c5097e) (ReplayFast.packedGroup 6 0x15dc0ab48b38fb622ca8d9c643236312ec2cb51af802e0a328d6c53b08f146ae09a8058a353116c11551a78bf212528d2c8790ca5468e01591a1808e01c28cdcfb70aee466c0aa519f8326021a8cecfb70aee05648cdc00d0f9d46662bb919781da05628cac5f90e3e193a8c9c637232313dc3048666a2e700cc04d51578542020a8aac2b521a1449e06182d709f602c2121c2430e954406019809ca1cb132c14650d789f2013405950c98ed2020a861c36d212b182c1335083857e3ef2836c0030135411e31582bf0ca9404602687f09fe313e402680ac9f2f00cc3b3877301393e3623187ce9f17136c88848ad89f64042452c2cb0165228e0208ff0913f01e4823489d80fa425244dc07920d9224e36b8f96911713948ab488989ca4552443c46122e5221627d90c891071734893487d8c6a435a439c6cf1f1517fe36785fe8c031b3c30045fb8d9e17ea301c6cf0c0517f636785fc88eb118423a447988c211e223bc46108ed0e4e19383928aab1b442aa451d8da2147236ec6cb0db91b6e36586da8e4b1b3439247218d9a1c82391c6cd0e451256231849487330c9c1cc415380fa054a0acc07d02b1055e03e81568927118c249415580fa055204fc07b013d028603d80a0813701ec04d449188c6124242cc4011f19020603c8080810f01e404348559036430a426c4fb2201206e27290e48fe313dc84147db8fe21f6a3d1c7f10f451f96449881a8f97224c3e547538fca1d4a3dac7e50f691e763f2879c8f131f943c4477d8fca1df2409c89d1025004644e80108f5f22743d7481790aa205a41cc855107120be42a882e901f2154407480d90fa20323d3c8a50f4d20fe45288a28faf22943eb479f915a1e7a3f1c84d0fc51d3e445874e9007222c40147cf91361f3a3a5c89b0e9520f644d88728ddb227c376468b91121a2a415c8870d15206e441868a9033221434545d990b217622bcc83f0af1205e41e85788a4b20ac29244bd903212f240ac8170979204e40a84bc8fa3206c25e47cf902612f21a7c7d1069d1f363e7834e8f971f341a7474d8f960d3a008c74d00211d4e3a980108e9f1d3c008474b8e9600427dec4ed00f63ef2833c46920cd402e1bf900a893f11ac24f449788d6125a577c37b15dd1cb6369872c8a5f11b4297448188d2120207bc33301ed3e6e36a8f9a8c271b54309449d88d6127224cc46b0931178e23785e288ff11a423f448788d2121a242c4690909120e23484829f8313dc7e0455d8dae1572171c4fb05c53e862348fa0a31f15c48c6c5310b55462e0619189809a13e47e5504b80f205e4076904b010d0a1e010828702d5461e3fa875ca30b181c35351838cfa1d1a8c0c57f22ff171485c517d89ee134a873c57d21cd42e626d90b8a2f712fc26485aaa2f30b3c1b64879909a21e28bbc5f30bea1a9a8bac23d0209426e27d909aa2d3033c26f9168a2a703548a95173854e17c43a8517180f61d743ba805b013604b40db8226a2cf010c8b3516f888a45b616a831ea2d7033c26f81a722d30ab4049515780f2455a8b0c0c922c1459e022836ca00b18ac32a47bb89b6033c80242c5869e1f3444987bb0589459638185710b51458e7ff8640a2c3137c0d3915f8052023a8aec53122b11d963f28764a2af455c8aa515b89b640128acc553025a15a28abc8210ed202028aac4a50a0d454e0a1807784fa01d603a801300ed454631b82cd0519453e385859685c7012c17180aea29b1af438e514b83a60db2873c57b0d4d430e86190e6a29309fc1b647d3869e1fc43e94795913a1e52883c639220d3fbe2b786271fde18728a3c6270c4a176c309504d88d2136c015904c9d833b047168e1d02ee392a760cec102e6063476c4ec19e16060476051458eba1da644e8768a26f171c2884d339a6234cc1b65125825a4476298856e9f4b04cc02d4877865e3e92423c84710ee1fe2887c01b015943a68748e690306389a874c17f032e3bd2871c70b0c8543662e98518a1ab3fcc17c50d385ba0db2864c72b05ca19a2862c38b227605221d5c32f083e0eaa70cce19031605d40c78e24a14b0b847d14e19a14a065c0c18e18a14b38d40bf8ec492db253c4ba82ef12d9220625a84b30e162202437c32f075521a617086370519217e23484d509011e0e3d581f88c1f10c417b44b78c761a9a258c28909a5021630784e51eb6183c27684e51d6e12c430784eb09ca138c04284b70f06072c7c38ef121c6060c7c1478389c6183c27284b1010a02dc86484eb096e02b4009801b21da43347c281831de512de2588085016e183c27584e509c612dc25a84b30f0606dc0e58f871de2438c14f8f830e16190c86c88668f0712c404280b70c1e13ac27284e301620b843c147e19126217a3c1c4e3016e02b405882b50092012c86484b50966360c6c28f85053e1c2c321886910da227443b87bf108e165c2da82dd06da43a40a2822c810b12c430784e5218a1e0c0db81cb1de20a7c732817f05d212dc259808521a61d9a3e2c637051d1e0e30784e50f8a1e0a3e3c191032a398a3e2c1911cc91e4e3f287c68f071e0c30784e509620a7c3c98f831cca1c2c852479389ca431414f84e3096e39946be8d81214a0214381876f109a172c3e282f7056a02cc02580490cde44623c1c60f0962139414f8783096e12d443747838852139425b8e65214a))) (q (ReplayFast.packedGroup 6 0x1dbc041536f898a130c1cf816b00420a429b6c19301014dae01c8490a6d3417c23a52b1826605c407681070efe1dcc7db92b0a6cf004c00d857f0342134c0b582890129408e1bb9022a6cb0e7c0b5536389f6446a9b0c6ad0db1408e13a902308751bce08981ed02711bc637886f309a54d7e10680a703bd4d762088722a6b707440585359808e1fc29abc4a10a094d5623484db09a54d4e375905490df105443753518d6a164c386534f809a13e4057534d8dc21c8a9a5c0470932158c0375029a0521b6a9a4c407086d4d1e2028436a68b1354888534387e20d0a1d5c15b07554d06202933f86f61b6c99ed02d086d4cee25a88230a0d4ce627485072626027299bc0d301254cd60678092a6670a9c0415331a60a2222997c4270e594cb638185a8a65716ac2d985710e064ca63e788670c854c9e3f088350bfa1a242aa51278ce6449a992c19d264715fc2d553218db640b421a531fa63a416c985531d831a020298dd3090a094c660a2813d06d94c5e8fd875aa62b116c11753138efa20a2988c7cf103d4c3e40f877322e547de07691f6a61b06e404d530b8b6e14123dac7b510e14c263b28828a60f00e493353059006208a981d0570c814c064138506a5ff190497ecfb301054bee82d8082a5f315dc40952f789ca3d5a97ac2f5013e4bce3b987bca5e341dc17c511788d6445a977c77325a54bb643588710ebe1ec43c9824f05f200140f88058a4831b141a051a58c6e49023e8d1a50fa14bae002805c9fa7128c7e952e98dea21ba972c29b25c94b9e2f28fa0a5cb18ac96b929ea5c73f8c12752df81720ab496f52e18eca017296fc2cb012202bc26292dd803a0a327e9cfd325b717c48e952d98c824b5e83587d0a5ab17c423c52d3807e13b404d52d18ab61262967c5f10c8a162c23c52cd84d201d285bd0b70846446a88bc4f7222d4b2e15f809ea593022414648a389f2011c7fd88a309314a9601492a49fbb13bc7ee52c786ea1b6a962c7f90ffa1e143b292c1a582041a560c03909462b02961c5af0b561afc37886a6a583000c02d52bf90a620aa560cfa5230e482255ecaa9157a123456052bd853649ca7e1cfc308694aee31d92129f8b09c414d80591f8a190295cd05724e54ade3be884aa56b06e4277809f2567194c43c877aa56300cc82852af80663e943ae875b0f2a1dcc82852ad837245ca955c2ad01294aa607d8250a54f00b426e92a581960ab404851f780fa118c01f81b9002247da951c02d09ba4a862a48480a53f17c4939529380824a4a8a4c27922914a760a3813f06d94a6e020806f00e2051c09f827921a60db40ea80aaa2f302b48bc80aea5331e24425529788e6275294ac15b0525434e16c90d2a2f3108c8bc5293817e3f2a948c7db0d154a3e0a4928d86a6076a945c6450e064a262e185a8a2eb45d43a55267830a499a943c2e5217d4a16024804b06d9452e0ea914a905f20bc4155267a4ce0202940c06f250201ca941c7d31076155428e85730b2947e62bb81b923f20552940c27d01c549fe33486150cd949f60fd87ab0ef149ee028836ca0a306e4828809aa4f303b40835269a4d21dd293bc03f09da06e40b9927581363ee404052738c561902938c5f90c4549be074816ca4db04cc517526b8066016a934c76920e5499e3b592658ebe3e92931c28d05220974930c41d05cd497e14680170129497601480c9011d496e82291aca4b31e143b65257a2661e5a92ac2390bc5090e121810aa49349247de5253858e0a32928c0bd09f60b8c83890b2a49f02f4926c04120f313ec83c524b8b8a089a84ec4fb213949268648774a48f1b141a3524589260ad42fc8666a4871dc440e489f8946227a920c2e1052548fe2c183a902d548f67c78624a4770a64138922f1f9d48e6041914500b9115602684f901863fc405782cf20e2115491bc145045d48d60e580b2a467160435351278186449c16b82e303a2073c8388f8f08aa0c7a44fc463113d47460bc91d0a4630a647e9922fa28a020a44fc1930a76227a916c4950aa615b2915cfb91f7948160159204a4531dd43b48086a44f17443a452258ba2488e3a492218e8e1bbc396521f815e081c059521d88421bec39647cd90c21f3290dc0ad00920db290cc2390521470e27791c2a42f461c23a5215828601b2909c5450a9a1a9a0a0c57702b104ee0a0813aa4231dc4040520f883a21ba906c7690101482e0968531020d482629d8474a3db47b48ff52078be2472a902c04700dd480e25e879923fd48062e8856ea3ff03b40be8154a3fb1bfc1d541278246049c01351fb8ee6026a8fcc7990ef2026a8fbc775013547d63818644a3e71b0c2a851f1819e0ab48f48017011947be36185f6a3db44bc8d651eb8d4217da8f4c2ad22a1479e3048496a3cb08c485751e3890612042a286c30be61a9a8f0c5e50905477e0978058a3bb0ad404e40a19f6a02828edc253021617942988486a3b3011c01351d78ac21262884c0ed0aee01ec8ea82b5013a1dd43ca8011233208c488451d5851a0a3c11883910e9e1e5c0ac51138462444a8e9d18708ed47460768154a39f050c03a51cd819e47128e5c64123933ffc8d651c78f1221c2801c4dd200547161568ff8a38700cc7ee51c18aa646fe2e8856ca37b154c2b351bb81aa09f418f51b98ae61f928dbc4f9009a46d615a80b282af) (q (ReplayFast.packedGroup 6 0x134c89692ba9fdb18dc3398feca9eb157c24b4fbb8cf23eeaa79c5e508fd53c62bf819d22fd53be0998ad4a9db03449f254eb80561202991c4db25414c3e274930f261547f626f932282c7058c8fe52e3a5c611da9bec4a326f953a6274930aa5c34b843fe54e78cfe1462a72c041017e426a459c299010d19ae20686eb072a22cc39146658cd6132c33254e3832606446f54ec18dce1c3270cce191d810d0e3638342a9c31ab4a6fc37f0db553761c093e2a9731034a5c54db82520782810c11306f240849a354d98faa405a990c6b12641535e02b8274a9ab1aac36d54d386e210daa68c6c10681533e08e81d6a99b1b9c82a54cb8dc21c92a64c4e923f747ec04054c7a0a61c92a62c6db29871c34a60c83f111d19562778654a97f4ccc82292d49f5b3eb4128533f8d564cfaa5ec7190b5d52ee1c2901ca9731bac39254b7807600f43e5524589da491286dd0db0ed9077636381dca96b1d7c02c54b38fee2052a58c8db004d52be0e5819921da023c00d84bf01594e1621193849f6303347d84ff385f23fcc04354ad871a0db2a55c09f25e60bdaa54c18d010d4d8e1709362a94f0bd41bb82f6a94b0abc9df460f852e183aa51c1a101295286293855ca93f15fc9b2549d8e8a1c54a3e549b8e361a9a84cc57f03464262a4cc5c127054ff6138829905f103c6078811302a900d601a93fca92f00d402c5495809a009aa49c0c52705505e14b9416a92304cc1388058a91f470c15f948da5e60bd2a45c0d129130abc0495487855e0252a42c4d901a2023aa41c5b70a1152062528fa49f7f06247df547f871a0a02a3ec70f0d4d51ee2e78512a8f30d9c1405477870e0cfaa3ac6370cd9195632a809c8fbb0e94145415381da1e043ca87dd020a054c0f583cc81f303e40085473855a291aa38c2d7269d4c469888502a5bf0ab496f546f807606ec04d5317a62e016a32ac77b10f219527e6c0d900523f32a36c4f1211d51ae2788512a8d30a2ca33c02102d551960db9463825a16d4116546186762a52a2fc4e90066141c984805ca8bb129444493091f9d516e0dc80ed286d3ec60148fb0a8b305b4010828a9feb0afc7fa8086a13f113c84f5457834a0ac4046545589be06848af41c981e607240b35453870a0cfaa28c2af034a0232a27cfeb010d51369ba936c841708741058ff088f7141c23d850aa897139c7ba54498e1618ac3d95447859602c4265828ea88b0964a21c5d50bfd428627d82d7214151060de9172a87f139c284543d873e0a3aa1dc76b0ebe1d9c3ff803909d6016c8ac8490a87322c43925245807e1dcc3ff924501394b7e05c82cb25be0244009801721ca02ba96fc2cb097e13148d792dea82f10c417c534b80520334278934b282d50de2bb817702a950d6014940aa86700a41578fb0a8634484320542f808202d485bd11b216e4e12a16c54927cd44de26b9136a85713c42e08512a85300e42495427a1ce16a2a12c4b5054e19028c6c16f2319508e26b8882a8434c64116541f8b9a1462a0ec6910aa1506e2e6867b0e9150662e6856ea82f13640668512a423165c908884aa82b036c28c54138d421a44a0984d50aa1504e35086910bb6120c2a8541181ea14ba9c7d38f010d503e08d851c8e431b84390540d89b2457a9dad3b503bd49ee027927aa81713742405409a0b64e9a991c1a12645501e035838d02915016278855ca80700b4243531ba636016aa00c8930acd4ffe01c84a300b54ff601b87c8a7f70c0c146517d88d645f29fcc04d09f212628f3c4f723cd4fde1888626a7eb0cec52453f38cfe189a9f8c4e70a0d4fbe9828506a7db06e40a953eb89da4df29f4c4e90a094f9e26d847ea7cb137c0d38092a7c71abc36d53bf89be06ac04a415981da4efc0ac53e1865a4f849f18bb107762c429f1d3e107720edc58f53e1865e0cb45de8ba107922c4a9e5c32f065a4f2a5e0c7150e912e8e5d18bc117620ebc5de4ba3a7c22ed41dc8ba2a7c30ecc1e08ba0a7bf21dc33453dd823a07829edd1d327ad4f66229822aa7af129c02d53d589d202729e9c66f0c4d4f4616d82df06d94f3e0d493cd8e3216b29e5c1a908a61c641fc53c98be6181492a53c78ed220842835029a05204e27f1c4771fc6094a9e2c033007e36829e1c6090c494f060928026a77f1e643b68086a77b134426486d50da619b29ddc6c706894ee687387150a9616b29dbc7150d8616b29dac423083e42ba457c83f115d408e20182ef04ae408a9d9c54b21cd213e829884ea7630bbc12b9006a75f13a428353ada0be141a963c6b1258d4eae3ea88a0a753413c23a53a789ca141a9d2c6d50da6198a9d1c03300b94e8626884c3012a005c1485301809e3fea3a8c4610ea1306e17b808520ee4c025fcc7731f792fc660d8bf907722fc29cfd16700e544d62799134a73b14c49cc539b8c56139c3e751fb806647ec3b353998c82179424253978542190a9cac1810aee05529c9c029019201ba9c8c19326da4e3e7f58594a71b4dcc250938b90421fd490445b3807e124a2d6c5ad098616ca957c171255d4ad615f92b4a713136428a5387898a0a4a9c2c06f00e2097494e538389ea144a9c0c1ab0562024a9bfc77110f51ece3d98086a6fb00fc248537b8056228a9bcc70b0b3147fe2bb91fe908f211c2cc53778f3a212a9bad05b0a114dce250930aa6e3) (ReplayFast.packedGroup 6 0x2d42fb83450be20a6c5488a8106760abc6974ae5a236527457295c6a50f0a7c8714ae5a236527457287fd0eca1fec7f0906b1e864044a958f251c0209c42f8829b2b45446e943949d0052010457287fb20d6569c6899087098e54ac88d82e11b05569e9439123293a09e40208029016a01bc1c682692b4e42da943d49d1cc942fe27d82e1217e0104add81d503a60acc8a4839f0526005c11b9286a93b129c250949d2b5637eaadfc5772b8556aea4e84a715ca1fec83590111bc654ac703549da93a56fcad595bf0942397aadfc4f9293a42dc5729011251f390c3fd906b2a5639b2572c471251e0d7c1a8835d0d2a1a8ca4e8c811a2633ccadf8c4f0bee0a040a482710be204cc57255bf8d461a541968471008202d401490872112457c2fb92d50be226b429d833b2b7e35d2a4ec4a70942317c351869508e20104a4e8c7d016a00a484385f72b7b17c446e549d808211ac843802919194a3e947949d2b7a571a994c62b2651572e1c891e4a4bf137c0d582af24bd57267f094f78ebe53daae3cf79094637faae2c00b0215570e0bb8594ab83006c26f81a1201e028c047559fab3e170c3878715207a47f2a51c4df294556f6a4e80412b7a02d40149123216e01bc134827904fe569e25f84cb09f6024414a80b5008204fcad3929cab7f06ac7ad55a79e86569c11890d30526107c05555a7ab4e3e1a84ac237212956f6a4e8e64a5cb118497255bb808213ec17086371f460a340e981d5002e08dc8a49287a50e01caadcc2792b6f182c31253cd8346170c9e655b580fa15dca4195b3a736207aad8c827290556be079816ca93b1284253928f293a37eaad6c1a10afe16c2a4ed28f293a56ae05a8029216e12fc048829509f6132c891827f04f209a4020806f094204fc94e8f3d008212847c090d30156107c14982312b4f17c4a9587b5049d5276250928f1cbd4a1e0a3929d22964a1a947d28f293a569c7a155a9a0d61912ad3d0111f0e37fc79182710be20a6ca9595a590d61d7c3d895a3849e001487953a1ab460be2870c2af073e067c9b793a121c20252ad1d0570f7d56860d0857f02d1567e26f81a12b3b170c9d9549da51e13e485b8e64a51f129ca4e8da7251e378aacdc5c323f94a3e2539011009a13e424c8ffb1c0e18ac27385f90ab6375c96a952b0a62219c835883d104e194ca418509056a380c2da90d70ade47f49475599883e076aacbc5f105361902a4ec4f9216e390c27c90b7009a3fec30686070bf21264acb84e70c5638dc96a952b0aae14c4433906b107a209c329864f2906142415a871f1cd216d485f856f253a1064a4e559789f242dc8088e6cab235644a955595834616b285bc041016a00a485b5593907a1ef2ac8c653107a219aac7d3b30b561c6c87353b38b5e4ecc2d6558d85a602c420c831c9d8b05e40c281931d89562e099805eab13062cac05587889e0ff2ac2c04b22f1127e36a86d7009a127aac1c1cb02d156060c981911e1555fe78781971e514116043904508e955f606182d303a202aaabdc5771b8d44be904912f23fd4bee97d8506aaf3139c2728f20aaef1b5424f557589ce13947bf55738aee3bc2ab8c5970b3612cc2398504aadf0ccc197816aaadb128428350db89424e9a1e6c08721b60f32887c19d0396443c807556b8b9a1442919c583246555a60bc8080a41f0a44907828c8a1711d482f850aaacf00840b25565a6ea020290dd0712435558e36b812906d9558636a861eaabf13d49495449855251229d8c377276147de27691f6a0a305c482851f982ee47e28cec07d2339466e03e919aa04307ac810536789be4d9a9b9c4e526e54f6e25393da82b305e40ac53418d564d0224dc07909354df6276937caabb1ab436d535f88464d7a2ecc4670bb114962328524aab71354a7d54af816e52baaacc4072995515e06794568b6713b42d95433819a50ca9e4c63927914f3e2e593cea703137c9c0533789b24cda9a9c40d26a546660be9198a2c7458c23b41dd87ce0772a05c02d2815500e26e9402a4ab18e492a53bb870e4eea9a1c6c12685555eaa98506aaab1d2c3ad805caaa7417c23b555189e244daaa7c41705cd551606b9544aa9b18ac329553d854e54f2aa5c0d91f8d5526166943caa8f0cac1938140a07740ec331554589e243faaa1d25b26d955063818646aa7f170c2b3553d86520c94128518d88ea4634040553b8056419c2b080728f5344cc3d455398a764b52a9bc32b064a14ec0855069805a41a2a9ac133020954ce26e911098070ca41928c02aa6314c4084552f86520c94126552d89ca1294a14549989ae5262a95c29b253d54a62bf81a30b61140e82f85029fbf066c7ef552785560e6c164828aaa4b0e6c147542b89ae50aaa91c61b0a29548615f8ff6aa3f06d4523551da53a01caa8dc2a12a33520c82d94a8a083010405e9040aa2f07448a4551580563f1aa89c269049d54462788498aa1f22443ec550d804a0a32a85c4a11fcd5036066940caa1300a415680cb0119541e0b384c9015954160199170aa0721442dd55018a624ea2a7fc75911421c3287ec46d21f912c6258816aa58302e484d50758b6e129c29d81330f13062483a87650f124b0293cc17124f150c6a188888a9fb09c4a2e54fb89e21452a7cc84320ae165425d8640a9ef0164002824ea577003c127512d88d2)))) (q (q (ReplayFast.packedGroup 6 0x1fc8ab876f10f21e5c07395ab009a13e47fd934f202217e415a8e072bbb139caa655ab8f2e42ac85fc4a1094e37ea3cbc0f10f2e455c3b7906b217e12d4acb50bfa2ae1da4410876b0fee1dbc83582a10a1216d4a9584f900823fec3069011093e36442f892d50c8e14c42b78703293a4a723cbc04101e2455c3b7906b054242ac250807f1ad235b4acb952b097618a47c082e1217e3e8c3cb8eea902f03bc0768816aa0f17949e95409a1161744a0455018bf2194aa57c1a90b5951f61f58a82a8131d243a386ef0e5a4cbc21290d6a4af4c6411451ed87060db28b1c1d11a424522885d5010add42ae44380f0a0970cbc19890ae8f4750240414797836e412a2eac531240103c62ea91630f361e8c77885d501e2458caf280b70f461e5c6ff84a31ef23fc40db8f830be215dc8f64797abca02dc85593e509be17140d38019052a0abc6ff8f5b09463de427c8ff1269e06dc14284d30ae21e5a866d25702152ac6a3e85508f37541ca5740f18f4617548b180b70f3603c455880132a0e02b476684fb2b552ac607885d522c61e8ca578ecd156256aa078c5d522c602dc3cd87a303c6025c8858013015602b427d8f432bba03c486655dd816e17140d382272a7e051409e8d831b0a434a885c5d522c602dc3d190ab156243342bb94511eb6060c3858fe70ff23fa488550978ba2425a866cf852a7e3d02558c5d522c602dc3cd84fb21991e6e2ea9163016e1e8c0e5879b1d9a2ac40098fe70ff641aca9590791de52ac60e58ab12b5754fc7794ab18396333466881cf03a202dc27d82e326320b8431b907928a21744845801d045e0a4c43e83aa8f371e6c3d195ab15623d0aad5c0130baa57c48b1479b8baa458c3d195ab0f352aae6c08d7d20e11e6e8558f828f2f03b40bd833b02aa1e6c3cb812d155556460cd84d102d1493609787d2a2c739943d1c5d508c21e8c8b184a709424934ac880291bc5564605b94af208242ac6de8ddd1bc201f402684f920224d3c7fd957b1bca57ec15a85f90c561f42926d24d0942129c05b95dd002600a4afd8dfb09f24d3c7fd82b50bf2381c3159590a6ef57fc9bb91feabbb493425380b708c252bc82090ab2bf65772926c4a709424932846d08d0c8d458e2ea87a3016e580499d95f32a0e11847a58ed11fce17c431587f322c656ec14a93e51e8d541e0098015016e072c0cc9506ac0302dcaf795f3a67642ac7a380b728a23cb47f385f1054a57caaffc5770a7605f42ca55fd8fe64822afdc4e71c0d493605b924d05c24d3c6fd55dda8a237b47038dc71c060a7c03e85772bb957e62c68474abef0a7cafac70b0c8d57ce385942eabe302dc83c479b82f603b4113822f036e10a40aa879b0f2e1f8c89983d302161c0c29885acabdf004c83c55e580524102926c0b724991e8e2ea95e5094e12843d155ed839e57ae8a4813b00e91e8e72f804d09f23fec6d380bd028642cc306807504fe1e8aaf4c1cb073e22b2af3c2e10ccd4fbe9f7936aabcb4cec72155e38e16060c2cb55e189f23fea224c44904590ff61fe828307f1575638c874895cb09e4ab1856c8f47323c64690708bab2b942ea95d50f45071e15281330676061c0e38fe4a15305d4099833b21511e8e3d18f42a5d73ffc32248578e0616b23d1c5391bfd071e005810481e348243fc8fe90f0a1fcc7db853b02fa03b42bb912f2332041c2ca80f10816071c2de87a310ad4b8e31584eb0f9d20ce31584eb102514e67f385f1053609c43fe92e30eca4baa299c5390a6620ca962c133241214ec0c492c4abbf0a7caeec70b26511f0e3d587c2abab1754572933b2baa576eae184e71e95566e298959aa0fb14c426f81a10afe025483e85b0abb34e2c2834817902e20aaaead33b2baa40447818f3d2baf17c401c813327b5575699d8de2aba70d9c0a4507d852a41f2ae8c7150b5156ee03e95ba879f0e441e755cf853e5736385958b8c56190a8d9c29f0e16063c8d95265911200e46414a7b886229ea88dc8230ebe562a641d2651045175657285d52b9a320c68b8fe722361feaae6c5d515ca4cec69255c3ab46141aa3ac71d0e854d8e27d86d30daa0b84a3a45d58baa3d0c2ea8ae52b864d8c558cab10c563e1aae1c5d51cc94a3e2f286228bab2b942ea928eab7715dc9cd55ab836e44baa9fc62b156150be3fd90b7a0d6191a55ac5f12a7d03ce0798026956317c414d91628bab00a405a804100de04fc2ea8ab1285e12fc27d8091052a17c48b1862b1e952ac623886950d46421c2fb85f113d117568918029016a010485b88d509c612fc843809122920a542ea4aad8b6e3d1a1f6c38507da0cfa555d133020917561348507155e209c30d861920ee2aac5588aad05ea4d842ea82b504b62234055885b084e17f43268ab4a14f429c17a50b7805202d402090b711aa421aad3c04121494a3e572928f09ca55b4ad1c8210fea3f9a947ce5f008211ac94780b50052421c451528f95ca3f9c9ac928ea6773f9c2f8829b0fee4cec8b1553f8c56458a8dbc1b7236d07fe0ba81fea93b344486b8419084e1d12688c425082e1d12572cae51a22127c625cc4b18a6128c6ae4c4b894e1284625449f89f2127a688cae50dae34446418d170be2446c3fd91ad25aa35e4298953ea23741aca9593631b09344636b86d50082127434c868d06b211c42508c7f1a22) (q (ReplayFast.packedGroup 6 0x3fa43c2853b225e03b4aff81b728c6041ab61c2310e9554460239510ad831704b5fc0d90a314d5e2729356ad7b3afc9ac8eb0ad7707dc082568f830a5a3aa34c39f28d15ae633f9550ad6f13c428856b5ad3201148a356b38612189a653cca5194e1a9ab58c4e71d7d5abe11b829285a34e9416856ad8bca583ab55c5c122f644dab54c4ed1ead5a9e0dc943683e707a40f99316ad4b40b421e56a38b664fac9698fbd04b6410c43f940e85a30db4168831f2d2f106c33442d185a25a5ab50c5e52d3f09f4b3b569d8d02507ab4dc2c9087e0c5ab4cc6d50c49575622895d4ad2f0b541b653af8ed220849d756958ce60b3418d56939f7a5a4615a967ca93f068ca4f568f83223732b46c0c72c255a2e7c7831a8a47148ca7f568989e23feaa33c39f287a0a2c2689466896315fc25856879f1e189a8f6c32d23d95a1616690aead0719fc28a52678066499ab1ec0830ed220843b3877309d258f4b40d17327d307b49f450cf859a433ab3fc7ff0ecd59f633e96748fdf07ec3f78080acf719f430f56798596435ab3bc67d0c4d59d62288318ace713a4410881f10461da43b9875f010245cc0f2926aace319f4228831ca4d313b401f9269013959ae08e81488f2f1e5cb35867d0ba2427422d87470e921bbc0619223243a4cbcabe80b1003a132c14951bb88b619f48dd54758d1a1a5c3699474acdf0cbc198829282ff065c0bf8eeeacdb19f418e566b85961e5a822c7032089427684e801d05ae4d8c893832f215d59a61b08612a4b7496c8cf56678c823ffc23c52fda5fa191a87dc0830c5643ea66fccdd19be0db281cc3fb20720fd2b32c2cd05560c62b31c2ab22a136d6b0f8db4a16f42dc3b756618bee188ab2fc33b1621597600e801700dd596e25e8fe90b315966023849c8e371c4c38d90e70d4e150c2ab917b0a5e006c24c5657ab76219ab2ac60724a9594e2e2814301aa427ab28c5c909ae16bab27c1911eb54c5e0199316ac9b1b4c332564b82f239daad9d5b327e1592615a96478bf25772a57c5c5295d5916196832f07e9590e1558316ac8319fc86c563f8be250bc7f3563d81064514935563b8da61d1ab1cc7030f654476117811d04553ab62f295428f2f454c756911d054e174433e96192c72380431585f108b6020c3b7906b0f2d58e633e845b08e258646298c4f0ba22cecb1c87470dde09dc3958f8f263215bc2b686bf0a4e04a4353822d04720c248a856378cfa13dc30496372602589c7c7511d9d5a19f422d88870942447415380830ede41ac2e887490e06562c70356398ba24726b168748a23b0a9c33e845b08e2020c3b587f7239209dc13d85d108e22cec3a386d30e5658e462392d526324472b1cc6090fe2187493d86bd0d4617da8e4c67d08b617448e48b3aac6f19f49e15635a63246fab19d23302d958c63818748a6d34da4283562f89d24beaa24c197289158ae8a98db89d5b58ac75682a7006619f422d847101061dac3af85d10e9258b41348059025a15bc8df86bf0a4e1542b16ceb90d7a189a8e4ceb90d7a4f4a756c8870946129cb15961b08b63ad42e885f1054e472475645d5825a1752b15c2a70b9619f422d8bc12c3611c4041876f0ed641ac3af87f7110e129c2518ead00663ae41348059025a15bcb14c53125a9589e16a872b0cc93ae631386250bb617da756c67d1d5a1d2438185f10c8a18acb0f8eb8ac4b116cb11c7470e92588637784250e59587e27b86091fd958762f88644a31b1da43fa918cac3719f4b0cc5d32829585e26384c10a2d40f62a5903c8b8f135c2e39134ac2b013424c50458b5216bc298816f2089584e33d941eac231b34367864eac1f19ec313560d8852080ab05c49f1ac912de1499107096d4eb627393acab2b139c97d4aab8e3256523cbd1f50e9103c63cb8f4301e2455c3b7906b2a562aaab03c64f2be71c7c3a24aab8f2e2aac7c352218ba21d1a555d011155542ce229819b04512b96845922122312aae3cb8f791fa62aac3cb8dfe95572b940a180bd0f2e03c48208075002a09a413c827f249e2aac1508143017a010485980ab056a581cb0595f3010d582e0b7822508520bcc3df9609a0ae54aab03c4c90be2581c043876f0ed63f843fb825308f246b42988f850b8a0cec8bd81a91eb5581e0b7817902ce3bca572cae50f2e03c480891572be71dbc83595f295cb2b943cb8f22ac0315742b54ae581e2455c3b7906b0f2e2b94ad395f295cb03c48ab876d0f561dbc835879715ca0614af9812d036e07ec0fc85b5085236046be866f0e8e56e4395929cabe754ac7c34ae581e21e5c2f895431f06170c57251638afe05b2855c1eb05ed1e5e85584a70f2e378c3cb80412be613e424f84990ab6580405e81432166458c03a560181e21e5cb008f031e9658163159603a0e61dbc83582a721ed580680895f3a15612843cb8f3cabe31af42fb4ae58ada15bc09494a08f2f03c485584a1094e01e4230879703c62b94af8804d09f23fec2fc82a122ae1dbc3b3876920d621e441090112bf61424703862b27365774321864f0dca0af42c4884f8e4a213c2dd55f181e242ac25384a10f2e37ec572c0bd028601d41348ae5269e56ae15a8ff695cb09a40a180bd00820a848ab876f0ed241ac83b882105ea0ad405780ab09c613ec0e885090b6a09fc572952b1add1e5e07890ab094e) (ReplayFast.packedGroup 6 0x1dbc3b496151ff621e441085f90c1a1424aee864f0b6a0ad438f90d70252317c800918295d700bc273862b20b62bacb848e5120e606148c3876f0ed23d948358879104214242da867d2baa3d34154889b0c86179438196daae13129c5954aeb95d6368c72b560383123952a34c249048a49ca6d1c133009a13e4273862b20e606143b7876d0ed221e43d588210a1216d47fd85f92bba193c15a871f21ae06dc0fc842923052bae25384e70a0e20843fa88230ebe04cc02f8269228611da017c62b20b600bc72d96031ec500be05f862b005e368cb018df095af17c444d402f805e399238dc2ab28d100be05f802f0e363db42f895431f051c6e56b871b1ed922960fd81b711491c6e153849f009a13e405f88871ff6181c23590872c2a155c389855b20e61db43d581330e360b2c15590d703b60d4c21f839b02920fdc2f8901d15d51c6e24f804d09f23fec303846b210e58542ad8185026618340d1970904f60aac38d4ad79eb6593c15480810ede1dac7f0913302660cec33e844700163eb48a0824c8e3713e4b0a849f2e162b5c2da85610e3616b2b85cafd2e16015c0fd570b89f2585402681b71fe202cc17d830315fa2c5402b81ef15ae158c58c54638aae518ab84d14b06da0b4c0595707a002488ab82d58b20d6209c44457038bca50c2b80d5bb103d15e63e98578adff128444354318c5650c2b7ec2a72b29469e8d38624acf709a4b3d47b58f6a0942b7dc2b11ff15bd6298940aa0b74b7c82d546381ea518ab6ac7030e815396b6a876aa65b439c99651878b6e513282dd05b08e253948c356a58cfa575230fc5f904d2187aa72d05b232b1284595505ba0b65394b6f96a5054e12948ca56a5adbe1294b7a91958912192433e96a51c5a465419d8beead4b0eb4174845118122ffc1bd96a50db95bd625284eb25f55b7e25280392dbd539679194e51cc946be23f8485098a46bab74c2cb05560e7c145568f8a92170c33e856f0ace04840a483530716488aa72d6e920b60a9c099818500f200e427584630c92021c3b3876b0ffe1d7c899805904d245d40748469091202fc33e96990c4e18948a385f906ce0d540258261092a0524013855308fa15aa8cac3470d8a465282dd6e920b65392417c82f0a8146561a3833f070a187c34883550c25416e2758463017e416cb478c271b3630946d296f5232a0a5416595b51b320e7ca1e96f9851656c6262863b002e478a8cac4eb2b6218ac83588792b1649cc38185e508a219f48ca8742adeb36946cd84eb1b3e0a94385958b20d656c2b47c0bf2dea5a3ab7bd0910e915bd61538dd70c56061404387b30ed25ace3818821287e16d4228867d0e915a3e05f81b52d1e0a9c043876f20d649cc2f2867d14ae5acc58d505b817e369c2a4807909b613ac231862b054e5bcc0b7932b0b6a416ab79c2a7010e5bc63b796efa0d649ccb76c5e5285949be0db926eadd70e441e856e9adce461c72b96e31e2d5b9e05f8df4adcb1294b7056e3894a4c1ab70c2a70f455b7e7d2930927e15b6e3a09195a32a1872b6cc4a3260d539605f8dfe946729dca3b8a328bb308d42ec5187adb2461cb4680bf1ba6128c44394e4a30f5a3496f80bf2db6128c01c8fe7230e3e92b6ec2ab28795b6e2f8862b1b460a9c0c2889aadb35a347b656d78562067c99b51438cfa450ab64c1952abf1c2c2cd54e5a5be38ca0e3cfe70ff21e142f881c6a8d315fc0d19468a75b1b041a341fd8056410205fc0bf03f90b3e433927283fb0b3c0fe8d56a2f34b7c73642cf859e02fe05f80412a290b3e16781fd29ca3dd2167c2cf008245e4949c4690056421a8bcc1fd1aa5447e264816c979f17948884b6392de09244bf42cfa5be0b3a223c187223d0c6e5d38b6304922f3a167d153017e0104a8a81fd1cae010405f827d00ea01c400a84470cfa010405f8147027e45e426496c9253a0b3c055831b063e076c1f583d702d5111e315867d017e0104a8a82a704fa01d40a3813f22f2132cb64929d059e02ac22386270bca226c0c29580a0b7020c82d943ea3130cec1284fad83220cec7d68086a1cb448493950358cfa488a0fed2df03f9099e155828e83fb099ca7281fd1cd9099e8a9955f04fa099a595d3ad1fcd099e05f96d700ea051c09f804100e2005c0fe847125260b2c8c490e5099602ac81a82ab2cde0a4cb309477083e0db40ed826702b65b642508b2b1eb55b667248b2b8be20cec0c38b2d0c2a2caab6bc0bf1f92439414a8ab4adab1fdc23c56d3836a059ab68c5b71c6d5b3e2b28074ad9b139c73656cba8ee01d2b64c041017e0b4c0558419063d3b660bc8ed8ac870b2cb2156c7823a076a872d293059643920fec8872abe07f2966d29d2599526e00582508e271c4ca4d41fd859607f2b30c6d50d1a1a64b3041fd817e07f40208fc9015e132cac4c2ab051907f605f9189059607f405f915308e2010405780ab099619f422353b7a6ea020a223c27d00ea04fc7e4831f088e0a4c2e1862703b6056c9db8eb883fb02fc8a9804129ca0b2c05780ab099619f4ac481b704fa01d40968fc908e20c6c18f829508520a4c313921d0bca58b43a085b5010e1dbc3b6906b0f5607f479184a124e63c82ac4d64f2b0256240c684a11ea95b160c881791b7d57fe0198fa4a8c7150c29747dd85921f72836c1b920da50da897d2090ff2))) (q (ReplayFast.packedGroup 6 0x40340448a6a94bf29ac1248a8c94bb12ec2cc408b9a4233ec0458d0294b74e9ca4187a5ae2632aa187c469005a421a045ccb101160a9c04587a502e6021c59884e903721d9c3b9809b00620014969876910421dac3fb93711fc20d6c1af814b03ae437c01590df061e019c52e830b14c50c3e35186950bee0cb41878a5f14c2092452d430f8d461a542fb832d061e2d545a9824916990c3e86f8065061e0c3456f8b59287e458c6ac93591a81458e2f892d5020209425acc1f716b1437e198833321be458c1878947004d458e4619086a1bf24cc8434b318f4a06e404581732992317a412c4a52c791e9604587a5166200fc66c84e92e1e05bc04387670ed21dcc410882501352cc6153808a948713a42529673275e14140f980808f4b33643d2808b2e1e05bc83987691042317c27494c9104b06dc59c94831b111e9604587a50ece4cca3d2c82514862cc459c91b7198611c43d2969e96730cbc199916296630d6c1af81de948720943b9808b09d20cbc1998cc72e1e15fc0d1816d1a5a41cc0db82a90ede026c835803125263504b42929f1add20966b480472526022c2748825230e3532412c5f100fe0d6c198835f065e0ccc412970f036a077c0b684d105560a42412d54319a91e9635186950bed022e35186950f4a323452188250116032c01491d9166200c401f9293210e17dcade8d40966300a48ec8d6909d21dcc04d81b716625c4441087f52a164a9c6614b31865e0ccc0b684c32549022e3d28c8d14862cc441284e906620ccc59c819f21be00c401f8033188e30ec2358027005a022ca308c3ea1bf1dcc198832f0666026c04e81b7056a3e9686f816c96731e946468a43166220943b984e906620cbc6168033013a0ad40d882b105152cc6b878cd5185a2cc483a8cc29663335434f8695065e0cb4801906905620c3438e8cbf0e16063c5988b2f075e2ce2412ca43191a1e94274875b0efe207c4209719104a5c3ca418cd4904b05bc4128cd518ae067c0198d311f4a04cc2538d4d281614c419d810c904b33642db816f06b60d7c1978333033e5c6ca0585310b2a15c4412571b9aa616dc83a853b0a8230eab8cc81f0fe6290c64687a500524764b88970f033e4a9cb8c884109d2354c2db938d0a7615046965719ae323582b88c02923b2032c66a8cc726e6330ca1bcff920060ac40d84a43991a1e94b0a8cd89463137c952482583be05b23d2c4e9037228c44128c8702ee15dc57c8c252e2216dc352835f0f4a207c42081fb287e16540968c910a624d64b00482586b60d7c0a581d7037213a40768a43286e1e644129482948706e42748a430ee64ab49698c571ac24f5e01491d8948705c40dc814b0eb61fcc9eb8c57019600a48ec8a431ac206c41588ff92e33542c6a653d7806604cc95893d70a62502c6a6571789d2520a57cc4e9037245cc569c773103e520a518c35b06be052c0eb8c8d09be5c5c0dc8ad3254a0d441af832d029228c40998c3b055a2be2569c17103720d441af80cb0292032c1968ad301122be40658331065e30ec1458133060a2b7a57cc33b054a2d4a569c32d15f22b4c099833b18755c5e198832f065a4e040d582b107ea0c0c1455715903e50fab42c331065e5a12b89c4a1209a3282b88c7731f6e41b2b87c35b06be0cbc199968f83be0592977d2ef0ecd51863518695065a0cec15285f10bee2ea2983c70b28c133ee9838d02997305bc0c9817919f62bd465c53079a425c3c9835679a6da1db43d596791f7d4c1e98384ff202200bc6c85307a60e5a3c2528d68ad1f13fcb47570d9f661912b47d68f2e194c1e6b49307017e317a983d30719191e463c88c3f094a35023c8c4a70f215c3e96f8d20ad1f0cc4197968eae1b02fc632905b188d5a3e16b90aea3b30cc4199846b23b158560d08af4aabf010494951b7808e4a4a6d1c6b71d812bde07691f895eb15fcab74aeb811206d2573c16321ad2b5e1538901a66623fe7d9927280030004003939a905b129c4434541831e557a169c2a90c8908062a08ff0805f080482d802f05a6397c05f84e70c92461cb478f7c84030804169802f017e369c2738649017e461cb478e028a830c1486b4201805e0b4c6d18133009a13e424f84e70c5602fcb0a8ffb0bf220b4a1f88ff104e20a40c4817110f21eb4aee864f056a435c0db8201085213e4b0a81290e3e01347fd849f0c9202fc2a08c871c4a07547c78aea905b150441648ffa87e209c41487ad10f207ec8db95dc905b16dc73445418ab611c42c28ad7285a15242da85630c2a185c57a943f15ee23fc4808ae7103e1abc9cd837f0db6147c447882d0a812b5e303855715ad0b4e05f82d31bfd5c2e406881885a70b4c73256db8d8a1a9a575c67d009a13e47fd86070c1a58542ad85572db6158c5755679836e59e2169c2d320b63de2452cf8f228d0b4e839876d0f560614099802f009a13e445284f92c2a155c2ad804d1ff6181c24f8649017e16d456b8f8328923d6c228867d05a52b5e23484db285a15242fa8ad6adb70db43138743071e17d4848834695d7127c80082d3a4461d1c169842721ad2b5e2b7814906a2439c35386f10b5100be017905b017e2bac6fa84e70c5602fcb6d8da120e606148c387691bf2208428485b50cfa57546f482a915ad5b6eb6d80bf1b4d5b6e02684f9093e139c31580bf20e6) (q (ReplayFast.packedGroup 6 0x15fc8b880db1e5a46349188f56a31b13c4a115171a2e2128c87f84f11ead45c601985c909ae46348b8942b2d51443e27a80c5221d5c8e26b857f0b9216ac0e495450286150cb90c55d0ad95c7e3cb8f50aa930aacaa4571d805601bab8dc0d70cf643629eec3d90521108e21193dcae33007400b8070ae2748ac8ab57118be2496ab87c417084608b2b79c42305cd40e6407889688830d4c220841d20715396a728086a91b0a6c71d52c3a91a02722f0c46b034215fc2e0946309a64d9c96185e11ff555a60609498a3a30abc8345049a3a24124ab45673816e456aadec0b528a953be0cc925ca9931794a015495a5be03c2a44c2a90322226aa1dc2bf05ed509607880e0a75f030c82d53a78bf24952836c7950ee641b29c6c0471ff6185c0385381835652229b8c1a529114cc61c89198a36716dca4188211086415c8d9531f81a63eea979c531287549c60dc92d2a4cb021c3b7876d20d63fa48d8d1b10c8948360649002a3bb07ac9a3411f823a047c0564e1d9c9605f470e51b78ee647728b1c0af084602b286fc6eb072942ee0c080808a5b1294272931e824b033c9c040f78a5a049407b5087855a4cd2825c5c3297936360348d489a634cc4a964cfbad0a364265bc5d50b3111ee15380690f2e58bc650959526664bec3d18cb70ede1da4652906b10421fc4a12847b00264782676c04d2bc133963ca8154994f13a48804c3382f2483260dca6118512fd625393f12626470a5f6c03123b92d661388ff696ab0cc4199846b29292d4e0ce8af496a315748df4b358a622cce0a19200964f02fc0784b03806a1f9a56cc32f065a0ac456c4af1865e0ccc0cc816495c313740cc915e95bf154c09691be95b3113c1fa4ad5856a412a552c33b16b9022e1af855c810b0a54165828a80d3022c03491570ed220845528085153b222462f409f8c524d52042ca9d013e021404582e909fe2a94073934f1ad12a9604582e909fe027c078955f1aa52a76045806922ae1dbc43c82e909fe027c07886a30d2a0ad47fb8269153a557c2fb82e11ab249c4aee4a9d811601a415a8ff704e2455c3b782a120ee0bdc3b4882105d213fc04f80f1186630fc1708a8909ce50fca4181f52de6315a530c331065e469204fc08501160cc4197809f056a298463482bf215e3242530ccb1013e0ad40458331065e0afc15090af2cde342431484c509a2020c274876f0ed241ac41086410c86520c28487031b1a16d42d485490be2356204fcd0301160ba43d2829500d232c42748a610106027c3b7876920ee208417b81ef0a1129863ba877b0ee61da483b881f010e0bdc0fa850880d30214646406380d2018c01340a589f63e8c85d80b0810b02146a986a30d2a021404580a527ae29842fb82e909fe03c41ad83510f4a0abc22e8a5f065e0cb469685f108622fb45fa8adf1539298604580a527ae33b452fc4a12675296e272938c814b296c15780a494b7296c052c08b05d202943d24a5b8116021452d8a5f05d20d6c1a8845d06ba0a0414a8aa504e20cbc1968a6714d20ebc5304aa59a522a7e253933a94bf0ba41ad835108ba0d7414086a30d2a0cb46198c3b0862297c2fb8a9c94b7022c27f808505d2039454f808901e2296a551c3bf16d12a7e04582e909fe02940724a5b86be0d440a4835d05d20a046728c3f04e2296c0998d4d15aa58540b88cc2814b0d441ae808b05d20a0404284ff06be03c46728c3f053609c40a4813315c1021627f808b05d202940424a97833e5c3a535c4a524c9296e0c494ee814b0c3c15780a500821e961ae835b06620cbc14582910c6e0b9a051c0a303da079459940a395e207a456c40858116340c174835b06a21174187803109ba13fc1ae8331065e2c0c314863714d6028c9eb804105ce0a2c14a80850f4a296c4109057179e190252dd483254636323d2c4ff010a1a8c34f86950d4a1e9415f8bcf194e49cc835882714b5028e04584310c6e134417484ff06ba0d440528295050a0a0453080a3151309c463240a3811610c414a835106ba0ba41408a6109fe028c0728a89057e09c461440a388620c3c351835d065e0cb4026861301462a245468a9715422a7c1dc864d15461cbc55240a388620a541a8835d05d20a04530830f065e0ccc051808902da10c41968271185a05d419d8b2694d72c0c31b86290116340c18782e909fe34f459a80a5052a29aa052c30f06620cbc7fc828b014a0392535cc3b011629ac13882bf28ba32740268d2c966b34f418782e906ba0d6c198832f27ae01046968c9d05ce420c1458775052a415c97386409607022c68182e906b60d4422e830f006213fc198832f05220a4c14a82b5160629ac9eb8041010a327404e8773103e520c8268d3094d7022c01882e909fe0d741a88c3b050209c453582f528ba1f04696875f009a016464e81eb09d24bd2581c331065e0a4c1488295061e0ba41ae835108622c0c1408a6108620cc41978293056a00c4138860f0f7e1ef482b8773166a4f546144b35865e0cc4148829505260cb417080a518ca297c9394b03856a2c0a598d2f30c1d2c0e187804127ae00c43d2c43109fe1a8c34f86950d4a183c60d80850f7a41dc3b98827013a520c3d28ca694d70d6c1a8845d065e0ccc5b08a6b16ee022407280a3160605945a8814d197d2b7e1db808916692986197832d16c2) (ReplayFast.packedGroup 6 0x3c34153964989c257f6381958d88b619f491352f7a59e3d4426e8e4d21363a7c01984b11eb613a497b80830ece1dcc04e82b52bc2428c7ab52cfa1363a7c9678e4d09be56347ae5245a48a57f2ac6c4b11eb6129ca38c4e92bb14b3e258882d1eb5426e9678f6109623d6ca388e4d105a3d44ac68f2d21364bdc0268f572bc312943d1558d89623d6c8ab876910422224a4ad0111ead51c625884dd292a3d4298dd09b00920b5c339958d2d154b3e98d92cf1c994c6e2588f5b09ba137c7a88f5d094e12c47ad84e72bb14b3e2588f5b09ce20b47a884db1eba461c78692cf26363cb29f4c8210b1250fa98dc4b11eb6462cb728f56a59f0a8495d52bd89f65caa7e0c6170cc92386019809b27d249aa37fc6ff1bda4af47b0862b09623d6c2738f2d1f823d4433e88e311c24b3c24193230bca3d7497b864110ce21c483595bb0ee2209c76d808329063934786819920054bde14a82a71ff23932967c4b11eb600b47269333054e13843b787670ed241ac3e788210c8214242f28589285a3d7295ecded0dfe3cb42588f5b1a7634dc95e84a52e3d4af66f686ff1e5a3f047a884b11eb6471472682a725f6587c97b4fc189623d6c2538b2b1fce3d843fb88231112141c7ab84e928e23a7a37fcded09623d6c37f8a9f1ea11bfe6f686ff1c9a12c47ad82e91a7634dc15080830ece1da43b9882111123d5c95d8f610fe23f048f39011002600c474f8483090213a404e85f50a4e0ad4159863305194aee2588f5b01061da441088891eae1d9c3b9876f10f2470c74f804d269e5924af0515ba0223d8237fc6ff20063fe4786829502de00b42588f5b1a7634dc95191e31eba06c47d084810b6e160c2f28531225a53e427188210a111bfe7fc8295200612c47ad8ded22b606647ae8edb00fa15dc95e8f571f42179437f87f104e23d84273862b24e6219c43587cf0f624aea37fc4b11eb6013474f84e90062007401684810a8a3e8436182951a7634dc8f1827125860ad415f84b71ec21bfc88b52bd896253f47ad505989ca129498d4cb5a4e641648414515819a1452258ccb50962393496784f509e613c474f8f611eae420c3ba9057257a54ac7a852bda59e48ae7d085e5257912c696784b11eba48ac6f68cb509ea13cc74f8f6123861dd43b4936c996b32d444153978c564e5ab20d1110056179424086450a622972915ccb5259e12c47ae85cd226a3d84441971b09ea13c47868e9f1eae4c7488cc2bf245532d6b208f610ce2136472684d51ea2131425f92cf096234ec69b96130b9a455c3b396a92e3603146f68e9f2e663d5c3f88609196a013c028861d0e4e453488c573389464912b54c4d91c9a4b3c26a8f512c26455c3b5875f2c823d8415082e92d5237b406e90111eae128c7e887512e6309a4b5656a989b23934967961322ae1d9c3ff87730b9a59047b08671098a12fc1748d3b1a6e03049ac95b91d3e3d5cb54803f1f7a0ad486886670cd210842fc922da53a48b2b20c67b259e136472696130c560a84286915709c21dbc381906b20ee49cc2f2907f8e92583c214907ea59f12c47ae8f2d2c363c34b4e80d3018e03647268e9f1bda01e498e876f0ece1dac83587f72c82131426a850f1ea2118444384a31eae5cbc7b0862b09de1f3c15392ceae5f18248c882ff0c495906b208f612e5b13cc441571fac6e3d5ab20cf2d2d3a03646f680d31c9a031c74f84b11eba586c786931d0ece1dcc27792ad1db600cc04d81b70ed644cc3af818d00f2220c0da84c909e204cc0b38f5700b203a42319174aa8b13c4441547b8a8a1202887c02d1fa930ce26a947a8963443c78696411bda4584726972d09625c7c79644b1a21e3c34b208ded22c23934aa28f5701ae17242588edb09ae43fca4984f31d3e3d848418c330ee95cb6b20904d1bd959068878f0d2c82036c79680c51d3e12c476d80d11c9a30cc3ba91c31ec21724b94c4d722695906b948e9f221e3c342e484b11db641947b096411ea2456c28c8e4d0cfe05e479682a71feb09c47fa5641a21e3c348328f612e523a7c2588edb2e5a39340bc80810ece1dcc8e196411e5941962799064ae5b443c78693e52e523a7cb9682ad1e595cb68e19609ac121dd2b95d0790c6e0b8400e801f09a602c40b190aeae53443c786972789ae1724a4957258a624caab86c4ef2595443e2588edb28aa3a7c0dc81e303b205c4b868e4d035a242c2e084b11db606e40b884d7113a49dc2b88f570b5e13c4aa8910f09a55c362588edb25463d44a1184f11eae5c346f69723819a584ab86c4a3255d1e0e3c18778a8ab13d4a115171819a5152258c57f09ae17042588f510a924a8c23f85a91c9a1794381942309e63d8431582a72e1a4cca258c5c1231a3d5c2588f0d09ae5c8c8fe8e4d2db237b4b9291370a26036479691710ce23d82b92c5c12e4646347ab84b11e1a47f472696d91bda13d42798e9f1ec25c948395723a31a3d5c2588f0d0a62508c27a84f31d3e3d84b918e4d030a5b640408ded2e4b1d9c3b990831e5a5b0633f96c0ae4746347ab84b11e1a0684a068ded242f128c099921724d545c6b6c90731bda1d9c060877321063a7a887c6290e061ecc150867f1e5912c60ce9181033a135c7a897231bda443c72680d1290a024c00a8019096213c41568f571fa63cb2887c19d2e4637b48878e9f1ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x368a8eec37923b9228e5aa88a2a82b078c82d509585565a6a16dc2db21294d9e00f9366a08f13bc8234d3789e634da571c0bb15c52b860648ae095b3069456c531f89b24c7a65cc1851971437e20690dea7331604a31537baabe4dea9afc0132b814bde31b9548a5c70dfca6a52cb823a4d7a679c06919e544260be9108a3ab01f48ea4153830e054a91bc67f2829475e2e6946aa3270664a42515984e2455c7d7876b000a52d288dc7270cc5421622d92269ffb0354a8a4ad389ca2b4c8414f61a426480256fd36b15be016a7aec54922b13d5e07680109ea31dcc3ff96a29e5b0ad48c94f0d81a6584a74fc459246d393623192e29a77060427781b923361d9c98e4d3788d213548604bcfa71e1dbc298906b273112c625886ff9eb6446c7ae86ff1e1a2f3c7268f2d1d3e34d627491868dff3cb474f8d351ec21bfc9ac8f57007e3ff47a8911b1eba12c47ad84e9179e393469d8d3722a6050c9b687670ee61ffc9e48fbd0cde46fc90082b50aa6484c86884950df617e43324f2d9ffa3d4437f8f2d209a3d72796cd371a761bfc69a8f611ffa3d4401590851e1a02fc79684b11eb62f3c72691d70ede1db43b4906b1fd220840c694830b6e12cc25a85950a620a849cc50858082494405e9084a3af1bfc05f8f2d179e455c726511b8dfe3ff48268f509ffb2f3c7268d351ec21bfc2588f5b26b25bfc7ab4d35979e39341538bcf1c9a1bfc69a8f2d01061dbc13e906b1db719f431385e524e534d637f84b11eb62f3c7268d3505361e8c7a8862b08c601e404184e10ece1da49cd8821209a50fc2c48f5c8f4712843d14d35979e3934150862b0dfe3d5c69a8f51008e12c47ad82e909ce01e415991570ede1da43b884e120d62084939943f0bca444483384bf09b63fec24c8f5d0ac21624849881d0c32261269cd11120ce12fc8eb4d358dfe2f3c72684b11eb634d469c8b2705424b2c74f4bcf8dfe2f3c74f80b509622c9c7a88ff9052a13747ad8ffd0082139c88885e522352f3e2588f5b1ffa34d469c8edb052a4bdc7968bcf1ea24b2e15f807b09ce54ac972886710d621c48358773107a1fdc3c988271fba4b2c82392d505ee529ca1f84070b0e07bca5b9502979f13747fe92f71e5a0afc2588f5b1db60a5437f8bcf0ee620f47ee90832bba00140188f570bf24444a7585e5093a49cc2b0886b21261ec4a894bcf90ce2f3c93952f7855a3b6e7fe86ff005212c47ad8edb1eba4bdc7fc80911ea212fc2f88b2b09423d5c8d08047271a3fec30c8ac6a5ef12c47ad8ffd0c56139c37f80c901963c3479694830536208482b959724e63d442f295329db712c47ad8ffd09ce1bfc01484df22c2024404a8f0d019605bc0d08f2d1db60a6c15f80ed03724bd4a5592cb0eea1dcc82b8781103e51a4b5d8508a0db2084836881ea2371bfca1a971d0a62050c97b8f0c9ffb3d8437f93591ffa3d4426e80290902446c78680c902861514037804316a1446e7b086ff26b23d5c2588f5b09ca3ff47a884dd0052120429891110bca446c796829b25ef1bfc2588f5b209a3d742db818922db520ca7c8820a2371bfc7fe92a71ea1426e94e906fa00245b27fec4b11eb61bfc5938e9f26b23d5ca8584a10fe64cec3ff8f2d0b6619cc13e88e18bf218921bec40f06fa095c0978ffc8f131e840e146ff8dfe12c47ad909b1c9a1e247a88ae31d3e13a44704ae3817203c2470cded0f123d442588f5b094e426c72686ff0a723f9c79687f30ffa1fdc06780b90ee61d944118f0d11c23a7a3c4cae31ec2426c72686ff1bda12c47ad8d3b1a6e1374016906f1d3e13a401987891e1a033c796911b094a3e84a058f570d86151427b91e304e20a6c319911725861be415a927ea23712c47ad909b1c9a1bfc3c48f0d019e3cb46f6906f1d3e13a428388230ebe09c49d14789a136393483784b10dfe078c072911b005a37b42588f5b2646502c7ae81330a6216dc3c4511b95c63d8484d8e4d0dfe37b42588f5b1a7634dc2528fa128163d5c2fa85450ce618ccb97506f95c63d846f684b11eb641bc2529494a0df12c47ad86ff2136393405b8f0d005a446c83793231eb9446e6f686ff2136393405b8f0d01723cb4138911a95c74bdc74f84b10dfe426c72680b901e23d4479680b71e1a3d6c6f6827128ba3d5c01684b11eb64c8c7d0940b19da4fe47ae81330c2e157c2b085b715c54bde84d8e4d0dfe37b4b458f5125ee3c340678f2d23861dd4915d05724555a2e6f684b12e123d6a97bcded006612c47ad84e721363934951940b1eba14c4a4181890266208441190570f021d7c086946900b14b3e283930924d5426e153909aa2b717e4851c2690c49426e37f84b11eb637b4041876910421d9c3b9876f20d601fc4448f57213620b47a890a31e1a037c017915aa14712c47ad86ff1bda34ec69b80c31d3e13a4019809d056a428c7b095fd2b15428e3f886732146004c8c892bb8c6a478a84dc08300fe1bfc25880e10ed220846f68f5b11123d5c0268f2d01ce1dbc43c906b0fe233b47b085f909ce18ac9cb943f2bba193c38185b5056a1c7c88a90d68dff37b42588f5b0dfe131484d8e9f09d200cc9678f5109ba393497b8f2d0542455cb178767094a1dcc95d8f57013a3d8415a866f23214bde9678f5109ba393426d8f5d21363a7c2588f5b09d24bdc7b0862b230e) (q (ReplayFast.packedGroup 6 0x1f5482992c717d21cbc5f34be9a02e2e6a5f1c42900d2078c337835d06b60d441af832f065a2c045f48b8107f22f8c5fd8d3297c710a4197806903c62fa42e5869f06b62f8a5fdc32f00d216442e88b7897d30dc43978b8316fe540c9a44be7a9722e72551c32f065a2f9c1d88aa297cf0cbc1968aff075e2c025f1c72d0e892f7e01f84ed057e4b0a5eec5910e192e2e5c3872f0d625d6c5c54bdb865e0cb439a873b173e2e045b98b9b18324b1a5ebc32f065a2dac1dc8b7697ab0cbc19690f1065e0cb41d983c116d12f36593955f1a912f2e0d29002977f0ad43b993d4977b09c45ddc4e925852ee66898c811ab65c4c65448578ede2c74835853110ae191a31ac7f10026479c26286350902120c2939176976f129c123945e972f103c08987c896f7129c5824b6580664f6a5a4c4c50c76478a5a3cde1032636725a2c18511fd2cfe234846f0bed2c768278478962f11b423484c10b5e1542589c70121f9098e1c3901d04c52c2623485f6960f5304bb4466b8c9a19aa564c6af0db12aee59f8b430b1a2d2a559cbd32c0638ba457cec5115e38940b88e3494fb387c0be8e5484c74eec1314a79831240ca528c0c1164d0fa62f88e5484c751dc1f383e504c60e1c583814907aa5dcc53c8e6904c651dc1f383e507d229f41c38b0704c60524a3b83e707ca0f54bac8a7907d2294455d8ab32ede296255dc63d0e7e30442c98b44915f062481246b582fa386a1eac0290119098e1c3821f02920154bac94072ee651dc1f383d507d20eb4311862704c60c5439a873f115e2c2435a8c0f048e2b2235acb13162e2aec6098bfb183e1ad458e4abb8d562aec5bd86d9164753047604abb8d560dfc36d888f107e2aecbb48be2962f305460e8b9717ce1abc55d4b138c7a2c4c6068b9b17d2305c17584731e652c4e356824717022e7c36c972b11192c26584863d048e2c3a584cb09168e2d2459186ab1577095c175902e915f189c39a83e507ce0f541f483ad15760d143548b13162e2d945dd8bdb17ba1b9cbb4840d115d2d9635686d9111e20fc3568b65179a5da45db4b65911a1f543568b65178e2ef45ef847326a605c478a4b65911e20fcbb493510dc22efa58bcbd717962ee45ea8b650d6a164c373837f298929e6bb9947707ca0f9c1ea83e9075a0e1c53c821f054e501c0a497590c4e0c5458b4bd38326061478a4b178852189c39a8b17032601fc0c28f151e022f24041867101821dbc7948e8720ee50ea5e4c0e7164e038a53cd47707d20f9c1f28a7914fa064c52c863d14a929f65438a470b2629f25cac419082e2c7a5c8c2a72e212e3e251888694f351dc1d683e907aa0f941538a78950317a43ac4a7995022a1c5428a790d66229c44886d8963301540a44b0788a651da582c4e9259d29461f383e914a12aee58c8b0515762f4a582c5930b222f22564cb07159216442c68b04960f2e445ca858f161d2b265c78b069577163c5e64a79950e29e454286ab1d812ace55d8ac908e62acabbac029277d5dce2e1947707ce0fa49dd85ac915f22bc392558581c601840594ab786d25612528cab714a15dc67938e6902e63bd2bb7c1891c5d5db625392fa909f1b84209884e872f102c1cb576b8826532abb4c3bb1d8144c636c91310b752c8648d8026963f01040554b1dae5622847604b1396422c4cbad8b1c962f2c7c58b8b2116262c7457e86b52e562234a6f48ab91561b62bb3c88d2ecb414ca6557639eb6379c2528f4caec330649b0575f80420a4abaec57f0b5140e681c84aaaeb71b6460cc8ab2971303e607858f0b223052607cc0f0b2630627a7c06b0c453b0e7a78ec31e2a05d47714f4f9e9e3b540bb8f069d87063c0c18ec2958b061c7934ab782de2adc56250e9832a3d6a5c7cb8f0b262e5276cc4c1099a16aa70ed0e91c3a064c76c4e1da1d238726e8d05b1ba138c671c905b1c6147b6309862284c7105c36a826323d95a3eb4781d6aeb3419c0a457578b2616444fb4ab78b26164455b57558cfa1d02ba9c2a90e162c7aba8c70b24c929465628a530b1a2942562ca591576163c5624b418e16065429d8b4096332c6458f858d162d5d3e7fd855cade7097405396f2ae9b0e34a03806b28f10b3eadd82ceae97050c0239392ae9355241d480212c655d1e393884cae8b1354441574389ea220aba0c4d9110544e698e818d22715cfe00b91e8ae2f13a40dc809b0ee6207cb8b54ad805202d404842e389f60104171806f00e2458c08f94acad875b0c149573d859a1f12a72c5f129c9526e19d949b02155cee12e82e68ea70ca41958752a25f05f489748ff91fe021a8d8c84320ae46c2b9cc68f0d3617dab9bc36106a60a02b9ac2af05195cce274906d29d1228e05a88a2ae5f19c4aa85715a7365c52b95c7d521bd4396872943ea0b300e482c524b8286492ab8fc5f115ad539615394e4ae3b0f0499056bb852600840b656a980ea01c4b51c04525394aee26292baad37119c11a874a9f47094c02b810485cb0b947d145818b0616048bb568b870a5342ae0c32d070a0db221ec40b202d10e621e834908715556111845caa930ea425b55138992132c3805503a05a4b1aa6ac3552ba552d6023802b240a01c42b086172cb152562318039094a55528afc0b522bd3f3e1388fcea90b00aca31c04700e53a7e2e88e9e8a2b136428a4da38772) (ReplayFast.packedGroup 6 0x1dd21fac1a52915018e33d806286470afc27792c280c7018c6be42f3810645147e8406386ba0bcc1a8866f0c32186c140835d06b6102413483f500c622a41918c7321f6343a191c3230fb6102c3758c68881718ac191808309c21dbc3b3906b20ee21e420547db9942548463c406380d257941ae835b05ce1a54352806922c21544198832f06660a4c267806324011bae000952a881725944ac43f586ba0d6c1fa8d590813557c88882e7098a59ba1facd2706ba0d6c198832f01e20b9c99d82930942132c8478d6e85e719bc1fa87db05e6102420580f12abe3562205c35d06b60cc419782e712a63244041876f20d60a4c31484c50c82179488895971ab1102603484090dd6244c9f88821103e1da43b9840a92270c8c4db8773107a244c9eb93f11042209c3b4905720ee020cac5896518d126de40f93f092272ad465090831a811bae3758068881301a420486eb817a473a204c06906ba0d6c19182e70812219c43887730ee2102c0008ca1094232949eb80830dd50006273862b10ce20f4b0888710f261dcc15f90471fba0bdca538407000252dc37494388817102c0418c691fba00c4949440986460cc419792732b1617944a9891301061dbc3b3907710f22594204895892cb139c31596110ee60afc8238fdd05ee529c3708407296e50e24acd52b1941254e2058068922749cc2f28331065e54ac63c8409a70e4442179c66f0fb60fd4179835d06b61024173827118ca30a44a988670ece244c0418c2492a70afc198832f0ee620f47ee90832bba00c462385f90526132c7fd4913a4e654ac2f28fa1187d102633787db07ea0bcc0788a89081209c431584e700d219bc612915709c21dbc3b4870320d621e44109273287e17942da891319da17e432795dd0e3e0ad43a290d704224d3a489c6a306ba47b2204c4e700d21e6c05b8271185a30fc03e9673061e3fe462b82af009a15dc2048c470e16118c99448a981e2354a3edc3f505e61f6c1388c4e8fb71f6c5e68ca88fb719bc1fa8d8306ba0d6c04b82e70fb635d427782bf00f622a48268d4891531a8c34a8331065e0cb4238952b0be24b942fb886b17c215c414987f70676131496a8f5b0a621c6494447db8cde360c1fa87db005200ac6408b911a911f6e31582bf012e481c6a491d91ab62ee484195330eea179495c440b8192473a204c27118750fd633782f31a260fd41d68d270d3e1a5419684090816346c38e870b032a1c2619d8b2e881718ac03484e7065a2bd42e58cbb00fa03b40bd840b09be1c24ac5886b22660cec489972502151c2626f8af5197605ec076832d0e0616b42d785310ae21c243bf833b02151c260bd807d1f6e4e6c8cb83b91225102e57a8cbb02f60eb463987b30e060acc9f044098cde0bcc68983f5075a349c3158069065e0cb40b784091a36069c2058c730f661c0c384833b17462e8439a8bb32eb62eba204c3ad00d21a7c34a832d0b0a1c2c38e958b10ce21c43b8919f18e6066465d95bb067626da1facd271a2618ac03481e318420c8c25893cb08a6346c1fa816f034a066c6398cbb0aee467c44d81590ece1eccadd86b30dce119c23287a70fd2223c21c94e113b90fd6693832f065a0fd2179c66f065e0cb41798d271a2601a420484b12796114c68d87db07eb0fe41fa87032b1621c43b882af233e31ca3edc4b10c5601a40f18c21064605bc0d2819b18e632ec2bb919f113605643b387b32b761acc373846708ca254c3d387e908711026179869f0d2a0eb420487db0816346c38e870b1151102e6898069034e0aca179c66f0d3e1a541968d7d00d2078c179840b075a1f6c15981a70e3a2f544548bd70e161cd439f820906762dd45b6884f169d22a65ea8bdb17111f6e197832d16be2d741d783b917b62d82375cc6901e231e2205c0690dd61f6c9e5840b1b220ad415f8cb109ce01a40cd81a50d2a1a9407888a91a9a31e466185510aee01e48ab944d09c21d9c2c68959273522a6034819b034a0cc419782932abe05bc03484cb098a487c009804d1152315c6168c25188e15dc03e91571c9a1d9a454d45d18fa478444d47db856a01a469e82bf193a03c4b378d290996557c90f8c3b009a1f6a375c6eb1fee01a41ae835b06a20d7c69e8c7709ce069c0cc8d33197e15dc03e92e51a5200b4187803125863274aaf8b5518761f6ea2e8d2c8dd73fdc205816f00d24f2c0d2819b08a6321c6488c6b09ce01f42bb806903c60bd43df87bd20ae204c8cd864312a64d044b2440b80d20cc419786290c5634f40d282932b563242179c66f06620cbc20482f30c5218ac69e829305220ad41578ff719211026197832d154640345ed840907720eec57f4409865e0cb45b483c916010bce197832d17c60bcc5bb8b6916021cd439d873f17062dfc5c08b790dc21ac4963859129850bce5f186eb0fb62dac45484090816103417987bf20ae1e543218b71170e1cd45ce4b718dce4b1c447883f073247fc6d14b6b8e762e2a454cbe30dd61f6c4549017171122a639a90df202e2e7a3edc7d90fb6224445492c7170e1cec5c38b0d17361cfc6d1859117251bae1968b6b15fe1cd439d873f16ea2dc45b98b6d0dd610343558591072a4eac3864be380d2078c197832d17c62da42008b7106f62fa621b8be78fd6224436e4be380d2078c1b88be3080210dc3f587e71122))) (q (ReplayFast.packedGroup 6 0x1d42036c06d055e01b460884cf0982009400c8b41a7ba02523d1c06d08a23042036cc11099e1304012801900da30045fe8e0927f60242036ce7f181e39f414f87a31c1201b44bb47a3853e1e8a036ce7d1cfe304c6078c1108d23a0426684c108de00947f385f70ff61b0c35e906b2a563a2c60b845d00da02242d88b411d0d305e20a8417215d01b660984691d020a7c2f28c0f1822006400f838b071201b46d6833b04e23f8a609cc111826307473f8c17054a25fc5fe845d07060cec4d64c1d9822133c26080250032307473e8c011c120ac4048809506060f641494c1d982630442668023053625fc1f583d7055e248c0b58e0902f23b1a60bcc11099e009460ac415082e0a4a608cc151d0a304c6078c1108d23a042378c171cfa0a6cb1f8c1d1c12307c50c89870bee0abc3628e7f078226c260fcc0f08d23a0460a8e85182e39f47f387fb20d654ac3388e8a983b303c23488871d01305e00c8c011faa382260acc151cfa304c60784691d0211dc3fb8823004a300470491e927e23a2a60acc0f08d24cec7404c1388d217c47404c0f88d23a042358e830982131c6074c0d856a21f2600c4691d02300444347a388d23a042358e830982131c3d18c0c982311a4740846b1d06130426389cd181f12846064bfd88d23a046008bfc981b220c7424c0188d23a042358e830032007c25084a31d0a552c6d64bfd910e0ab47044bfb897618fa5b0c341070a0e0c5b04bf389ca12949854bf1833e0ac48344be389be02525f0c54727cd2f6e12d864d20852f5e090974e97ab10640ef4bb988064cfa5d9c4d508fd2e8e2749504974309f45cfc2ad2d290356339827d01aa45bc09d4b9d8a6253ca5cdc2a124e621c43b8915697270a6c5c5c271291d2e26252923a970f519402c4b83817a4dea5c0c3a505923e921cbc6e7072d2dfe1c4825d05012de689f850896ef33943ba42418482042a5bac28d051e08e41d0921296e7458c0ed4b71a3a64e8a308c0510c223fea5b6c589272d2dae06e961296d31364aa24b5f819a13647ec4b5d8cde2aba5a9c4d52e592d3e065943696971c2cb1f4b39a8be4ce42838b0504d609cc40f87730136103c08982c4960313ec98d4affa70a02b257ac6ab29892b661bd8abb83ce4d1a54ed58501cd2a5e1bd81f5267a4f8a544c21d15d527760ad80a703b126de09593c092a70f8c97448a984fa46823f7c531299104ee09d8045008657aa09dc06f00e209e409d47bb89d2139c70b478f88f6014c6a946a5894650a2351c0d3271111ee23d8d210d46034c031941e8d471a8c4438c8c8d470d743518c5f094635a2351c47b00c65544351835d00a61a541a886a506be05242a894188d47348423d80db00c643622b4c62b09de207223dcd7d1a4201a43cb847b13ba01a40298d2115b25a1415694611a7911ee69080690f2e0d7423d9709184911ee034835d00a63484351869f0d2a033c1568ad90bee4f9438e970900c60cbc1968c3b0be22fc21aec0530d2a3484031827d1d710cce06c8fba80a734840428052861f14c48334085810a454c3dd40858056217c03180d90a3209f4b67405398be021469080632c320c3c0298d02861f0d441af814880a734840298085061e32e41af835b03be0d741af8d21010a0c3c1ad805303be1354031832f066616d428884e3099205b423d931d0ece32c466c8773255911ee04285691b110d761ae813308f515a603186a506be170489b8549280a15a223dc7ef196236240dc8b3919b10d7698e876d1fd20d74298941886bb063419783330b2a15c42bb816d19b10c3e26a8063061d0216690835d06620cbc0428d2100a60d746be806901061da4410918b153a35a21aecd210f760d745a9805308f62d4c3c788a9089e0aacb2248a980c61a7c34a871d2bfa2d2a3c7c0810ede41ac03f819b12a657f4544447b832636221aecd210f76014c6be847b0f1e26dc1ae88a9094a05e466349b782f2064c66a435d86ba0d6c1a8835f02f24ccc1539323285a1dbc00985e520d61fc49398cde915305e4616478f9a42014c45489b70f1e362403f8953264650b400985e50fe22a5a3c7cd2100a611ec45489b70f1e315c2528d608f1f3484029807f08f602043b388a912a61dac89987730ede3f840f18079157630a46168c3b188e118c01f92d301da0cec3a581bf020a08cca16878f0bca094a55dc4a51a5a331ca1680ed067617947d14a9791fe3642454c44f065e0cb454b870311512a5e02980810ede41ac02982a71513562c67d49b780a601fc4a980810ede41ac1ae835b06a20d7c4db8cbf0e16562cb428cde936f15dc34f85850d2a1c74040876d1fd2018c197832d2bfa48442cc85b5096214c455d8acf17e62ff41d7821b18011eee0348d7c861f031c7ed40539512323496f87bb061e13741ae835f254a014a3ddc02d06620cbc9eb8b550f760ab48e28fd50516313c6548cf3060626dc5518ccc936f1a7c34a832f065a585454b871d136e3d6a551d6f525611eee031869f0d2a0cb40678ad90f76556c38e8d75260e3d6a544cc8d239a01a24eed685192126de1528ba280c719ec4db867d1a2601a40318295054e0a9463984b1034a114cb2249b78536018a4a9c2a712a525660678ff892a70a9463b49139f2e020a454c2ab07ed1f6e2c48e4c80c719f4031440b89464bcc9d44409a606) (q (ReplayFast.packedGroup 6 0x24fa212c4250cba5cea510c48d144141b61f980251f45105e26784c7082e5a5a830c019003e01c410f8072a09f11a48155033899e5432815c2a72919409670e88c0987f286431e8a2894fb30fc53e465b88de11ac32d8f9a96c72d8c12282471359403600c801f20353fce057821101653f8e20a82929fb71b4c37790fc9fab11a46f9846908d63dac2528f649fa3006400f92809a0713346814fbb8c2e54727dcc925091a247a7d2c25f0c253e8e1f182909f2f1b1c1a34ee7934a0ee44de4d61a52e273a4b8c4cf1ac10ed61da8971078e272a1dac3b50772262a771d477119931e62db8c789da7130400c94869d8b41b4a414e8591a623a41e088cc9cf7002c1264e4ba6320e3a162c143272504d601c84a324121fcc3fe87730ffe1d947de92d30b66017402d840f0226096409a82c49c3f011c24c4d839c4605f47314d61804a0a42681c02302ce0f7c0b64ce59a06061c672452f802600542ab852f09921262341c6830e49356ebaf816a9ab3502c7d085310bca42342cc4d4d89f60b8408c4d4185be18dc149828d07360aca69ec02b2d511ad661f86b51c812f7635586e117b934ce1a98355014e0b9c32487209a5b1064104845c9a4f40b46544d1b882e0c0c689c21f21dd2fae1e283bf17d5343e000958a9a07560467281951c6933ee37a871c869b1aac99f86db069a40aa672cce5030a06247254ce5ab0238b2079c04301e5337e06393ae99b3044c20287c896ff0bf45bf4cd5a9b22232666c37b0db9331e2d3900892a7056c20f895299870fbcb454cbb870240aa65cc389060e1172654c40308690f961c183e508b92b6612c82748d0b046c56c837b0fd6224441a868495c74f1c04346858aaa1a1436d41c18702557208cd2850165026604c8119038123b647689150202247247ac10301fe23d20a6c14d03d23b1a53cc8af15c629e478a81711dc5329601090ae972f1b3c12d8b96992b22349634c9397fe302c1d98bf699030ac47d84c7d8546020a63cc4e920da142263bc29d096130ce8e182bf09de4aca16dc2db2a3930b6218818b1fe530a6015885e9843254c14946598dae15b22d6c4c90986144a205c453244d05e627493b681b705bc0c281791d8e102c61f80db2d8a1c6432c8c211b7a455c2e2876b0b5a1fdcb144c218e321e5c32ccdc10a9252ba28dc5cb2979036e06d818502f2454c76340db987e036c0c281791d8e06440b7851b01e219625d1c4bf0992412a32cc5c509621c642298143237e40fc3a2842729b5146e28d8c3f030a05e4763819102de172c8ab87670ee6050c82691bf24023b54293871908a640fc32c8ab78252157232cc143207e08bc0db80bd1ce65c3477384f70e92423c32c87448e274dd48ab451b830a05e47638c3f0f1e05bc0c884b10a363b242bdd3330ed61fdcb1493ce8a3732f42e584db0056444424085f30bea151c87387130b5d11568e781cf2a2d036e205818502f23b1c0c9807f02de036c70e8dc501ae050c2e78075045e09a4214844f1d9e0a6486a915681b7102c0c281791d8e05bc2e484d701b6115461696c5185e31a428d80c522ae36ac3b788790af65ca46e4457b8c560afc5cd84ef0ca617949d3451b89ae1724a358dc3292643fc6d584f322ae44646e4445581ae17240a1924b2ad208bc20c94db0ad9036e26b818502f23b1c2e4840b032205bc3c780db01ae11542588cbd028631a403a965d0a36146430c861b0bc511563cb904d2ca63b5206dcdbd01b61e5c55b8dc0881706140bc8ec7032205bc61f857b08aa102cb938e708817135c2e49727192a324c634840b1cde036c3cb8e73156f45fc2648c3288171a6c34886a122ae1dbc83582a11926325426b85c9184244d47398e7b272e102c93987031cea17945d1965088ab15ec61f8455030a05e4763819102de592c7ad85c519a2333461480c3089e1e5c84f822b223a3b840a2917f20e2132455b4c2999a233340788c288af730fc22a818502f23b1c0c8816f0af63d6c63b8ecd279e455c3b587f70a62152496a8ee098ef33446668797185330a47704c69a766563c2a187128af730fc0c281791d8e05bc63485c922fe15242bd857d2d56018c639cc2118d71b5c2b34c6982de06440bc81851d8e30fc26b85c918d231ac764829904e2523c89a8ee698d705e461f81851d8e172426b9135266605e43b7876b1fc21fdcb8f8ed3053209c42f892d50206094a634c5c901b612c4227822b036e50ac3cb933325de3b7a62bc6d70daa125a623d1571f723f7222ac455187f05e40c98ef488ab064422a84b0985345fc2bd857d184111560c281791d8e11542a493ce984345dca164c1f89b615ec2be917708fe153c5d14c1d8532456222ac17908aa129c7724bb78bf233b25d1c4c909a2439c30385e3003a3fea22ac18502f23b1c2e2845509fe015403f8179030a3b1c60e80e102de2e8c1508ec91cde13a4a8287f5176e11da5d1c4ff00aa01fc60e80e101061da45d18e6f153e39ca60ec4ff01e23b9222ac18502f23b1c0b782e90f1e0aac38c844f244e561c22a8673110e5bf47734455889e129c2528cc51dbe1714a57854b08aa4eec1a290610451304e87385470c664d52608c35706a6077a600c58d1b452ff608e84271f4d1e8e1c6856c8ea30a9419d9273238e042a036c4691d02303c60985e50f4639f40368e090542) (ReplayFast.packedGroup 6 0x24439788eb11d2234c1f988e70d824d0c462871d117a235c36f8cf329b9163e2c780250046006400f94b111d20ba40ee88dd119a0cb43608fdb2305237647488d311ce0dec0ee92c711321d5c7cf88591186233c4a988c103ea0efc21c458f91ca23742c781dd0e5e30644bd861916c62f5a70cc8cb258e1b6c35789a897af23a40ee846d003e131c4648953045a232c5eb88e71186235c74288d896c707741f8968a92f738640ee88dd0b1e23a4267802512f64d0c1168953052125ee70c81dd08de11a4af88b62926726244bc893312f63a161bd88309c3307742c783f3056533ce203929291db0a0c4cb48dd8b1e07740da84cf20d923561f98fa28b1f23a40ee858f045e235435f87170d82339447648d591d2163c46a822f19e607744608d0508de11b484888dd0d4d33ce031961719e5306647488d28b1f163c60c806311c9306601280230032007ca588e1911d2234c46083ad03ba3f6c47588e7080e2a5c60c88d69c331c5c0ee458f91d2133401190252ade48fc46988c10b1e34b646683bf0961163e01280230032007ca5881dd08de11b41a186c111ae1a9c2c78d8a983311a4236855091d3077439d88e491bb133401186f50e1e05ac70c48c991d623344678c191191236e35f8fda91971afc46248c9a58e239a462c46908da169c2a8440da1aa24821e5c419023a5a3a12bc37f04b2409a0eec40d118a095c47288e911ba232c0ee88d305e2232414188e70d56236a0eec8e711d21aac20688c506fe1b6c446905311ca4bcc0128019003e008c39a873f11d652c4bb588c32972233c14188c903ba0f2c1d683c7118234b41c188cc83bb1b84355837f0db6223c41f82451f522f7446688d703ba230246ec2ef11a61cd447588e708220dfc35597670db51ee62c4881284af239433d88e9081a231447280250032007c01188e706fe1b744468895111e226442d90530f7220fc3ab825704ea2374a588e850e6a23acbb588c31dc652e44674ee391d2239439a88eb260e12c45ee8ee2a60f103423483ad260e4d4c9ae973907554c1e1c1833e9d0b00940118019003e52c420688c511ce0dfc47492f311a61d147cf88c32502233c9ba8e8507864c1c4645375896210e465481f51196230414183dd1192091446653078982006437d83db0756023c15948dd91d2239497984690e7e1ccc46988eb080e10d474283c307664c6c46488cf11ba4c0c983828311962f6c698536587be27129aec8e9119a0f244604bfd97fa25a24d6ca1d135a0f044ea5353918a233412488dca69b261c1e389b0a67b11bc236832d2db54ca64ba83c112dd3b9e9428ee691b7236c469531b8d8a2cfa206c40d11c93e96237846b1f494b961c086daa4370e041bc89dea09f1adc35589b295ff2bfc0574ee387b22302326c64d26b9237e12e954e91ab009400c801f0046234ca5881f7117921be4ef8c0f1391103646a840d0e6a23aa206c8d511d219bc20684150c36186497986e110de5cec46f88dd11962f6c32690cb26b921be47488d5081a10541c4867b00c64bcc2608019003e131c05780ad01e2097414180911dc6117490d81cb0d2e21ba771c73f099a1304229904f07b20e7c4be890f0b5e1644bb8440d91aa186c39a88eb081a28ac50e97611395103630d88d50e6a23ac37088e711ba233c206929326c1235697984c1003219ec33788d50122232466ac4cf08d2009481580f124c5235600f84c711a62354057828311d24b3c46d4c0f8dce10041d9839491b7239c467837b0db610041d98cd491ab234c337861b0c324bcc0128019003e008c46d88e911be235447388dd259e0dec36d888d10b61f5497288cb04b6100c5ed9043288623ac15f848d0e662364a588ab7118607bc99f8c0f075a0f04771822ca5cb097421282e7083a23ac97288ce91b7236c46a53038be23cc246dc61b25e6236c98388dc91b7234c30c88df25e619bc30d848d11d2239c46e88d9259e0dec9818ab70db65cdc461888d11325cec42d875711962f6c7cf88eb0e66236a985c37b08761fac44886db0d561ab450e530788d211ac2f88f2e956f11b42358ab6a607186400c846d003e131c5eb806ea5cb0ecc86f4c3f987e261a7cdc40306f65c7212bc46f08d60d2c12b825925ca232c46f88eb1f3619249a6502f80aa40ba979c67d11c94ba6b9c872ca5cb11bc235825704b2232c7ce88dea59f11bc23486a90d661aac2fb8a1aa57305240d8811d2b5d2f5608e8bd4a5671aac94bd4df0dc2104c949d4c711194a161e083b313454a0620083b308692ff64a883c112a90d9620d836493bb0e345fe451b8352146a04cc40f0131081e10389dca497137c9c0439787760e5a91dc2ff2de5184627b8610986f0d7461b44258602109240bc32b102d3eb61518faca3db5a648a3402f83c600ba8f0d6152b3d20ce2318832a3b303c40724b6396c6257c4a8824b129d44fe89f89f69337095c12c899aa3a711a4b9c45a388d211b42d190f0a2df129c6fc4e1d9c3a243a589c5850aa10d9626784cd06ca1054589515993fe11cc50e4a0193ea287c2398a00933326642398994927f250c239893ea28b27ac30c8956841f109c10796c6a27f11cc5055119943211cc4fd50fb88d211b4878c6c70aa143564d5810313ed23d647a89a901fa23e284fc9fb020626c2846c4cd00464d9232ec9370206)))) (q (q (ReplayFast.packedGroup 6 0x2cc17789690c32289412d8b972086241c15f821500d9075e031837f03ae278446d87ed1ac1075e4ef815b03ae274c35587030da611bc23686d9111e20fc20686fb20324cf436189a5139e040c48c82e903ba0a6c4ba83df1f21056e031837f099a1304237846d08d6056c4e989df04ea18544eb87ed13c21aac36c888f107e103480c86c3139e16a42c6861b0cfa255479d84a304ad10364f0931b134a26f42378469180247bc4e7427582b6075e2f889d482b70dfc237846d04ea078c39781d71422284c1bd86ab02b6282c36d8473113227dc3ab92811386406436389ab0782092c65488ed12f9056e508872f14261aac1bd80630da6077437386db13ee22643ab928113861bec210933d13560f0408084351952103447d8405132e2504053815b299d075e1bf827503c61b4c0ee846f08d607bc0fb88d3129224142138ab7023a281c46c86151446123433e867b01e22f2479c81d723c216dc79d48d991a609d40f7894903ee241408e81f51256078c0ee940703ba133c237802508d619f433d862317923e7496448d384ea07dc0f781e306f61b7444c87570d5a234c46e88d891cb077400c801f0cfa19ec30d80f101ca077c08e807291bb109c33e867b01e2077c08e856c91b30dec397894b250224e4337921c91a72adc2b088ee8d5b11b423594008877236449f427580c60dfc13a8a1106f61ab437389f70d5e1b6c44c875708751fb635e8fda887710e421d872f08061004509899713860f0c141897c8dcf28441bd846f08da236c3618a1320321aac4e186db205a4a02356ca1106f6018c50584730d5a27dc46d930b0db60d2c2028403111a25044cb885b156e196c5019013141909d6397827506f6486c1b88a2b120a26cc3db89c90dce0ecc21c87e9107e3ea49dd89fc8f6f1b4c237846d0df6406499e86c7119109d6397827508723e7c21d83ad080610043db89a1126a263c1e286fb075624423dbc72f04ea10ec2008f9f03ba41ec90e8939156e4b2c2b64425933e0a0c4e4427586fe1fac3f088910f6e1b7413a837f143611bc234846b084a288c30c8f9d12ce19f433d899f2046129c98144258fda128ca2284248fdb2b64212c96703ba0c4c234867b01e210944cf825b2886128498142758e5e1fac44886dd14561fb442987b708d61854511827511a62b6430d896691a7129c251867b1e3509d60ee861b12ce0964a6b8275120a129c10a85bf0b2224aa1bfc8cf13ce0dfc4e689ef11a627c41bd8683118a1cbc4f9885917ce009400c801f00464a0421c8f9f137e0eb41e2893d0df60eac590485993e627344f8837b03ba133c0128019003e008c0f181f503de2c8449e8427023a1b7444c8757250226fc37d815b0756075c1ef80a705191a0e4e689e713e20dec0128019003e008c3a2868303ea07bc0fb8b21127a23dc9a18953134e38644df902d10b11a0e4fa840713e20dec21d87e720a61fac44889f10d061b6a469c8cf06fe27bc44989cd13ce27c41bd872f13e6231446986dd111a22643ea875711ca237449e9347075a0f041a189a691bb233c1bf89cd13de224c4f8872f13e623141bd86dd111a1f5408e81dd041a2372472c1dd03c607bc49e811d11bb501c4ab82f105de25dc4c98283181e26fa469c9f113e627341bd89e713c616349f1889710a6234c0f7893d11b32adc2b348d38b76279a462c56f139a1cbc4f9846f08da23141e083b3134e26fc3639018918b279c4f889cd0e5e27cc35588f725ca22643ab81f706f60774237846d26822ee421b893d1326100483d89bf2476406414186c311a5224e03189cd13ce27d420389f10e8a0dec44988c511ee07dc5f448c593ce27d40ee846f004a0064236801f004623144f188cb0ac22c844f281f50d0a12c449e9091041a3412462c37b080e009400c801f00464f8c54b888d11322c843ab934903de24f44a9972b137d224e4f8837b00c611b423588c511b2278c9f1888d202a23749a189a7075e26fc4a9893d1126503c4f248dd875a133426080250032007c0118b210b560efc1d889a7137e1b0467d48d9875a009400c801f0046232c1a18b21077e269a462c46f004a0064236801f004615bc35f86590d4e1bd44df83b1118a2c821bfc37f0e7627ba46bc25d0c491c86236846b06ae15721bfc37f0e6a27ba1bfc8cf0e42255c4f989f50dc2235c4f589f10e820dfc32d86dd1326223420894c691af27cc4fa86e113ce07740128019003e008c4f887410d560c5436c888d111e414c41f864d2ed6264c49e8d11042234cc22e83ad29722f744df83d916411c864f989f504d227bc8a289f10d5622ac37081dd0c9a5dac3908993127a192491d48cf919e27ba469c95713d2091c4bb48cf93e21cfc39c8733139a27cc4fa88cd86f61aac36d888d20a65562464c8c113f9230e49583bf136523064f884731435169e1bd858f875e4c820eec1dd0b1e1ce4472458f91d2234c2c781dd1182169c46b846f08da1c5438788c9119a0dc446e83af119e0cbc4a986a711861b5c46c883111cd23760ee858f0e3212c2460c58f03ba230438c8d2d119307742c7870f0e2a1c64237846d065a1a9c1ac94d0917b0ebc86f458f83ba0064260858f0122023c1f9846d08d62394473872f117a233446492c70dea254c4468cc71186405446b940f1126236245ec58f11ca07742608019011e) (q (ReplayFast.packedGroup 6 0x196c4cc84110e490ed61d587390d590ece33783aba2320dfa1bac6271f4a1872110c22100d603921a6c3810de5026650d88fd1416250c1c081ed205101b6036809904eb17c450c421da7ee07720adca1d13aa286c47e892306f60f140f8834c8133026407dc6bd167d0266036809908de11a42fb86c313f50266036815b0e6e276c03680fb02b6087451486bb075a077451392c7111e20fc08081030a76240c4948ec10442271c1ef8987048a0a6c4b1809904ea5d3212bc06b28fd0876036837f01f6056c12b8a290e6e08744ef83c10b9a0d06235846908da3d6c25085c31eaa14ec8f989fc843b1adc19a81dd003e131c25883c107923b9c48c86fb05060eac10e8089016626442e680e301be0ba41848055206e2ff212bc0fb02b61cdc12b84b1066a0f1c994427585fe267212bc9e113160ef4258415b80da056c51441d7838a15ba0adc06d141e03ec0368749098e13042888335144e0dd436e888f107e056c228845303ae0fac49481c5213d075e0ee84c108de00645848bc90d8602544fd83d91802271a0adc06d144e03ec1ba86dd112e1d543a4833502b6075c9a684b083af0dfc253806d083607741868d1312061bcc4a3821108ba1c842b641c5899a123a0adc06d0e92106c26384c10a2203ec0ee8019003e3d6c1e483b9078e07141868d1303ae056c48b41d788de11b480c86c30add07160ee84cf08de009423683b520321b0c14689791a360404478415b8436022465c807301cd03ee98d806d13610266355837b1a4e1b6a036c7350e66075c03680fb07820ecc04c89b30f6e272204cc37f00da075c07d83c107660f1412b83c302b610c421583ad0e5e09d4942896f07ba1bec43b83ab050622340a58937131a216c3cf82ef01322ff430c89af04b60714821861b1359071619181c484eb11b4235834107fa1b1c13a43fd8d560dfc89f840d07fa163489843fd92f20a0c4ca82ef07da256a12bc6d308de11b448a89170df6406499e86c7068503ee036837f03ae1cbc0ad8257209e03ec1fe848b124226ac2129757099a17c4505848f8d862c5a212d2c70206223c41f84248917075c1bf815b00da095c07d83fd06f61334260872f0b5e413c22f846b0dba2234447889710b620fc429848b117224540fa8591267e2ee42df870d0696263425085010d0e1b8c372907b0bfe1f447bf448b86fe075c0ad806d04ae03ec1fe837b099a130439785af091616442c6891d162e1b0c2f8892289171b74447883f209e1cbc03186d308de117c236846b0e1a1b7c37186e50d4e0efcacb85310206219c36488b50f9e185428089250cf6122c7bb43fd899a130439785af209e11ac508892b136607d42c88371091e2aec21b894908062adc4cf8a070cb6288c24683fd1ea9123e3f4883f0206109207dc6d301f6123c37385f114351b9e031846f08d211b436197390d4d123e0368257209e075c1bd86db01f601b412b904f00c61b4c237846908da223c41f848f0d861a9c36f8b130e19123e0eb806d02b622343ea82e903ba17c414d897f181e02249b282b2884b1c3437183bfa5aa3ffcacb40fb80da095c827837f03ae1cbc0ad846f08da0efc23980fb0d9244fc4608f992032163436e8b23081903ee0ad81d704ae0efc0ee80fb114e22441ee8101258e241410a82e903ba186c33d896705e226240448bc887bb33344d940fb86fe075c036825702b60efc2398615209e186c33d80fb135625442c682f105de3b044b7898d0506268a07dc4c1099a1cbc2d4837101f628444b3858d05e20bbc6d18425131103ee0b782e903ba117c36e888d020214ec07d885b1b461c3434386e30dca0a6cacb889b10ce21ac7db9133232e0f744c0894f116e09648ba87cf091e17fa1eec08905662f240cd8e24877f0ba40ee8019003e0efc30d867b12b60bc44bc80891792509410a8072877f17c44fc425780da0dfc03181d706820efc12b913f0dce27f41bd86ab0db6223444c87d50eae303c20686fb07b91b9e1bf88c10d5e0dec36d888d111e22643ea883f0eae303c7d4840d0dbe0f761ee83ab127e10ee0f79346881b270423989c484af1b4c237846d0d8e406435390fb0dbe161412b837b15e9095e87d858514361acc386825711410efe1a0872f099a13042d783bf118243ec4fe43bf83ae1cbc1a0806d06f61aac36d88990eae0dec26684c10b5e0dfc87d8343157610ea1a1c91d08e6248a1a0c6d323a64cf212bc7d510dd01b61bf81d70e5e056c5158a1306f61b7444a8899101a1d5c0368615144a095c1a089cb080210dc0f181f503de07dc496894b120e2adc504848d05d20774ba6896905e209c44c584ad011213fc5e443418e5e0ba436981dd08de11b437d9019267a1b0c4dc89ff020604044968907042a5d344b482f105de262c14189a084af1cbc17486d303ba0eb412b89cb0df64cf44dc83bd077e262c7c8892c84af0ebc98d89b880db0dfc031872f1456284c1bd86dd11321d5c44687d50da611bc236846b143a11cc4ff806d13721b1c80c86a713961b7c3948257075a09d61a1834106ae5c8212bc40120aa10dc0a581e303de07dc4a596c7120d01b61bd872f05d2092c4c5806d049225a412b8437080610044d082831395095e0ee81e303ee5d34483406d864a216c1bd81dd003e131c1d68431077e0ebc49689cb0df60a0c1d589a11296) (ReplayFast.packedGroup 6 0x27f4081892a84370c4c103837700da02640eb86dd111e20fc10d89bb137226a448a86e1078a4d4210dc06d0e8a0c4c358822301321854141899b06860ee417781031221081e4a8895b0206243204ac3130032007c039806d0e8a158c2b2809903ae088c03184c108de11a404a85f72cc218543548341040e0f0c20f88e4840f081c4c482451365081e0ee8019003e086c20e82072a3a24cc12a82f106850d064aa89a5048a25d20e2c1dd00da02641b081d723b20c4c00c801f00e62f2407884cf004a0e5c0e282908437266c1a182f112d90716036809903ae088c1bf81dd099a008c044816b038a1d142b2856303b20f0c1de834106ee1b7444687d50436245449788bd122d086e25883b117d50716236846b0e7e0714a0041d783ba17443a2821f0436075a1cbc361013201b44b8909703ba2f24044839707f10d8698d80988627088c30d809884eb0ea40d8422380da077400c801f07660d8413a8625078e1d0c3a08223076a01cc18943c784ea0d96234962c84eb0f2413f81dd00d60d841d9809900da11b4235827506ca0f1c36183632c010f2604c8361076601b40ee846f08d25cdcaf883c78e861d041c4955486cb07743a187412aaa0d6c1b2436186c201b404c896303ba11bc23483112be21d0a1b0c36100da07742678469004a09a4b1693fb0e850d8604c846f08d257c41b0434191860d021e1c3c312b50ef64ef89cf13a20ef449d43c392ce257449883bda01620c21dcc95b139e0bbc4ca4361876601b40ee84cf004a1d0c3a0822306c2305465c436183ba0ecc03687430e820c341b082230982006400f84c708d618941da807323da213444180e486c30d541b09554876b0774267846f098e11ac68d90ef0cd259a21d9c09900da09d43a1874107660ed40ee822308a2110c1f2839787ae008c26683eb02d611bc23483970bed0ed63a1845103ba133c26386170cc640cc46f8a5116fd0ece04c846f2d320ecc34a8b08876701b413a874308a2110c3a081dd0446026426784cd08de11b401183b307d60f941eb816b0e021a9c1cbc6a90d860e5c26684c10b6224ac76988ae872f0f5c1f58397135226e44d189151592164c583439787d6008c26684c10b620f5c0b583ad03ba11a4963888d111e1f5441f83b5020623d453c89c113fe0f2c1cb865c876b245c48e892d0a763b021d9c06d04ea1d0c3a081dd0446026426684c108de006498d8b090d8625c41ec85b1012a0ecc84688af121a091448a43b392f225bc081890e868740bc189c1dd0b9a476213ac0fb01310876237846d06be0dac848415b857e492204cc0990cf609d204cc34300da0dfc237846908da11ac04c86bf02b60874189874700c6312c55843138686026435f846908da0c4a10ec15b0132077439d86270c3a0e24188825f0501056e04c821d0daa187439c815b03b9087610e834301320d3635f846f08d211b4558421d8686026435f81dd08d211b4031862700d60874189c5a10aa108761af846d08d65c820adc6d51e9e196204cc15b00da0774237846b043a1d043a283150cde03c411083b3013201ac3118bd50c260d9c1318313076a0d3450d8a1d12be4acc4a143b5937226cc4a88937259e4a5a1a6c6b9049225a44b3893111565daa189ca1f137609244b5409980da056c10e874504420f1c036821d0e8a07743a0831502b619bc0788221099e009446f8fe30131088622984b0813301b410e874503ba1d0418a866f01e2237c1c4861900c6056c1a184cd098200641d98bc908ba0154110809507ca2c5c34686a90ada4524094810f01320ed41898905125603f44d943138db2223444b885b20a61d54189834c876b23cc4c680fd1221088602a87410c321d14031846908da06ac1ec85510d1a1aa42b691490252043c04c82210db2223444b885b20a61d541a6831313425dac49a434d942a24241a6894c86272f6c512976b128908865118a2d133e19ac4e4421d83ba133c260802500321744189873f043a189c0788bc904420ee41578b4087570f6404a43138686159403683430ba21d0c33e83b303ba2f24078866f02b60f1c13c84b11da6168c04483c924c20fda0adc06d068607741d583b5077a1d0c1e183c706260ecc02a85f102b50f260ee84cf004a4b220adc9ad0b46056a1e3c019003e01ccb3b83b287870ed42b28342877b0ed41d583ad06861cfc10e85650771087639f821c8773077400c801f01e20394039838908ba105c1ba43b580da0eac3a081dd0e8a0c541d983ad099e00941da8d1b1fc6344a1dac74103ba1d1418a801908da007c2358073071211741b19720876747640ee43ab80da077426684c10ba21d043a2821b0b5e11ac23685d103ba087c2b6855d06ce0eac0ee8459062a11bc235866f0c260a0431143ab83ba086c10f84cd004608440b38315075a007c83093930cde0acc66a8e1c86870d0c2e886ac86870dfc0368a0107560ed433e91591192077400c801f076619ec0788bc901ca23346b0873f227e4d84446888f20a620fcbb5893f08320d0c1d690ef206211721a1c47303ba18f45ee897901120d0a1d9c3ab0cf601b41da88c906fe456435583ab14020ecc33e86d901e20774072888d0faa414c1dc86e10c3209e450b864d13320b9caa7841d1ac2303c20643b980da0ed4464837f22b21aac36c888d20a6280437083ab0c46))) (q (ReplayFast.packedGroup 6 0x3cd46aa8d5700c61334260846f08be01e415091570ede1d9c3b584e10e2641ac83b939b22661c0c96785b50b6e49cc3728f710bd24a249d9853102de086e40b8107021607dca3482f8840f06ac82541d7831605ae1548086821f18ac000864081fb27d44f989f1119a2732011c01900da11a4011867b1ed9008e0b580fd08d201b400c866f1eea19f479a846b1ece154c0ee84cd0046043c8df8df5043e085410684a5139a059c48d893d13e23b940bd868482d703f400c806d08d211ac7b384e50cfa19bc79a8f75021e37d425293ee821f01b40ee8469019202f48068e571d5209a4a90410380da11a43378f7281ff133426085af069a3b6207ec06d020503ee2bb9048803f4384763401988da11ac07e89ef0682075c2e880fb0ac615740878a27040e27bc0eb806d068217442e180fb01fa158c513816b112a20342638ab7003e03fc059821d043612ac27288990eae16d40ee846900323dc46fa8fd100e6032c1348f350a120a6c8d98903128e209c8ee92f0843b01b42348f6c843701b4234846b038b12947b3416b95921b741c088f881ff0d0407d8563120603f44fd89ef144e03f40eb83410ba203ec2b1846d08d61574087816b03ba0bfc1038ab701fe04044a38929136207ac4ed83e70389081e036846908d63c4478984a513f6240c65d94dc82d711b4235834101f615741b38ab70ac61b5c0eb821b0ba2006400f807323da0b341b1835703ba3534072410388d23c5a07dc34100da03ec39b873101fa15ac0eb821b0b8617444f781dd099e009400f84c702063f54103821d05f6189c184816b0112037c0599295041d0c36a8794cc82d70ba403687370e62170c2e881dd099a11bc234846d003e131c01182ad01be02cc107816b20321b145598915125a24644958f9b12210c260ee80e70226022451483b90b2624a217dc1dd099e133400f84c700460c2407380e5011202cc4ee820f0cce48740b5421d840e03ec07e856b03ba11bc2358f9d06860bec12b8624840f040c07d80fd0ad60774237846b20663e741a18625071a0bfc140411380da11a42358ddb1e6212947974103868203ec39b80fd0ad60774237846b00d618947ce8103040e59f4089835e840f077407e856b00d6189c0a3901d020611ac23780fb03ba03f42b5806b0c4a3e741a0806d0e6e170c2e881d708d20c34681820706be032c55981af1251081e0ee84c705d2087454e8089040d0c36235846f01f6077407e856b00d618947ce813f06821cdc2e8842703be02fc1af8963043b0c344ed410388d611bc07d81dd01fa15ac03586251f3a01b409f83410b8617442668469004640cc544892915663b0c891816b02ce10840ef40fb81fa15ac07d81dd00d60d941b040fb88d611a40eb89ef068201b41b0873d01fa15ac10d85c30ba207742668025043a5d8c1bf8357023a534407d8103257233ec35e83750c4e4544ba640fb80da1334234802301f6059c76189191216247c742891c86ff0d042e880fd0ad60d840ee940706c90876237846d212208741ac814886c303f42b583410ba207743a1836106225d321b0c46b03ae0dfc07e856b0e860e2c1a085d106c2574c8f6436183ba133c263866906060d821bfc74301fa15ac0eb821b03ba006400f806b2d32189431385e506fe182c20b951c86ff01b42348f7500da1d0c09f826303ba01ac1a081d70b6a11a47b6896313620914872435f80da11a479a434388de11ac7ce88d6843727bc07e806d08d2086c5998d8c86831ab407ec0fd13dd075e26084c72ad503f6036846b08d23d9c07e86270d862cfa07ec4c1098e03f42b2851103ba01ac10d8561068201b4237846906be12941a1837506fe43f481e86bf1faa1d2410f81d71b9d0dfe0ee846f08da131c393837f07550d7e07e856106be0d0e30b834286bf130426380fd0aca14440ee806b04360d041af90fd08de11b41ba83b30e4e0dfe43e90911a361d1a1afc56503ba1afc3618749043e0e5a10dc06d08d211ac3c88d4881fb0dfc23784690ada03f42fb834108da11ac1ba821b0aba0d7c1a6421b88da11ac1d5808b21f903f61bf86bf0d861b1c3a48903187e086c4d880fd12510ece1ba83ab8e4e44321cbc46900da35241a6806d08d23c4c6a484c108de30fc0eb8f6b2b3a086c3a441d7987e07742c281890e92075c494437f80da11a42da85d10b8617341bf8f6d08d201b478b8019003e01cc0ee846908da154435f86c3187e0c2448184e521f60e5c272806d03ba11a40c4944d1252022472b4397987e01b40ee84691e6628644d8871307d203f4044892886ff01b4234837f094a37d21bfc06d08d23c4c6f8813312050d8642680e4868311a4236868d068215421a1ca2114090d064f7846908d601b46a286d30daa1b5c0ee85c32c761d0432c88cb0e32087c7dc8d2b030e33a2189c4e526ae4c14249430d85de267212ac2b3241d088e7c38f891d7e3cacb998ef88437077418683eb1f21075e1f58aea838b0d5c89d411392da258c17882eb1321040e2d283f3151103ee46189de81330de48108113054604e4a978cd90f15025685f95c680db088c04c867d01f61304263888300da02641b081d7062607742608019003e2f248ec8073038a025420a8d1307ae0eaa04ac3130032007c039806d03ba1d142b280950112086c4e789a50206246210dc21b1366) (q (ReplayFast.packedGroup 6 0x188e2508f168baf4a742b645bf88223a222d8c33b068e2eb220fc821103e1fd43b99083083d11aeabc846b1e3916962a88f030b473c9c2d0cec70b2712c42bcc1830aee13022a8cf030a033c7c52f8f16899f13942838821103e210c82b85991ea2191a266cf1d14be3c52263d5cf053e0002260c29f08b1124e67c8e871e523c2c14f91110bca043a247c48f1dfa3c147808efb08c65c0486d448faaf201f4208848f1e423c447848f1d08c215dcaef448f80fa118c23584170aee577c236ca5f1e31105e73f8f0f082e3c1a235cf151d0e3ca420bd083262655b2208d2df08be105c8268411082e3fe4157845f08d600b40348d05253511ae0d8900288bf01b46eb44598e16356220bc4ff01e23c5a208c06d016a375a13ac8452266043208ac2af257903e62a6834680db104478f8039094a045407c86731c6e0a9c036915b2471091e40f87ff08bd08ee15382a51c5903e608a8f1f094a015427f824704ea037c22c846b00f600e425284630a9250b420b8aa70bca4fc4a18945d160a208411d80f888d7105c25296fd27e231bc63684251c69105e27284a5082e38e222cce8b2dfa382213ac11508223c7c27284a509fe105c71842479e3e129422c96fd165638ba08ac411022a091c78f8275083b0ac4b9f93be84eb19cc01c8463055a47a4166973d0462005ca518ec710ee01f433285f92a5a3d5c4004247882204543398f1f083a091c13a82b117e241a4763807d23d25cf411883d92cca09a40769494869f00e4231834e8857478c1d0973c84eb091c01684dd094a12c415282ad2e7a4aac13a870b08550d3e40f83b9069d10ae0348d0523c61bd45e3434f903e10ac3ff86cf2a5909d60348cff04ea478a123c24705623a242368f16848f12c48f482311e2e0a9425285f106763f920a7c6d52c9902e6960801309f602e43398b01012213149d2411588223c7c01c84e5094a118c1238585083a0d3c2358ab527e25c14a18945d1a62208440f8823047e09ac13986cf0ee61ffc3af936b00b60454247807b26724b4c41983b90e960b0c290814f0dca15e2247d2a31d010d3e2528295054a123c59593f109264efc016834f1d01124e9518f06891f0a9414a8e8b1e1e4efc016846d1e31091e2088f1f083a091c79594310bca34c42fc967b28b911b6252950b0be22dc43f982690ee65a4a123c03909ca129423182a508d618ac9f8945d1a62208440f882304d609cc123823b0d9e415c3b987ff0ebe18fc9b5805b022a11b4245807b26724b4c419801107720b0c290814f0dca10942bc448b9d0e11beadd801e88db3c2c67084251cfd11ae17484a51a0e342c1fb8e8a88d34dac7ae805a88bf54b42fc8fec88b338e44438f18869f01ec01c84e5094a118c410881f10461fd43b987ff07721d7c7de92d32a5a4dac02e825b081e046c3678273069e1f4c41c886508b2192c3e785210aa9116678c887308ed109603d84e5094a118c410881f0ee61ffc7de92d32a5a4daca2e82c10c960b0c08d8273084910ae03d803909ca12942318821103e208c3b987ff0ebe3ef4969952d26d6017412d840f023609cc3e587d30f4221942fe85d7102615dc0e1442590261f2c2bb8788883f482478c441da5be104220cc1c30f4220d42aa4417854e4bea208cf1f29fa3c0a206c2b526710ff60cb914e87cb006401692bb09ba0b5c27d83e487ef00cc2748b3887cf0b1c17f830523d90f9626983dd89ba00b48f18fa10df249fa1edc56f06fe15b21e5c5771d8d0f2605f8dd11bb10f1e06f8a46878b066c1cf958287871984b1043bd817a2c7a1dcc32906561d2a1c2c6c7070a0d121dac3ef29a10ece04084b10ed60cec7d683aba26657120f3d04d1d51028e05181ef03d6079c56e43978b06445a1bfc6c321590dd6a88946d268a30a430b856129090d962bb889c86c30abc7fc435f816e2f2a1a6c28f06870ea48f143419e6a0c560788e94861318ac61942fb9532295c1db8a9284cb0e149204261a17a038a10fc01904c20994013421d894a3f3a0eec0db010d071603c8b6d2735044e0b9922924e1040e1cf819b2ace0a4a07fc0dd285503f614983db051901b6a96967f0105009638584b080470a942584019803219f408180fd01fe008c00c806d08d219ec6f88f3104e211ac03684691ec637c401c84cf004a044c7ad829b026601643b1907705ea0ad4b9a411380da11a46f88431053e0be43e0875f026611ac03684691ec637c401c8058820703fc01181e3003219ec08181dc81fb03fc01181e30032077427f80fd020719f407340fd81fa03fc011801900da077426684c108d2071408988cf13ce087c2db81030b5e06ac0448977053e19bc7a9411380da11a4235866f1ed212946fb40fd89fe03fc00c80fd0cfa044a07ec019119e0874341872f01f9087600c806d03ba11a418a8f3481fb233c4f38023003203f442c88c4838b139c315802308be071445d85071042209c4099077119e279c2db821f13e608744f8421f80321cbc39d8892843b008c00c86e50d561b64446888f20a620fc38684310c1e273415e8735299627d20e2c0ff00da11a423581c51be903fe011801900c601b40ee846908d619ec33e866f10aa355c7b38f6d1e6a3dd410e8e57016a3aa415f908315a61dec7b890770b86183c07f81ab096108760368469003219bc7ba862b0cfa) (ReplayFast.packedGroup 6 0x1b3c12d82730fa6219441d85550d12148472685fc8dc7420c15f8b308dc3007c5358e028dbf48ac41046318c6217f2364d0db10421fd4a8546bb89fe03c452f8e928d730f7c18c46b78942554c9b942639542098c549469585c20a322dfc4fb0d29123e099905888db129401c8c8317e5117e2b28561157910fe5f9930904391066218833b172a2a32208c029016a0b8a1e4c18f02ee36fa1d1c07d25f103d6a839542803f007c78f406d8746544a00fc5bf01ea19cc247845f04fa5a6405f802b08da007c0368069209a0a9c1e480830ece1dcc3b787e31fc233947448fbd1e4e59dc2f284b10e160cec20843c9acc6599400e843f05b508ee52c93ad149103d624786b7209a03d42df806d09fe0f2411d9333054e1dbc3b3906b0ee63ef415a84190cb61adc2df827d2cee19f42f291ed0c82191c11b86290e1656247874419a09a09f476d8f2884773a2c32d8e8681eb123c35b801f0b7e31c413e806901ea0b242488d3c81eb007c24786b70b7e38e48268e3518e209f4015846300d208ecb3b867d0c4a17942fa91ed059e08dc10f8ec701ea55248bb423b852a106411d449184fa0c141639146883309f4b3e42c3807e01ec272846327e2105c99c8821103e0b0c41987730ffe15cc96984910236106235bc5bf00da13fc1e4848f003e366c6d68dd900f218ac32d9333054e37543b3817909c2136c2a48e4d0b6a45922dfcf0308da0a8424784e500da01a42df84db209a50b42a48c350bca17d42f990e722ae1c4c3b785b50d6341ac356d5410b5116fe23682a10d5a13fc00f80e30b7e123c272806d1bae1c4c8ab85b50ede41ac35885e50c8e1c0c79385910e1619bc59d8a5728fa12c2358d1570ed644cc3b38773054213fc071807908c601a483385310a9a3c9c744866f007e4b4c0c98a83158e295c30e81b70566090c0d783df0c0a03a468296328d5b3c0c247806d08da16fc6eb82a122ae1dbc83b8d0500d2010401584fb25761ab4337888505c20b6c30b86668d5b13ec03490670cde4f4c30e82690c0a0bd460692128d2b185caf34127a1ce1a0a00cc019024d1a1600c89b68d070064860464d80321bc2269c01909a5009e00c80268b7f1934782806d091e11b42df904d1e02196e3158079054e4ccc27087670ed24fa4726464d80da123c23685bf209a0a847958f270c5601e427287130c47188c8ab45bf9b96376427284630b7d188e27087db0ecd16fe15091570e261dbc3b3906b24e607142f2942d1ba9168e134827904fe0bd48a591b48b430e7c2a8d6af2295133e1cd82dd051d13368cd8ec6891f11b4b7f8f1688db007c71b446b854612c220fd4532d951046129902307a5007e00f841100da137c9528dd68823007c2a8904d08bd0f561a38a8e84471694547401f88da007c8e2822281f303e4547422388da007c7fc82af04463bf400f865b0b45088e236801f1ff20abc00f85bf1e4e088c781424184624622111c64d0b41007e111846d08be2e8400f422388da117c00f85bf08223c7c03d8241083e0ac41ea819f1d8e15dc11186850eea3ef413e969084473b1c23184ff0942105c111441f805201a420f8ce904fa0ab4a8481b11f9201c403a87dd2d45107e12084a128e1105eb8093f084833c548ca8f28803f3c7c7818241083e007a120cf1f1e06007c2df84cf0999007e22f841108d6105c00f8240882f117c2478ec7082e188a235c46b1e0111b623680cb08bd11b62368f028c9756749dc870f207a16aa280c2bf267111b6236841109fe039482685008b4b0d1ca3b854b0add03ce00c80290342528c2bf828701e6568480783a5003611be8a482da88db11b47814241882239f403d8efd007e13942318f050c5611bc26e91112816179429882af21c241a4763816f0aee56ec07682cf102a1dfc120874e88df3c1477e84631df6436c237881e88db169420884ff01ca007c2df8f1f1e4e4384236448b807e13a42839339103e0ad43b987ff25a616cc0db85f902ce05a433280f52031107e87084cd083e11b615786371d8e00fc23184e92211007e341846d0916007c7908ceb0c963e8200fc01f0d06122cabc84dd222217942bb803f08c601ec14d82af221218a496c448b88223a0c745801f08c6137488885e505360b3a236c68309163c7c2368577003d11b603d846d0eea1dcc40f90db0d0b20cc78c446da10611b2245d57908223a0c7458e8108c655b4245881e8d07104467c8e871e5211ac26e866b8c96444232ec849108a3f84899949a8b4b169478146239dfa3bec2508b2b1e0916962d2841109fe039420b86230cb73c9c2df8f1f0c9b01a47d0940b0bca1b0c258829f0e16191c433886b0ee61ec47de82b50be615146829189242608c4aa44623899a107c78f84cf8962188c32484e90a0e208482b829f09271c2c94384bb032a133a20fc4111d063a0427284a12bb1105e20b841f092633ac7908f09098e3c72249c41f09ba104424984b1053e137401480692222502c2f285f50be619343ba92d31f7a420c0db82b51a1a478c2a297488c9b415cafa464b8bca18f614d810e883f13742088e871cfe3a2cae7829f10d61ec4888940b0bca14c40ca918900161d4220bc41108d618f420b8ceb1e42131c7844417882218f4abc84170c96128420f90da8c973c6467184c68c7b55e47418e7f1d163a04ab691212b9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c52d92f71cae01a40f28da704fa5a642db84b1054a1c2c0c786270bca17d42c091b10eea098467d81b5068e1c221f3c03f07cd10fe0ba81570636090401f843f003e296c72b81e500d2369c72185b709ca46cc28484b1103e0e7c3b98fbd04c20ad426185332221117e15980232a3d10fe00f83e7ae2e389a120c157003e0c6c0ba806907ce10fc00f81e5007e5c5c2db80691cda50fc6d38e27191e20840158b4920ae090439d443f83ca1394a418821103e1dcc9698fbd036e0ad47369057007e5c5c03d8ad3106631d470d8d9d0e7615c4015839f16925aea187c5e5061d0f9e52d8e5685b70aac1cf945884c34b4c7de81b7056a091e652816c82af05d40ab8e1484830e7c155943d052212447e4415782ae05d412080bf1c8509060ab8041048e00ac18d8175003e01a416d826126c60902130c5b7053639b4647826085b7007c18d85b709ca1424410884302ae0104123802b02ea118c03483e709f6389c1d195bf0c5214c4833866f110a4e942df82da87cf13942318e272b6a39b2123c31b02ea007c1238a5b1c19091e0ba84ff02ae2c9c72b4157803e0c6c2db817502ae123c6cb4157803e0c6c0ba83e702ae10fc1238da6887f16dc2478d9c82af16dc27284ff05d246cc28480e7096220843ca843f0c6e0b8483c80a5003a06dc1498391073e36640bb8156887f0ba427f80e7094a2d72123c4fb048e2fca1f3c5b709fe0f9c82d848f1b510f9e1f38d9d2dbe39121f3c43f1b4d0c6e0ba8e6884c300ac034929b008202fc27f943f21ca209c2f290772222419c25f84c50626424c09f81470aca4eec869831b04c2168415943138082168a120d0a503aa074c2374175803e0f9c0ba831308be13742db802900d24444a0585e50bea14c42f5853d254a438401184b10e16063c2a091b110921dd47f08fbd056a34948f185450482552229ec5310bca16dc272853c8bd7502c26e91110bca17ac5a78ed10a6216dc27291b30a120a6c41094f902de20c4834445f862605d41f384dd003e16dc888845f0bca1adca0585310b6e43842588023031e19742a046b7a81614c426e91110bca139435b8b4f1d291ade2db853d8a120a6c410818929f10c4e00f817507ce14f435b8313106e438425882a50e1616dc79a827d0e7920de00f853d007e5c5c2db8ec904fa20dc76a82a50e161cf6065873c906f007c01f97170052032c13e8cc500d24254b5446b7803e13948d983130fa2007c01f97171dc914f629e86b714b616dc41a8e8d04fa032c3e882a50e161cf61568a8714fe1cf439c8320906b02fc79a46b794b61adc52d84e508c63a3473980cb04fa56d45cf8eaa8d6f139423180b5017e010476495b520f23cda29ec4e523661f4429e4631a1c23a6229eca5f0b6e139428488210f2a210c8d9846303123b942bb91ff074656fc8cc95470b2e18b431785350a7a10f43ec8d550fc917ae2db96f524e24adcadf4533a77a1602285c8211052210c3c087ad0b3604341e0820286271394a41881f0ee651bc7de87ff007e01ec2db846309421adc189850b27d617ac1dc86cf04b6147429988370aea2184318931090630abc258445fa81613748888029016a0104891806f0c2e117a3cfc6890fa112360208afe82eb0f9c00f848d0f3e13749528f4709ba44442fa85e5053632d47c4866f02ea43842588347158a203619d87ed95262eb40448b2c82eb025c0ec8ef50372298c5ab8089055e2bec0ba84b08fa34384258479f8f3e00a403486c91a9e3ccc065827d254a0ab42628fc900e201d4146804505924a723dbc2692ce91e7e52f8f708d130a5c34446f19ea2207a246c3e7091a1374888940b08563aea370c00b231110ae01480b5008210aa246cf7109fe2c9c75d442ba24601bc30b861b0ac22b2c557848d157d0f9e00f84ff0d921b842db86f1012e07946fa842b0f160f9ca1f87219042415c39d43e789fe025c3c5801f09ca01a425891b307ce13740168c630e42378a1f3c02d09ba319c1f38de48f172fc40cf80e5200510ae01f97170b6e01a42158dc915a650fc410881f20ae1dcc7de82b50f2236f41568c2f1b7e1cbe01684dd23c6502c31d8b74885700b426e803f2e2e13942158dbf236636f40d892aa885730bc01684dd012e01a427f82af1ff210ac07243e7855a47148f1863b07520f9c14747218c6e0ab4166834c83cb2fcc40f87731f7a1ffca96825b0d9e1294272936b10461d7c4108843261e06ec0de803f00f616dc23193a324d60ee413981e525051bc600f86e10b6e1b24272846308da1bc439095b5287e208482b872f0f1636bc6d58bf11b621e4615295cc8f17415c27f905b1b7a1e26870873b80465734258472f803e16dc36fc6df287d1c86390873b0e5e36e23b1c2d7029d0f7631b84dd09f60f7239fc70b21691cee6f28735a5be36ea390c01f09ca13fc17491b30e4203941b08db08e43139400f85b70a122084390872f89ba01a427d863707bb0b849b183dd0d051c8642184e5236616dc6f790e11b921c36b7a95be8de31394231801f09fe36cc3788df720b656d46ed8dc123661bee8708de68de3007c2db84e525be376c28488210f2a13948d98de70c6e0b8487082af1b824cc414746e7873e12c2344c187293515564448521894a00fc03d84e508c6207c41187730ffe0ee43af8fbd28de5104a96936b2746) (q (ReplayFast.packedGroup 6 0x105e10e8199007e140420b848715c241a4702829521c2124c6f74487882e00fc280848714be3dca243c21d21c200fc2808a5f0536124c7a94417843a066420b9069052a2b8401684dd09ca141c40f877325a606dc57887ff27d6046c2d9882720ee20843d78781105200fc99c82bb056e140403d84630cda316c29184868cdb08740cc9069052a2b8401684dd09ca141c40f877325a606dc57887ff0b664fac08d882720ee20843d78781105200fc99c82bb056e140403d846321c2124c2438c3d0a4703a491f91e2882f1394283881f0ee64b4c0db821d0cda148c01480c9082e43b2336c21d21c2297c14d866d0052124c6f3466d8536297c31b821d21c21394283881f0ee64b4c0db8af10ffe16cc2fc803f26720ad40cc84931a56379ca7780c9097e130c876866d0392098400d842122924852249c4e50a0e208482b803f0a02124a2fec7730ffe070a20bc01b0589087610e81e30b41087610e84df0912007c0d39087082d155627f8340892302dc95e44178922105c3648f348a7b02dc9f24491a546087220bc4890aaa08749518416890f1b3c3a58753046a17f443287d3067209bc12982f90bca0de4a988486882f53f410e916105d213fc20b853d01e237d220bcdf5007e1404248421d80fe12240a984170d12105c8e6821d0e7e3b3ca7e8dc48e7f087420b83d50e7e53f47a347ef9e925c0c7d0473f81da13946f5817b0676141c41087812dea042a20bc6c91ee2087603f848902a6105c8e6821c882f01fc24481530d92105c77247098fde3b5220bc21d0d92454c0be80ed0aee118c39f8039055a4b7c3848831082e3aaa418c4630aee03b40be8709019e20c4a2b81a5002e4cd426291d505220ad41c88fbd1f6a4662418c4171ea61fbe152870b06761e8653b93ad150d1cfe0be80ed0aee0ba43c784631886105c6fb91271b6600fc1568709859a18dc8ea46f188a64882207c5b7003d0e560ca8297067639ec14b833b23b50876364807f0912054c10e8f351da20e540be80f909620d7c74a40f9a81615341d6833b068e03e45948089054a2e921cac39509620f560d291d0872b05f407683ad067603e4a0585310a9a042c1a3877f16521ffc10a91c127d5087603f848902a61b241ca821d081e032438484dd179607f41ea8e70881f103c37894fd1b551c26af28e72843b0e5403f848902a61b2410e87090d1303245e584dd0d111cf619d84b08e131ba4378c0b706be12c419d80f88d8b0d1c2a686c5280503e607c940a8dd353f46dc421d89ca0874af280c9005205f4076857728a23a64283870b0676208442187810b321754082421d89ca141c35b84631042208c3ca875f23fe466410e81b7072222b420b8df68d6f53f46d9439580fe12240a9839509ca141c40f87ff0ee600fc28081e303851a2625883d5a2220cec2fa83d4881f53f46e0439582fa15dc01f850109ca118c28393391042207c15b82bb10861e541d187ff23fe4664317862d0b664fac2fe885d10c61f5c41c8395281e4de20e1d2d31f7a16cc9f5840f04b6046c0e193270f4119768a98e028bd7116c89745bf8f5e094a2d1d1610b4312242aac07f02a5109636784248a7b297c6d9452394be53f46f945219d56297c74b451d894a4fc440f877323864654799448f894212946d94223856a02920f2c1e50fde15020f2c70b17f61cfa0abc4fb0d05054e0ab815302ea1b240f2801f02ae054c0ba86c909fe395c82680df1b4e1294a7e848f0b6a390c33795d5044612c220ec5c31d720c56349854b2801079600f84fb00d2395c26d904d285a17cc2fa81e5184e049a0f2c4db0a9213ec24785b518d6049a0bac15302ae007c36481750aaa395c8268da682eb1b240ba80691cae07942da828789b618ac2a4904d285a31ac2f285f30bea439c2d487030c7e41ac41388891b4d079627f904d285a1794872829b03ca416c5358d9683cb29ac6ce417589ca39642a4904d1b52129401c8133290241643ad85b50ffe46f49b5415382ae00640ba40f38afe1a0a00cc01f062a148c26f8153034215fc8258523003e0c540a9857f0342137c0f280690afe068495180971aae37d40148be301e60a1c00c93b483cb139425285210a0a12c42da95ff0266061c19d85ab0eba14c40f24153a546007c0a9841d0a7a10fc6fa415389be054c28e92a51be9054e01184e51dca3cd42589271037247dc218833b0eea52ac1188153056a42c229ed4fd1e69148e00f8069062a4a8c2918d571d5210446fa4523a9fa3cd475480b90a460ac428e4523a6be4b0228ec0391dca12c4a4090eb21510c5618a84a10c92124627290db2aae1bc49b4431589fe297c18a95d714624b7c6dc42238676088a20cc295277e008a195d1330f621a220bac1570d924a8c00f81750922155426f8df5254a161479a862b007e01ec231829b057e420c3718323196a19543ba85e90bde08fc366905710660044ac586e90656148a0bac01f09225b7c20c92a309be13fc0ba851d254a3a3228ec4ff20b63cd20bac17520b636ca20cd2a3003e1244b6f80691d52137c6fa8029295a01048af80b500e206ac03783ed027e355c2588419229112469518f74887f0abcbba43e78c1e5294258420789be081a18dc25b0a3a21fc2fe424184e2505a0f2c781021905d69518dda82af007c0ab831b02ea090421f83e70ce6) (ReplayFast.packedGroup 6 0x6404b80e1007e139410e8165168e0a9c93a8a47036e0acc2e893d882cb13fc00c809701c2139499987670e261dcc2da92d3036e08ac0b282a101b6291c22982b282cb139427f8019012e038499987130b6a1d9c3b992d3036e08ac113812d007e01ec2318e0326661dbc83b82a108520be43b591330ece064c523917505660f5c0748164843b00646d341758986478a0abc489094a055c0f18153054e58f20abc157094a0064a7e86b5149d055e0a58649094a22242fe881e81f30a8497d401980fe122407c8018826b5cfc95540f981f201fc24481a702a500660a9801922d203e200cc0f900fe122400c916102a5006600c84a1094a37d495180f8803303e4272821d052200640ab8135005256f474b81751d1a4fc4315834e82eb03e4826813582ea03e409a96730b41055e07c85a302ae05d627f82910682006607c82c322c2006403f848902e90b0e1988019043a01fc24482c30f3605d2198c019091201fc07c83312ce605d2198c135209a03e200cc0f909120cc48b08018866303e410e848906621e6c00c433186620b0e14882c2866303e4826815781f208740d090030afe137c27f833102ae0392198c0f906620872206c33b16590d3e410936920ae41f2148c0f90b460a4209ac0f9043a06842bf8134866306848c0429185220cc4244807f02a6078c07c821d034215fc0a584df0b8a16ac298834f16563cd21a7cf350bfa1fcc23a4331852200fc27285010a0e20843fa94fd06623f9c6fb433181f208740d0857f09ca00fc283881f0ee6026c0db8167002a2f8c14a87ff0b6617e44109057091201fc0a984df0b8a16ac2d7854b0e06191c2f292550cde122a148c0f9043a06842bf8097026b13fc801917f01c903e609a829101f21284244807f02a612941678df2852301fc244815307aa122403f81531f420a44a0586c3068e1cf40648331239d0a4609a80f9094a380a09ac07f091203e40a98135239a033c25084a508c60d3ca2b82b1034a005c0148093098a10346e0807d0aee4b7c8f88291091e37dc1c885690f3a4662206c4a50942515c01483ad0df50d3e8a9834e874f0ab4519434f819e128427f84892ec60cec152870b055a1e8216fc71d08b619f43779220826b01fc2448153026a0b3e16281430423010c90094a1237d04d609a80f9094a12846fa413585be01fc24480f902a604d42528463042230dc0648ff9052a2b847d085e509ba00b40fe8c9b1cde050c8e782c50276478c5a482cf2cba09fc02183a7069e3a5a108c07f0912054c0648ff9052a3e842f284e528161b0c26e925d034a0d1c0b78ae10a6200b4231842b081a15dc167821116f2356464e8c9f1d4216d4381813b23c61ca4886440d9ce2473c1eec33b0663186c549432f8f0e3f8412942df81f201fc2448153026a129416f8c3709ba49740d284b10e1603247fc829502de2b84016832f0aee3562197ccbd0276050c8f18b492cba0e9c14985d12e1d0b7e03f848902a604d40648ff9052a3e842f284e5196a00fc26e925d034a164c0648fa109ba49740d28ae1005a0cbc6608edd197e04ec8e782df0e5619bc7e0432f9f4203247fc82950bca137492e816f15c2502c298802d0e16191c433886d0ee63fa404d809d0b3606dc15a85b507ba0cbc19890af19b90f7666d8143089204ea1a7d3d1052504d607c807f0912054c2528135281614c47d085e508c60d3c2068c371b5e36f41af817d01da12c43a883dd1bc910367d085e509ba0f540118425092210341678dc6884b36ac2bc8db0869f1e6c6dc413581f201fc2448153094a0f546f18135069e03e2206cdef0af237221a7c4a52af612c4108c195098104d607c84a500fe12240a98fa1281600b426e8199011e17cc09a8c3718721604909854503920ea40b4820d16a104d60cc9069052a3e842f284ff196a025ca058fa109ba122409a8c6518ce160427e912c826b3e842f990e1005a13740cc808f28161b0c2a28135187a30ec35385810cde1c9c1d49221042205a209ad069052a3e842f281950e163564323857110ce55bc6318773082e45da07cc0f9026a087403f848902a61e6c0cc834f04763a9c59591f11d790d3e10e807f0912054c3cd80f9026a0d3c6db8ae10d763a9a1a7c135043a01fc24481530f3603e4a7e8e9281f30d3c07c8135043a01fc244815303325424067821d03321e6c206950b0ffa1fdc3b2882326ae16d498a812d27fe36e2206c21d0f36033c0cc8631054a0654a39434f81f204d41a7821d00fe12240a9879b1d2a087403f848902a60664064879b09ca297c283882120ae438474c840d0f221482206ce99032a0fde3378a56869f087403f848902a61e6c07c813509fe0d04161ca5f0d6d08ee0cc80cf2005070e82b879081f3087487084b1032a03e209ac07f0912054c09a821d007e066406782ad266a02342628017081a0a3209ac1e3043a052c11d81c3069e04d4161851d1e910b0e1618f37241217f43f941359e8e192479a8d231a3e04d21a7c1c3047608740cc9069052a0d3c3f781e3007e01ec2318f4b27e2207c69883b908490d3e0e1823b0c920d3c68e8d1907ed0d3e32481e300f60d3c4444417875209820e1c23b043a222440f87730ffe00fc28081e30296070a11dc21d082e08ec5708de284773d1c10e819921c212c438586c9067606546ed80c90475))) (q (ReplayFast.packedGroup 6 0x7a414c84e522ae1dbc83592730bca419c29885ef0bd2562c231876700f24e6c37288790c56584432d802b0ed22084a1f877321061dac899907709120a1c00f829900f2061440b8243020e00c48404287a0823aea0f4cb890cb6380a0d9c12b0096455c3b7906b05322e240d9904d18ce319426d84e50e2616d42a4942d0bca17d42f981e883670a1c24481b3003e0a6427295191f1106ce7c484e50e2616d48ab8767053200ac8208ebf02861964015877300321394231803f013a4b4c15a81b7036601e46c890b316920fdc77c41b3828600ac82082b30326196401580790f4a2d241fb828f051a08e416183a90dea06ccba98edc850f2e2470342298e06102a0b2d4f101b5055e3858a5d093504ae0ab812b0912054c0258165209a53f400c8c250b8a0a1a0b2c01929fa41346d4412b8256055e00c8e568257055c095413b805602f409d82dd03a20ef20abd4fd0912054c00c81648257012c244815302ae12240a9812b00323852095c29b003204aa111d05710861c2c943819514b904ae0a184891cda2f7c90091bf04d215142ae812b2125055ea7e829b0032365c6118da91b4a00fc15f80010c5619543c8958b0e3e367c3819096814b00ac26d84fb0902120c2a785f31825012e025822902ae0a4479a801909ca088c175845f0e2616d46ab866f22ae1dbc83b829900d213fc215866f2b721c648868b3b0e5610a4226929d05ee0db42b682b502520292175d24f00322e2414c85c50cde05d415982eb1bcd088e0f382228523055c114804b090e13942448ea91ee211246a98d570521121e79a845f971237d2111cb891b65012e11481570096088c26d85490902004c826801909fe122410e801f01ce41e4b718dae843b34842a4942d0be617d42f285c518d6439c85c816f01020a9c3b7906b0439088e26d8549285a17cc2fa85e5209a088a1ebd3192401088e27291570e260a845c4876f0b6a41ac63586470e0616a460d90e6809708a40ab804b1e8e1224272822307ae11268c3801e87af07f474a422389ca12241eb801f044614b46f143d7a6661d9c3b587ff0ebe378c27284a500722b7a111cde1054e129497d404b8032139424482a100961c4c1eb801f2a323aec02080690b6a00ac27f8d8b257619bc44295b9253a54742b6826904fe558c1118ff687af07f465884e50e264ccc3b790770b6a050c32c82a10912050c015866f237e48042a2855d06ae0d8c9cf826905f210a491087272792484a025cb8909ca1224389804b003e16dc701404ba6661d9c272871317120064374936314c2380c7db85b5009606dc0e591ff1b8d049e27d81268453055c00c82291cad0a4605e925104fe473a114c22904ab006472142298912054c00c94fd04a9012e31b90a5115a007402586951a820acc1eb931907be08a212ace1502cb07f46d3415782ca055c8268f3504aa055c0b2904d054e025c00c84e509fe1224224801f00d2038c8ab876f0ece1c4c83b877325a607bc17c82692cc201d4b8c8147027e3504148444984aa13940ab8165054e00fc03d801908c6455c3b38773013a4b4c0db82b50cde41342e2842b0352426481f8ee501b603b458d874b07ae4792215c2b3069f12c4175c33b0b4a2eb212ac15702ca122412a815285234f448b390c284ab19bc00c904d1c760a6c0a181750566391c900854b0b6105d638c840a82cb055c0ba81651e6a50b42f285f50be634842449333054e1dbc835821d003e20946f1421d8a92136c2e28c6b03d3439c356416583d205946fa41e989b61524a1685e50bea17cc01f84e505421c4c8ab85b50ede1d9c635906b0ee6191c04e870315aa509a0bac01902ae12240a985c502ea348471d8c7509b61524a1694f10bea17cc24090e7002e45fc2d481a90e1e18dc12a4175803253f46d3415782ea08740ab8f711e8e1394389803f22ae1d9c3b992d300320a6c2448d8b1b12025c27f866f05d6007c07181e903de2a0c22f8a5707d62a820bac291043a055c79a93330ece1dcc272803f013a0ad43ff802b012e006427f8489084a007c0719277031a117c76893330ece1dcc690834f073e09846928174884b17440a186590115105e2a993c9069e484c20b429182ae0874148848909ca0a84a8c801f007e455c3b387ff028619bc90091bf0a4e154c24a85f923e6187220bd0670b0250448bb4291891213941509519003e00fc20b82b505223ef220bc48909ca0a84a8c801f289a16d48ab876709ca00fc0a186590ffe022a1fbc57702b203b41c896c2869f160c20b408b891219bc8df92010aa6149c24a85f90cca1874393808b22ed087600c821d1c850bae0a193c9005617448df92010a4e15742a6921306ae0d8c393939f221a09a48488cfb22aa4b0a10ec48902a6055c01f801909ca122414d821d056a0274148d2c30ef609a483b82f7085219bc3128661244108763378e57191e323401593c9028646fc90085270aba484c1ab836310fa1c9c9cf84bf0cca185c8884165894a1394a2e888925f6207c1758bf882af055c0b28de302ae059410e816f09fe006404b80e109ca0a840438769104214241488e0286634c64161d2130add0a4600c84890b6e007c3378a83044f0acc1f583f3244d05960b7888b003253f4721415789fe006404b80e102ae12240b28153003e13fc00c809701c206141fb416589fe) (q (ReplayFast.packedGroup 6 0x35f490947a582662bb23d0c77d0ad11d4e24d84b08e7f0a8485b91568e7b3bc4a2d8eb68df7036c735817d1c511be627792ac8deb129caab46e9a0be46b22bec415051d0086b1980210af9115622a8ff08da737d414b8b8a8d93129c70144978aae125a356c19b02d10f0655083c1152515f634e86ac885710acabf43b58da60ed220bc57d082d0dfe36b837e8d7f129c5b8468994c21a2235dc6772c4d1ade27290c685fb0bf446f46b1acde2dd22f0c4f10bc10a7614e8c2c8d5f1abc89846ad8d2e552234ac4e72b691a269b18d4c8ad301ec2b446859eee45bc7b2466d803e3c6a330cf65032a3d32294c6d30df21a9c29585290ad5197e342855c8cbb011c80d465b9d523c5c0dc8ee48c63011c2d8c3b70b61187e27b86110bfb315c2d845b3955a3c0a1ecc1af07b258ca2d8d27b25a20db2283c7c71eb50eee59b8b0b05de2c92172c1d505c90ede36b957682ff05fc7ad43b58d7e407a0bfc17f0a0e398a1c1ca7116ce2df40448b0b076e0ec41dd8b6f170a2e641c183b48b57292452a82491489168e7fc9069033203922d0c5b71bad164e026934f246a039a2c7c7f1009e3e3c9e1458384d201622bccb730159151e2db8eba8a5b0a640bc45238b6e06e49bb45219aca31e4664451f89d23cec7628eca875714c41d544458676064428f42d585aa111418e43ab867631f47d683ab0ed5147e73d810a8a3b00642478f228367128c0d945078306388a280c703244d13f629b853f0f4d12968a4951c8927128c9224491a1764c74763448f803249c4778448ba5c211da243c0b51ff111a67f581568133075c3b68fe9055216dc04c42f38542021c3b68fe90ede41ac1798156843f087c309445f85422b8a215c18d03163d7a20bc70f25110ef60788e14861f1794afb42f3861e57da175c5772bc50b7e21382e482a72ddc969408b81da05ec085404b8b96136c0ce857f264a16bc2a3870f27921a9a00cc019009634c4a2e85f904d219f431240198096122404581530032454c6d3408badfe022a12ac5f303d306a4634409f8da2125204cc18d0e161504187926481175b9415381e90096027c04c808b04aa1394a8c42559c0609f404187670ee649dc3ff876f20d60ba4029803f09ca3bd46c5867d0c4e18942f285f924e6125420b8f888117027c0f4804b013209540258489003e020c3b387731f7a0ad401f82eb0c6e19cc8a9808305d2014c04582ab089e598cb32823104d23ebc2f291af18c62dd2045c7670ffe19cc8a982e900a61394631845b210a488404582df0e5604f435e968685d7454c32d8e0684ab122432e801e83d35b94025809f013207a210dc5532c6907a67b88489054e4ccc3b7906b0436007c0c685b724ee09546fa827d1dca4f4c97b85e52ea212c204fd6e5013e0264179804b03d20bac02580bf1c050bce0258099013e07a475d82eb89ca461a0f4c48903d2007a143c45b244907a68a9962b1c060ba402991530cb6381c0f3d363224d06b633e8a62813f0264025809f035a14b47b841adadce3aa204fc0990096122400f82a722a65784174878f1be636cc621865b03d1026615380830ece1ffc3b98099009600640f3809f007e4b4c0db84db0a92120400b8015285a17cc03484e50cfa170c63595d50ade159c32581ad0aa604845c084951f1e238204fc4db0a9250b42f985f50bca4134041876f20d601a427282eb20ba16d463590e70b521c0c17982871b7213ec04f864485e71dac3af87670ffe00e423442eb8a9250b42f2904d094a0a1c26d8549285a17cc2fa904d00d2170c63581271b710a1e33e82868523197c9aa428781061dac899876f20d6122400f92730b8657542b78def025a3eb4005844683cf020c3b387ff0132122400f804b09ca079c01f8a431bea170c13e867d0c4e189475c85f90d8646f424a42559bea09547ba41e78132122400f804b2dc637d405f81e684ab09f476d421d8d26500210dd1531be904ae19d819102190266025812b2dc2086c04c40d58ce60ba43c7827d00565a6406a421b85d21e3c2e2942d0a9217d42f98c6b21ce45fc0b781a901021dbc3b38fe10ee63ef415a846b0bca116c33e9201042a0c7c134873d04a5026625293330ede1d9c3b58fe10fc61dcc89992d322a60a9c62081e30cfa42140ba87031bce58b419d819104d20f4c126800b04660264082412b82565b820f4d1271bed04ae252804b0256030c174878f0b8a116c33e908502ea58ec5e0922115421c3c1a38acd224e4874549837b0e5a2a641ff858e82570ba43c791530b8a36cc61584db285a152415393330bca17d42f9876f21ce1ac2025c12b009609520d9c0830ed61fdc23b85e50ece1ffc179861f2851012eb7f804a8257297c025c12b04aa04ac0258f4b036604ac32d8f46836706cc24481e9003e50b42f282a7168907a60d9812b043906ce79a812b825606cc0f4828705d6455c3b48821287e13943b3877321061dbc43c807908c61224315939b2c220a4400f829922ae1dbc83592730bde17a4ac586e50b0a354410d42918b6a050c32c8d5303ce02f48e7826904fe09e47fb907105210bae32d8f7085230ad41de4287825606cc22f421b850e0a648ab876f20d649cc2f785e92b161b943b48821287e1dac8999077030a086a143c51f105d07a60258f75036704ac0d981e90487455c14c96f083d3) (ReplayFast.packedGroup 6 0x39a21bdd1570ede1d9c835877306f60e4e2db81c51e550dee7c491c31c0509be75d8ebf1d123854273951884c71fc48f3860909ee004c36b85570c3a4aec88d917683c3007c7be8e5f0d6e546a051c04b0366006407380690146078427c804d27f233b49a78ff122c6183409481db2ac6052c566836f05362a0c1598283075a113454c8aa108020e4ca8786dc83c3206c00f8f7d2a36397a051d0112bde028a0d9c04b0056028c244805508e206cc0718aaf240a04fc2558acd101e225c36e92c706f6098a0d9c04b0056028c676860d27f2127c023848900aa11c4034829b0ab612940d984b105662f0c5ec84ab101e225c36e92c70db210bc1378bad0d522d820d9c55719da181c24f9091293a110c2af8743090a1ca48bb40a3803e00647be8e5f081e0a840c694a92a321dbc25984b520d64e749c7404b9e86012c7b6846101e23adc03d81b30146172c1d884df034e45846ff81e11f0e18ac27791c30eea415c40985710a3616bc2588703053e562a0f0cf4322c237fc0d385cb1b0235f47e98f790c1213dc3f886110c4a4c049b397372116078492b43b19e8639941d58dff0542020c3b587f70be24b542ea8c1c84b30a8431582bf09de2e6ca908fdd208e420cb8694a70ca60964a22803b08261f321d5c2a101061dac3fb832a814706cc7b680f11d6e3d0c79180a3075637fc14d82710762523c7c343b1806604cc1388fd300b23de43ae875b09ee1fc43ca877326ce414477843ab83663db40518f4301e23adc791802907563e1c15f952b10e21e4c1f343aba6b23db40d980a300523d0c791829b0be2529425884310b860cec18a8eb9068e09fc1308a91151a11742fb85df182d09862f882692e9a094c2b78fe10a621fec96a40a39e8603c475b8e650542020c3b5875f059e3e1c1308dff0066170c0518f790c124f0c30e82690bca01648928b1c859f0a84041876f20d654aa130cf431d6e3c8c73280830ece1dcc9ac8f790a3a4b4c2bf81b704c242641c884b12c9e10c419d83cc83673db40788eb71e863e0c0d983ab059e37fc01983b11f0e18ac15f91c30caa1dd438f90572b9e1bc47ad43b19e863db40788f8303660eac1678d811afa0ec427b86090c22125c9e1861d2e6e0ece98c91f324010ec66ff8fd31ef10b3e7c18f6d08c200a406482cf1d6e3e1c2778f43057e01ec545945109620a7cae795df150621c4ab982830f26066454c82f70762295a167d359059d0eae1d58f871e863e0c3158f6d0536481a1d5cf431eda03c47918f8303660eac8ec8f6d1bfe3d0c7e98f790c1213dc9e186110c3a125c140838d1f063db48f9853b026628e21d5cf8326b23adc7bc8f231eda17c401f84ed0a7646b457b87fb0ff23bc47f087850f3d0caeb148b32836739945c88f6c814713b40d9404b81464a8c7a18e650542012c7c396f122ad012e1958f431cca0a841ef84db1b0235f40159111090217942f985f50a62439c025851b01b60eca195cf431cca0a848ab832b0ede5bbc7c3432b9e46455c3b5875f06563adc1d58dff04e200cc87943ab9e460cac75b91570ece1dcc26d802b091e4444240964f096217941d5432ba2ae1dac3af8d811afa40447bc80a50fdd028e051853306551cf6ae7886b22661ec41ca45339f0614cc6ff83d509623e842f28f4304e20a7c331c33b04a61ec443595f68a672b84906940b1de255cc0b781a50a6212c4076833b0e16109608592990b310cae7c18f43084a12c4385829f1e863c8c7c1818f1f42502c2f28531065510967918f431f0610946ff829b04e20abc7fc8b672e9a1e92212d40b0a620a6c26e91110bca3c8c21284b10e16063c195c43106760f4c19587de884b0a6c26e91110bca10947c3927310ce3edc15790e1295a1cf2212cd811afa4d642088f791d6e13b401f90e115ee3bc2051cf831cca028c2128f870c561d4c3158f431cca0a84229848d8a021382212cf431cca0a8421283df9bfe455c3b7876b1fc21d7c899848d07be3de2246cd811afa182427b863523ce198c393861d0aae45da212cf431cca123475b82a126b23de4276803f0c6e14cc2588197010e1d9c3b987ff1f7a0ad42124533807e118c150807922ae1d9c3b98fbd25a60ad40db810307ee3bc2246c2a12022493c7bc8dff22ae1dbc3b58fe10ebe44cc1efc3df096200e41388059025a4804298844487bf114c3af80391b0235f41388059025a4804913854527924242051cf431cca0a847c18f2329521d9c3b9853301463adc07191c3210654846ff8f7904d2468a051cf831e86399479182a129521dbc83593970e0e1c14ae78f5b24e61794315864920ee1dc40c680791af635fc2f480a31bfe039c13893fd1506238c52b82f507be0ad454c934f181e21543ec91b91039028e0158d7d1b02444425f848d090a14c47c18e651e4652a43b38fb70ede41dc313826900d60c4c17c8ef12ae606bc9c8842901da4e542da80a28a6714cc7a18f23096210c47c18e65031a0a84a54876f0fc61c2c87a45339f0e3e0c7328f431e460a84a5487670ee61f1c75b848f1bfe00cc3b5875f2921123e6be935900563de47de848f056a0e7c13084c30a66120a3e3d0111ef23e0c79182a129521dac3af87c70fdf37fc3e9c271007243ca3e3c4fb1b0235f401580410c6e4f2442682e1110a199c393860b0f8e3eec24247c79b02)))) (q (q (ReplayFast.packedGroup 6 0x8a611484b0814b028c02580a5027507ce1de8e568277006472f83ab1ecd029602580a3005611c402a81e3003235a472f8f7d1ada0a8409d86b71d62050c59991bf0a6215140c9919f0aba197c22f876f0eda0d5c1b18231095641dc7f08fe9273e20440ab82691fee1d5c17c824d0576534a051c04b01460294781826104b6378c9518f350682129c8ec84e90b864abc5548ed103e60684527425b84c23494034802900323cf49518f35088e12c42e1802306760db4a29825a84c33c0c0348f470b66098474a827f1bc6039419490751e690ca600c8f3d1f423fe42f2829521ca0dba13fcf0300323cf42d98f4726b23d2ca1f8c7910423b4482b878884c301a404b834106fe078600c8f3c814b09fc05281e10146012c1308e89065203949518392865334049ac83451e56043c2f28fa10be23c5a130c04b04fe02940f080a304c20394951829b15060ca4294859d057e2a2c141924b153212c4193852f0da516767ba8a9f1c0d14a675483e7953e36e2194c4df09ee1fc4009808f035612c42188683154216742cf90c50add0986951834526b2011c03483e704c214a42f8852f2a560c9419487b48a5300a46ab844706da12c4a29833b030e1fb2130d359005236547ba85c3088e12c419d826106da52ec12d436d8b86518c3128eb92c5a051c09f860d17821d0420d836c84c317c43138261158d111e2e1820709920e221f3c34500523aa475f85f12a560f9c4358871078344cc3d88793294a4204258834f8dc2111a1a2c295053e5dd4258427f814a0784051804b003e0064758827f1bf604cc5bd92a31ecd09fe00c92a30b860c547b3802905363ae413f8345294a12c419d825b84c22a4a052c0a50096028c0f0834f0a52039412d839387622aba12dcaaf072616dc561825b159a1224324860909ee18448f393c31596315ca7a93010ac62ae451e8ac9111a226442d90530eae18042fd834b0d0e1c8c568872b0e621cdc0ef95c1159e2a8453183c123b914a602580a5014607841a793590a523c5c6808e890a673cac297c29b0dd514a602580a303c20d3c9ac80a504b50fb615f95dc84b70a6c12d83e70b6e361c7b886eb1d750f9e14d943f21ca2084413881f0be2415c83b88791d5235444b2958a84b73afc7c484e918f246cc3e88ef8814b012c05181e1069e3e842f280a501ca3fe414a825b1a023a2408785291e55096e05280e51ff2400c7d085e5091214a41f3825b04e229c212dc2950bca5cdc1f68617159a5cec5498acb15164b1c12d888d10b6180415f854721c914a60348262814b3e842f29359014a3404744863d1e55029626e80a526b2502c7d0802d0a5e0a6c2f285290b6e361c75d810f1f1114be023855f0aca127430b94628a5317945e890e501123e240c48b42869f007c35b80191efa3ac48d984b118f2438477541e18146012c07881e1254600647b3804d09f2355c26f80690536170c67693f90c0e156c8f0864b0af206ac044834e83c303c4051804b03c23dc478b80191ece16dc14d90111eea512c315943f2366208425887d1055e3b944c283a28a3b00a445141e18096028c03481e106ff137427c940b1f4201347fd860727f20dfc2b085f507d719342af87410dee14a426943e79c06381c2db829c83c30064034801f1efa16dc00c81e11f423e042f2829d853643920f0cd6d005a1374ba391e28147012c03480a31e06390c14e8e9501c60fac1f38f35091e07846f1448f80323cf422ed3592e3e3d2a1f3c0191e7a390c6928c1f054e170c85c83e715050fae7818d351e8d0dbe1318f4a853b3c0c00c8f3d1c863494034809709f201341a087f11e96139c8c38f47209a307c0739355054e4d3c1428a8283c3129c93340a5a22252d4a7540a3809601a405180a503c2038c1f5829d06de2abc1ef842f85420dec25380831c0e31746dc876f0ece104e687907710f225921bdc2a11aa23aa47ba8d0f0826455a14ec37b0b860acc1c4829d1745104e3b7887920ee1d9c6a88ea912ca3dd21f5c1e10032038c00f86b71cbe1c4c15085b51506061452b83e785660a7638c83eb0e91078603480f11e2e395c15080191ece07840738df5269e455c15a876f20ee09be13882f483c300647b384f91cae0a849ac8f750c56170c1c484b1030a226c8a0829c814b028c02580a501c6006447181e106de09ba1efce57094e369a1d8cf17094e375a1c9c6c91ee109be14d826f0726395c64586eb1cd90e4e8ab852d0ede1d9c83583931ee25c7c7c4438998ae387c84785570c1a181c848874908861134318436f959a4f0c9ac860909ee1844980829b2e6e0a0454181df06de0e341c482b314c61b7451e8aa1075a22643ab91dc814b03c478b8e571ee20a8400c95191ece4044a2540a3809601a405184db014a038c00c83b104860f362e1942d0a924c8c2f985f5082e31ac29786a6876301a482682630032007c75886b71cbe37ec150915715061d9c0bc87730b6a4ab42a482b315563baa052c069014a413407380190486127c27c934f183e4d54142837b85362a0a121cf810486397a0d9d12926a9029603484fb202200646b68e5f014a0a840738dfb1506455c3b790770032397c6b684db27fa0acc214871927921a0c59d859d2b39028e02580690366039c471801901460784131829b04de0dec2968da7171639b21bdc37b2da2) (q (ReplayFast.packedGroup 6 0xe762e1864a871341dc43c877304b10e1624f8d44870718ac1df436f8a621c0c1b6d42f25a90d1614d85f10c56472a191c4610f42470a179c74908361d02162c54909b6170c20b8c7284ff0a7c0874221844252d42b0827f22210a2600c904d1cb909fe25f849884cb136c1e642638e920f0c3a3425b836e3efa121d12924c508a60cb944f07f9089e0e6839d0d59088e27c93f919da157c2b085db07d60f6a110d4eb097e00ac9c6848484173e842fa802d016e0d7c8018347044d05161ab814516a10826111877483ff3ad4a908f8482eb1b749638ac9070204320abc7290e8d04ee0cb82f2814b06e40ff40a385120a0c57384d28097012c05280a300323cf40ab81751d2a04ec79a974b1bc6129c0e795da827734943c784dd005a120c24085f30bea4a8c2a28f47027612c40118347032a20320bac097016e13e4026834120063fc43f89163041608249114157814a012c0518e4302ae05d479a848f1bc650942538aae839f18249e1861d04d2179435f41759d2a390c00c8f3d0f1e078c0ba80e10ba2098c7a58ac3159a073c7a386af0a922ae20e7c8e328924db40c984b10ece295cadd819b1da105d600c8f3d26b23d2c31582a7266605e43b785b520d619042f291111f1612fc7a383890e75055e00c8f3d1a4a1e3c02687f11e964fe4676862b0c1a181c1c185570276422c235848c8277114c1b740a58096055c05280a30276069c8b084df039e09fc110817504524cec2538c5d076508a68b083e682eb069c8b084df0442171400c858503c61924294860909ee1fc4018936702ea301460393390b760adc42887e10c0105d630484a702ea371c25886250c3a05ec132840c844317146a98d571d5237d432581750066181c25886250c3a0a7c13485dd291e2eec7ba82b52321073e0d380f1016e1e6c52b8ee502f6492c258413b809600640ab80a3039e04ec07083851cbe1adc6fd8f6705425db209dc13b26b20db41108c8b1cae14bc70a4221ae3e3aa41a28f74839f012c00c8157014603c46a98e571aae096c7b34157814a4a8c05285850146078c826815701c217142a48ac315721abc56641578096028c052904d09b617142a4815720224fe4676855b0c1a15bc19184e70c564f3c159829b13062a0c4c282152655055ea7880191cbe37ec12180db02ad02960e78229014a028c0258211058a08847c48ebb1ee22fd47014221877a0fdc27480330442129c5bd85d526d108861108f7487ef3aa475f85d108c2129c27389ed2b6630142c39368877b31746dc8df5076714bc7034393853e12c21c1c13d0ab646fa110c62b057e3f7432a87750e3e415c91095cf04410b16108827f0fe200c429482c51e5a4ce2162c38309ee315c3049301092e18442538d5305890e0e27b8c570c124c0424b861118be0b16845861d24421cac1d9427f803237ec7b380950a71084616281432e9608420e7c2290096029405180f11aae354c05b80191ece13e40268ff122c6073c67690110ba218345724229814a028c025827f04520e0c7d085e506a20ef41c983df853609c41ea866309610f5e1ea91330f620e5425843bd98ba36e431e8e0686a318449e1828106a2098a1c9cd871d7618f47c44383803208a401684dd0d6e35a46b68dfb1d6200cc2e891e31f421a3c14d8271291e4b0c7c082b50e4e0f548868665096233ec30b83828453483406481a5083e08a4258427f86be02dc2588fa10bea0d1c114c33b1525089e27c804d093e2d549a78ff119da458c16c90710412185c72540a580960294114822704fe03841c2caaf07be2abc21787f1006218dc294915723222efc3b3427f844e08a405180f1093e354c72b825ba2ae1dbc8358ced20224fe43068f750ab64e5c8458500844f08a402580a5014609fc0708227191a38546d38263006639b431582bf06122a2c32a85f90e3e189417e9220844f09fc1c28227068a096a113c2a115063e240c9822714ad0e16304863723220ad48518ff684ff40449fc8ced093e18342ad827f191a502213fd01119da18349fc855b064617e424f804d09f209fa1bfc2b505ea564caee427f854218ac273871304fe3624845848c86df4244913427f854218ac8ab876f0ece138483588790b22071413f95dc8647127c6c8940884ff0ad490f89268453012c05280191cbe37ec15082291ece03c435b976c8453012c05280191efa37ec72f91570ece1dcc1508079014608a435b8eb101c245cc01983452202238c54181b71f020ad431b83f71dd6040c15942298032397c7be8dfb22ae1dbc835819302ae3e04a248229272d055e27d8e5f22ae1dbc83b906b054235b46b493fd05c210a443e922724421c0c39587b30c8e18a42f293c90cce189c909825f07ad029602580a3014a055c13f815726b20c8c1b68345191614bc72b4345aa4209a41a2436d9cda0eac7ba4345857e0a845cd85e50c4217e4aee8329a19221d2191d35904b509fe07880bd269e3fc424f8d5305ba0b64af64157970600ac9ac848904b6197413484e900f60a6c0ab862b057e09fca90832305ea322c73480070f7e1ee46874157853609a40a1847100aa078c7368f891666455cb178ff70a620e143b7876d09560aec0c990771fd220440ab82f90eae2bbc21b427f853613a42968509191609864138413103d096e75d8e151d7e0a84315849b09c2) (ReplayFast.packedGroup 6 0xc0457c8f2b15f20b1c00f430186023a2c2db8133281614c4adf929924f10c06180801f08da3ac2180c78f058f13dc01686730c12315c2c792bb2075057e3c7815f003200b426e8585058e3bb466482cd055a4aac39781b0858f587c77c415f89ba0b1c00f8f2b055a18dcb9e813502be45f2163c5b702661f4419d96f504eb062413a8540842337d41c982110f1e0ec496f82c7088e0ab4067870909620a943c888c72cad0b1e22380cf28ae0ac40d28013002e4cd425f84c50c56113c27380190602119c0199527051a0ad416393d50ef61dcc43c881f0ca650fc2fc85b51ff608bc6a293188603295c75480332a4e0a3415a82c706024ce452280572cc24c64517446782fa39ca223d0e10c56066406784e70b0a00641569335011a12fc26184c5002a004c00b8167051a06dc15a84470cc2119c019809b0ef621e4a808ffa88cf065474c4447948e0a943e843b184224b7c1d843ed89f201342ad857887630ec478b43cd8c5615dc273943f2e2a208440f846708ca210c8ce8597202e1c1c1e643b184220e4c1d88ea90066139c57b8ee4879b1c1494843b189ce43841d8872129050ec6783879120d6209c1d893f087270e4c7ba43abac3e007a1c9c78f00320e067b3837b89ee315cb1b42118422395a173c0192c3e3942108cdf5042207fc3c7837b1eea006499987670ee63d9c1c08ca7056a0b9a1c0cca32c6d0dee7ba8233803240447b3421184660842173c673029e58da144c2a70c565922119c2a7266618ac3b496b309c108467ba80192c3e3d9a104cf6923163c620ffd449096107f62db96788287573c15f88710f26183a09cc70b0be24b5408587fb097656a2085c84725a900ee01d904d0001032632386430bca12ec86e848480e7006472f4001807607f409c80010192042c28180191e7a01cc72f410b807600040648e650076012c09c8503166615140a2802b00c6050c2e886590ada15741b1939f0002114c094903f02de09a4859853103fa0eb402a80810ece1dac3b68fb71f0e44cc7f48f4303fe5484ab98e7702161652039c0190056050c7c080731d6103260648bca800300040fe803a8277006472e4001800204e601d802b0272012a000c03b209a084400084b10a0604ec25880191e7638f4a248f3e82773d047a29449042238fa000c03b0056012c00081398cba02f630c861b211e12fc8884001809600ec09c904d017a140c599853102760a2400c8e4918f639841c98e0f0002573a09dcf5b1cce396c7088e630412420a09cc0c91f42186c8e740bd807604e428184b102864134015813b017904e601d904d1eb601fc2818b330a0e14c48ab84691d6a35dc6b983891f0902f600c8528807702f401d8f3504220dec09c82e7007600641c082331c790e061bd857b05cd08ce0a185c50cb206a4025806326b248042298719079a08ca1bdc03b1c8604e401d801908ba2e4479d413985ce00ec71f837b035200ec2e2930302710dee01d8f411c7e00ec981954285cf0eac1bd803b05ce0e0470583bf89d2570a1c0c4b105520e02173c3ab06f600ec1738e0b28e239021d5c37b094200ec0a183ab1c7a4d6472292010c56008c2f883b38a62599a1d5c37b0076123a1bdc03b06f638fa1c0c1430b8a442a1bdc03b08d6020c3b7906b009619bc7a2862b26061902195c4e71d2d0b9e25882a72c5e2d2c7494139854e0eca01dc03b017b012c0318b27017a117c5938f6c807700ec1bd813922c2395a0e0c33b0322041209cc04b06f645842818447007604e402380630b9612dc0e0423385ce387a0e0d1612056006415982331d56455cb7e876f0ed641ac89992731d32015459985310a9604ac1a3833b03822eba119c01900aa020cb17876f095621e4403885b1eea2e6ca90944507d904e600c8e511d463da4088cd3f1a86157a01dc37b0a06111c1d591610096018c2e5852d008e12dc8b082b3053612242e59161166614c42a583470f7600ec1c18e168077050c23081e300aa01ec11982bf09620cec5d38baf15d20e0436e88970eaa1bcc09c970d25ea044401d87750eee1d3c3fa823f08f108ce0a18e4f065617c41df833b0ff62ea43168baf15d23f8430a83810dba46245d5888d0466216c30144b783520f349e784530e320edc24c82e7a11e149c30c860d0e8a152c81f865d243a109c00b82e7096d111e281837b22c2111c6a38d4b1ca63a942af8f6e888f140c1bd83ab22c2399c59a838286f708441bd804b00c602f4223851b08bf00647b3444781e20dee2238e570a36140c1bd844788be146c1d58e13088e00649ac8e5c88bf2e4428d850308be0d1470b459d8a7653922afc2a10712020a294c5291d5d14b600c8c7b1c1e14bc7304529803201cc7bf451b8422146a1c4c76f07121d9a28dcf6d0a062ccc29883ab0706399a281c66f0095070681c81c08a030a9c0bc8e9489cb13a470a448d89ca1284281950a88bf322c22ac52f1cd9111e7358c850a5d10f600c8eae80e70afc8ab8ff70ece09a43b9807300623f72085c57701da47fc8cc8599020e042c21e83730fb21e34379442f89d249d220dc7032b15104e31b93df21a110362bb8eea87fb00647bf43f789d25ac205ec49f017a11521f5d2ef010d0f9e9a782d9016e3fc474f9070844348140238220879b12fc264851a87871b5424e43bd8f1e09921d9c8570105))) (q (ReplayFast.packedGroup 6 0xfe4142833d070e1a9c91987010e662aa451d805714d903ee9fc855719da183430385f9041603ec15a819b030204220cdc49f0f1e072c0cd84b10ba242cc8488d11263104267a581091c85066e7a594491c8503ee27c84ff0b26435c0db8ed101f6390a0c0c5850d690426040937f2bb9009600d80250cde0d42012c01b004a042427f80e51ff20a542c285b31f4217948728f4a804b006c74a801b021200947d0940b0bca14c47a58ed107aa05f407687510961009600d8033004a042401684dd09fe1e3c2d18199052a3e842f28f4b1a4a49cca3d8867236e070a084c4ff0a0604247218025230e3c0a084c201033613fc0708e951c860094019807903c6347c7a58d231da251242bb90bb030212c43b3876b085e04243b9939b0ebe06dc0df85b5013a114c468822d276243e20cdc19b040313fc281419b89fe03847218e951e965124258819b0c56140499982a70ee213842c88589117e15a2012c4e90655006e00d802503b700646fd40258036084401292df0422006c0ed90110049076e108801b004a076c8c58e070b42161445784ff021200bc6cd41db8422006c01281db004a381c8c584e70b4213fc16582ab28ce05bc01795651b35076e703918b09fe00bc6e694491b3500963c780250602381a012c1db09fe00940fe82b10f1641a40b7957b0b42139c284882110865bd42ca402583b608048e685a109ce14244108843004a0f246e682eb1d8d00962d0957b004a165a100c23b09ce502c29881ff8b42142441088432d9237b20edcda703b6139c8c38dd683b756340c9862b054e58e20afc1b906c904262739564803708440af810925be08440af810900361e3c0ed84ff005e18ac0ff8ced093e139c10081b71c6e064c9b68767041e13320ffcced0bf20134061957d269e0ad4aee8879104e113c324943f0b6a40d20edc58509fe00bc8c58ce503b650fc0ff96d083b720843b481da840317e47f8820121ae0ad418195dd10f2209ca1f85b504c5076e0408e36838717d48bb858122520ea46ad410989ce13fc0e1810903b607f43c58e890b6e520c4108843281614c4adf8e7883b7070c08491cd09ce00b426e92ab02de502c2988e89096216dc0ed94828213070c27f878f045207f43c5940b0a62139c158803302122be4a418cdb103e46dc397410985623fe40fe8033005a3b1c682872f169203b415a830505fe442499c93d5130a25843ba8057048a1e0408442299f4217d4156834709620a9419d867d1759076e099850a8387139c0ed82290386096ca2491871cfd096e27f81db0452070c06f862b054e4ccc27081790ee2162433e88e30ad1070e25896d1287e070c410422983b607fc70a84b10066161411441db89fe076c06f82271c2a096cb68943e84b70aac01984e7103e1dcc04e82b52ce1089e15582a70cfa2a0a0edc2270f1e1924647867d050e0aac164839b03b5089e3c7862b089e19242e8958d0cfa1c0cb1d922109c2588490e8295044d076ea9395b1051d006e0ed92df058e076c66f84ff20b6118c3c7825b04ee12c464782cb0036389cb2b879084ef0b1c0ed84ff20b61e3c12d8c8f04ed0b1e0ed825b25be397a13bc2cb0186113c1559643063a09ec13b86190c3641c492a91af288e484c37e86b08037072c05580b10036004c25f84c9068605b212dd449096213fc03f802f003e113c06182cb055659b2107c2cb05565ba4ad8943c83cb02ac058801b223d076e3c781db09ce083c00f94831042415c4218019081e13fc12d8e0f03ca3a6c3c5870d1ce9096e273820f003e520c40f87731042415c4218019081e00cc57c93d5056a397c26e802d03ca096c76b8d2f055a2d241a6425b803e00642c284ff05621e2c290872e841f006410791cd1c1d083e019820f239a00642c28e4904531e4425b886a844f5be4147420f8032397c0fec0cf1795076e27391870512007a0afc15f03b6083c8bc822703fa3caa107c46d03b7057c808821102be076c00c878f05ae19cc0a783e51cbd076e108815f044e007c20780190f1e096c98e876d1fd20634339840d045248442ca84b10e0614c42288b3b0e861cac163820f03b604a42b542c789f60b5c059801d2cc5096e98e876d0f56096c16b931d0ed61d7c03f84fb0b0a02cc018813300b209a433984fb05ae053c05980132576199c302801b10fa59dc90985812da60b5c0a784fb0166006c0098481090a4aec26185f50be642840b6816707b2185c35c4227844e462c23642278f1e079a0afc21102be0b1c22384691b1e089c73644b78ebe123a113c78f09d24db43b3877322021db47f4876b22661d7c0c9803324ea01ec0f1858508b6174433e958d24420a1cb1d87030dde364c24782271df215dc0df80ed0b3214c4900812d00b245d49d889d8891f563433e845b24421bbc804871d240217d409685832ced089e1138fdf0986119a236c0191f0111a6163878f027b174433b845b2c764884395872708d217cc1ed813d26323e3cadb44698cee116c91087270e561744b1d96870c3a04f43028f6088cf00548f143318e561c9c19844478422111c75f4229855208a2163c15f058e119c7958d351cd9119e163815f0f1e0064180801f1a6a397a163c78f058d111e1c983b180323ac21c9c78f060313dc62b86730c1218d481d858e858f3afc00c837b1d61057e8e6815f0f1e) (q (ReplayFast.packedGroup 6 0x380c0ef9186835b049c0928dd7026a078480881271c0d04960468135024e006c27f81ad0366025487080cf034a0494158844f041e123496f81fe841f37e48978dc283ff113c2da822f0456108cb3841df89d236e20d6c08d026a1e3c0d990e128ae004c15881a5266a12fc24c8ffb076e033c22792df0c1a06b4220831d0c320c5a0d6d4db26320892046c1ff011a04d409381ad041e06840ef801f003237a41568187054a19f458d41df8f1e04d404681ff035a083c96f84df034215fc15692ab002a004c00b8167247e1f7460881df2cd60dac094849d0c0e40f42b5420f8032049c6fd820b841604d43c7837a8417049c6d3801b024e5c7c7034209803236d20d6c127026a02340d684b11b8e4b7c0ec8dd71b7206e4156867d054a2d5a0d6c4ff011a082406f8135024e07646eb8dc71b7206e40d64209803204d4093820f011a04d4093820883ff049c7018135024e1e3c0ff801906f637ea0ffc20b011a04d4093801b25be0fdc29d81fe8417049c701808d026a049c00d84b104160064107d61f1bf5082e105820f1b4e139c8c3420f831e16dc6d4931d05521c2c3b6876924ca3fa441095708417366ca248dd88413375c70381e189fe00ba0e7c5a12bf61412046c08d026a45ac0d9410b8c564b5c9394093854a43da046c4b1036604d4093801b021606640e782a50be2033c23884ff055a47c404680931c0a004c00b84bf098a2ad4939828d09421a1443382b51ff620f4b2341cf833247c4703862b054a481a085ce03032a371c385853b0aee042a0d9c1271b4e006c3cb81348337008c2f8836c826b378c093c127003611c409a85f10de904d627f84e90681049e09a92df024d04d600d819b0366073c0f084df094e071c59584b11d7e06ac09a41e1855a082474441cf803607840d982ad0036066c0d98209003e5c240e78f2a8413137c0d393348367006c25388871c2a006cb8480191cbe073c736419b824e4b7c0d9819b0032587c75841b38366006a0e7c673039d078627484a70be23f9c5b287f30fee1dcc41196808337066c00d83f70387129caec41b3894e0efa0cdc01b2e123e22093c01b105a049c00c961f1cbd049e00d882d2e1239b204dc0b7034e0f9a00dc01b01363cd2091cc57183e06ca00dc01b013600641de8f3c8037026c00d8f468137026c6fa809b03b6026c00d83bd1c05026e00d809b0246049c22f819b00324b7c758419b8f1e4a8c00c8d65005a1374156973d12b2007c55183431dd1049eb0f812381364b7c04d801b02463dc47548f7522d6137c09381a11e2e0ab487092ab0fa200540c3833b054a403c5888c11067d049e8b584e90cb645cc3b9881f287e16d40ec82ad0cfa2d5caea8022824700b40918126827b471c0864127a6463aea091c12317e208a2091d1cd005a4c8c0918aa31de9048e01693231e4d026e04d8123024e08ca09dc72b1f1e3ae2093c78f0036026c09190110276136c16b8673285a053c09341238032026c3c783810246026c00d878f027a066c180801f076213a42a484db003219cca1682a70be617d42408083002a1dbc3b387e30ee6329c8b992ad056a06dc0a790e71dd6061494493cd2c661c0c258839106760f420cdc301027700647be41238136048c17341278be617d40934123872601ca04dc01b0f1e026c0918f751cae070c09d84ff005e3c5a09dc01903c608248c580190b8a030c1c2813b089e06a40cd413b82763d320e1cf7309fe070c0178f14838700648c58f64833708ac88e81d11f1e590a091c09b03363dd409184ff01be089c72b412389fe037c72b84e702463a0474c862b0552062c48084e12aca179438185b50cfa59dc54183070e91048e25882a902f216d4315867d02462a0a0cdc09b1eea0a2472b413b8c560aa4b2441098cfa488204dc01b0f1e026c084813b0336152433e82c50b86159c2b7855902920d5413d91ec833753c42a485c509b6120416580c30026005cabe8fcb0992132c8bd8c210b5104ee27f813b00323dfc01782891e3904ee72e8e6b09fe416c644813b097e19f422d958d24420a1c377957d0026478a09dce6b19be13fc82d867d08b6563491082872c424d6a084c09b003604243c784f9093e307c9aa93f9285a155c2fa912882133e2409d810883031dbc43c8bb72bb904ee31584e7054e4ccc270876f0ed233b43818879104217e4a1f864f0b6a1c7cbaa410989fe39ac017918b1c69026e00d878f0302026c03980191f020a9cb768900813704ec00c8eaf054e026c084418180360602012d099293e0b2401241818f1e099475d81091cd20a9c04dc45100660fdc27f808302f21d9c2da8773194e026c15a818101be59c433e8123154218ac0f78f288303020c3b38773194e0ad4228867d2b1a4884381921d09c218a413341099d7639a427f810901be19f41538179150616d4091862b1f11048e33e84e125fe1c0c2f28749060e59da084c03302123d7c24782a9245d042622d862b2b1a19f49108703220a51d4377962109c2484c38e82950bea46ba07dc6d70785009609181de8037006c6f1801b03c2009400d8f34804b006c0129011093e1e3c67680fb09ba3e84a0585f50c2a088a07dc4ff0f1e03ec2c285b327f2155c676860d0c0e17e427c804d093e039c9a78ff122c60fb415a9563021205bc672804b073e1134848861907f6) (ReplayFast.packedGroup 6 0x5b34046801b1c2a39b401982bf053609c496140f981f20064007809b1cbd03e604d812719da13e4046801b05d213fc07c804b00c618549f38be10a9e048a07cc0f90b6a026c9fc855b19da18342fc849f001e023400d82e909fe32347368e69053609c4b68908b009618641bf8c8d093e13e49a790d70b2606dc10690711c4e15bc1c791ff02fa03b42988335219903e604d800f2d9a1424413887920ee208482b809b19da17e400796cd011a006c17484ff1cda18acaee864f053609c432182b50e3e0be4381934f21ae10a407382130e89026e046801b05d213fc28180f9013604920bcc33b1d310496046801b1d523dd401982bf024903e609a809b254603e2092c29b177903e67d085e509ba00b4046801b01f2049414d827124e6523c43583d71d7504961ef8f8881f30fdca0585311f421794046801b05d213fc0728ff920060a540b780f924e6439443387732386151c74440f99f123cac2db916c8137023400c817901363d9a051d25f09a2081a04dcced0c0e4044046801902f20e1407c84df024a02dc29e81a72496026c051832d00c60bec694412580d2137c046801b00320e1417484ff1eea3c5c14d8271024a50fc2da804b0c9618648f081ab0b4a070c258808915490496046801b053618ac26f8821104e415c83b864304821c0c25881ab2b3903e69fc855b0aae33b4306901109f20134046801b003205e41c282e909fe03e405b8ff122c6012c031861920e24c64845920121e2392a07cc08d2896006c7b88f751aa2355478b80f923660a6c13887d1024a3b9415e807d02ee0f320bcd2a3035a04d47d085e5003205e405b879b06be400c0b784b11efa023400d840d098105e600c81790032023400d829d1f0106b67d0808d00360ba427f8ced0c2a012a070d1b3031e2202007c08d00360a84041876910421dbc835807f024e038400c8135103614242da800f285a136c2a485e50be617d463592730c8e35bc996400f811a006c15080830ed2208403f80e1026a206c2848019001e05e62078f7c801f023400d807f01c20a8404187691042006409a881b0a1216d43b7887920ee41ac174800f1efe18ac939939716b24ff438182b508521d1438f864f0bf24a3c90e97370e5a1a7437b81452d5e0a02007c08d00360a8404187691042206c284876b0ebe1dbc7f0907720d61d9c00c8d671ad63e049fe8b5904e249cc9cb81c508060ae435985e90e0a003c0038465049a01643458373249904d6046821100350386046801b05d213fc0d680e1026a08448ab876b0ebe1d9c3b9876f20ee0a841fb871327fa0fdc75f917302f207bc795413589fe023400d82e9035a0384046801b054224048ab8769104250fc3b7906b272e18ac43c90770b6a1acc38184e70c9200645ac93fd057204d20bcc27127fa10a40bc41b380ae28ba0d6c1ad024e13e4046801b22ae1dbc83b82e909fe09c45ac93fd056a100c9a7859301ce435c9a78ced0c1a013427c849f2022487c10681d103c610a415082e909fe4804025854900c6186437d907115fa2c3472582b307de0eb499f8b0e835b33b42fc808d0036455c3b488210ede21e483582e909fe139c31581b3272e50fc32782b50e0616d438f934f21ae44540734127811a117c0468e57024e023400d91570ece1dcc75491c304223dd2093c08d035a025c046801b05d213fc09380e7269e0ad40f981b38302455a093c4ff011a006c1748127012e07ca093c62b09ce013427c808d0036455c150871309c21dbc093818082f313a40199173170e05e20d6d0111ee904d621487450e3e4874327944310ba216c3eb888d181e1b6454d41278b6a1c0c15a887919da3fcc2fc9606824b429ca1f40a389f2028a07cc5b71e2d02e62fa8122811b076c09380191bf604d4b0f808d026a077c0938e0303b602e409a80f9024a02340d984a1024e4bdcb0f85231b850496093812500d2007c61a963681f302340d690e1017203e409381251bb2148c6e441b389fe073c17485030365073e0d98135024a02e41d595a329d106ce0928127039d04960ed8124835b02e42748127036606b40ff850910421da48ab8da6835b006409381ad1bf506ce0d981db85d2080409380f91c0d02e609384ff01720ba407880f90a0636ea05cc127026a02343c781db0416082415880b88417076c09a812701f21cd20edc20b024e076a108c4ff041f0ba428140f9841e03e40938c5d0a5d083e27f80f905d203c40938db881f3023409a80f90c92077a07cc08d01f243840938e03024e118410786951b8d083e09381251bad07fe2d08e0283870fb49fc4127953e049a07cc1c31b4e13fc0ff82e901e2070c07c84e7054218ac8ab87130ede1d9c83b88790ee658446dc82bf07125c3417b81ef186107fe00c81c304165c7c6d041c388e213fc253812717ea4fc417488210ed2455c0f940f98366070c07c8da70b0a078c27381ff054218ac8ab871309c21dbc3b388790ee6411c427970c83ff13fc17480f11b7103e65fa84ff05d211c40f984a709ce03e20e1c1b30386369c0d984ff05d2070c07884e708c236e415f91570e261dbc3b3906b20ee21e43b981c503c2315412c41c389fe0ba407884a717ea4fc4410876909ce455c0e18e12839f4e2c0e741e18d9a1b3c32b41df8e32114433e85c305e6488a0d6c1271b4e049c09281ad1bae))))) (q (q (q (ReplayFast.packedGroup 6 0x26e09a809b00d103ee09a80d500d204e407bc4e909fe003c01d80011aa23cd478b829b00323d9c9ac8f7501363dc41309482813710fc007406981aa04d400784b1021e05949ac818100d203dc7a5809b1f1103de27484ff001e00ec07b943f290602962d98d870a5d01a606a8135021e003c0b29359096201a40c084e90a12208441490570fea1eb4052959b25a903de410905701ed029607b8f4b014a3be207bc62b012501a609a84df01aa043c0078165005201a42da84df0afe47f40d085310b5e1c0c0cd40698b6a003c9ac8181008e12c40c380691e963be42f88023086206e419d80ed01ee04b484094630f7e09a42df40f783f21ea40824069801e011c07d8461096213a403d84ff007601a431585f10046024c085886b0ae21fdc00d92d50a62105c2b380f70aae44aa0c0c4ff001e00ec7818d010a65059609a80d5021e04e627f80191ace3cf429785031f01043e25884e9012e13fc007803b0002355c6a88f351e2e008c04d843100323dc47b393591eea0afc08794ab0bca196cb2a91e081ab04d400782e906ba032c01488a904fa035400c8d6d1f925aa495282ad2a12425426f87dd036104d600084ff027207cc09c81350032003c6458e431cbe4d6422a4139801e04e427f8135164e13942f881650962060473486e92905060600780191cbe4d640ef4165801e04e409a80191cbe09f49ac8e6d0be218ac64782e906ba0004152809321ca21ac2da91330f6219f4b3b8625069e5ce4303812d07b504e600791531c6d04d60008e56824f0a9429d819502710496000845e813716dc04d41238be20a72070c33b074d03568a9800e817b1a3434c85f72ac102e60d085ae813304b41a7401b8a965742000c4ff0036140c000401b80360004b318237003a02340078085005609f433996992a39006e00d800f26b2000200dc0b90962006c000800f0132035400f40b98032003c8268f7c811b0aac1cd973c80e709f4339951500ee5a6402280432135006e007808500024a9c18080728003003c8268019000202347be4001803202e404684ff001e000405f803b081e007c79f801b01c2398200dc2a1003502e600c808d001e000405f80b909ce13fc01d801f024602f423595188247000400780bf09fe00ec046840f01c302d426e804100564444038806f2816159430d8ac2817b13fc007803b003e38f48d98e488173006404680010172139c00780bf09fe003c01d844881730234000800f017202d41b040b9801e13fc05f803b081e007caaf80411c7a31fca1f829b21ca208441388290bca210c3c090770f5a444483384bf098614c4adf8e2106260e7c849812d0312041c93781fa8003023405e83fd011a02f421e80bd0172048c00784ff00020234aba93330ece1dcc0704123811a02f405c8019001e13fc00092a71cb902e6091808d017a007c00c8f55017239740c580191abe358c00781d7055223fc1c485e52d3e3cea05cc0bd0246023400c8f5501723cec6af829f25ce043a091c0bd011a10f41fe808d017a00646af8d6302463cec092855f1cb9049626e80191abe19ac0074123811a006400781251cba048c007412581965bea070cffd17da46ea05ec0bd001e13fc046801f22a6000205ec0bd011a00640708f3f1d6613a463c91b31dda3d64870951b1cc1038600c80bd0b6e023407081250dbe3a3a092c5b709ba006400791110bca439414a9069024a067c01141258536147a070c4e7003202f404680e11d1e546c70740e1817a02342db943f10421da499980191c7a31ec14d8260817b02f4046800f00323acc69a92a71cc102f604680b90032139c2db944d1cbd02e6953800e811b0234007804709fe3ff4000408d811a13fc05e80e10172038a070c221001d02f607080bd1f11048eb508ad6817b048c007804704fa424c05e85e515ad048e070800f024a39a2070c0e102463cac153801a81c30384007804704fa424c05e85e5054e064c47f412581963e84a5a940a8247003c11080cb1cd90386070800f0442032c71b40e18b6e003c023827d212602f42f290e5052a19f4007804704fa424c03480fb00562d24312813f0c1a1294164857d063102f60238d38803752a43b488210b6e142425984b50035023600784ff017e023205cc04b001e502c7d08047017a185484985612cb10236025800f19da4fe402386190c2a54ea00dc00f005652a40c68bce801f02340078df5026a049405c808d0036038400780e598c236e462e855e817302e427381248173039405c80e1024e05940938ced0bf24fe42ab855b011a006c09280e1093e02e431581230b6a0a8400782e909fe012c031860d0c0e538c84590910e8a1c7c194864e824f33b42fc84f9009a02e4092862b024616d4046801b01c20a8404381270ede0ad483588791fe6190c32787032be502e600c800f1bf601a4070807f011a006c17484ff01ce048c00784f9038607fc9cc80b92859049e046801b054206040434125801e381a091c00f2bf6023400d871301c30384072c019001e37ea070c0e501c2003c6d340e1805a4c8c09a800f011a006c17484ff1f42179409180e1024a381462a827f1bd50496007808d0036317470384c7096103861ea80e08247003c6dc40f9873e42ba072c00f035a369a070c0e506c1026e14f80e0801f13fc046801b05d2140c04d80f9001e) (q (ReplayFast.packedGroup 6 0x2d7c19943e78b9a175a199c671283e5cb428683330c6e397c2798671274a13b401f8c8d2b7217c48d687f30ee61ffc7de82b50cce19a42fc872b24590cce2e38e6885a319e406c84f306661314174835d04fa01dc0a3813f2b720b4205ec0bd0a050f96076817127d90f7e03d85770372480a05ec20d019600a4174878f0ce609f47e380bd2d520114021906e87b3459ca8e43d7a6b237d49ac83d707b20f6e15385f124b6380a1ecd72f26b208221ebc3d9079a0f5a1ecd3591b4d0f5eb0f850287370e6c10543cf824e08821e6c4d92e590c8626c85cf01a251aa16ac123019608820e4c4d907e906660cc82e90f1e033c33982b1089e0b541909335097e130c26281c9274a3e3a1e4c4d522690f0e01d820882b303b40ac95cb0e950f0634991ea848f0e7c12343bf9dee49dc7bf43bd8e160f3a1dbd13324f10ec60dc8ef88757025c32d83eb1dbd0e9e1048aa3033d0ca693e92d284ff092432242458492091432240f389e603ca13bc89d096649d2079c4d701e5078697b86fe838b0d0c71741bd84ce071413b827f0abd00f631582bf09de10c414f86e30c1e52ac3df87bd037a415c3b9883d0c8649cc7ee954d208e179c01e94cb219617fa082c185057e13bc1509157188e0ca43b5800303c244cc08283250abd0e8e3159083053610220bbc177031a09821cdc1b9033d065687084b100461c2c0ca833b027b04f43224397873e28d21c9c12b09610096012871a87130a9c4894385a4fa45ca195c3a30eea4c3200fc01f065506960d282b1266d0e066aa8d510abe3cd21bfd0e1062d0dce2f892d5054a4baa1b6c2a308890d4634e8350869f58541a7401b8b86006a00fc0d9003d0d7e11b925286a31a5c1cb434f89be178216dd6dd09a20b6a1a6c46109de01ec315834c85ff33e467e855f1e010a362e9913c8513378462c8c550abd042e144828d0abe089a07dc10b01f60bfc2af434da9664b521a3cddd189231142af434399ce338c2af8efa868341ac8fa412b854631f43b7876b1fc244cc0958b9d067f1b840e0433d8322221c007cc7d24b2003a19ac4df068e1b0436395ac865b13c433f86a2865719fc014827d2d6a552a0bfc27d01b219fcb5a9514800300040bf43198002141a18bc0012ae50c560008d82861700045e64307800243a2181c001199d0c060008cca85ff000462642fb8002313a175c00118a50b9e0008cd0858f00046bc42c58002399a14ec0011af90a360008d76851300046b9428780023c9213fc00119e109de0008cf484cf000471942618002388a12dc0011b0909660008d808483000467b423b800216e2119c0010b7908be00084ac845b0004254422b800212ba114c0011e89089e0008f40844b000468a42238002345a110c0011cc5084e0008d74842300047c1420d80023992105c0011e4508260008dfe840f00047b1420180023daa0ffc0011ed907ce0008f1283bf00047b741db80023e1a0ebc0011c0107460008f84839f00047a141c580023bfa0e1c0011dc106b60008ef2833f0004778419b80023bba0c0c0011d9905960008f7a827300047bc41358002396a092c0011ab9048e0008dfc821f00046e9410b8002377a07dc00118a103de0008e528173000471f40a580023ada04cc0011d69011e0008e90803f13640148fb129f60c2c8d04019acee1794085400f86760434082847300163eb2000c00f09fe011c00f8001164e0064b8f96bc800303dc0078047003e026405c8041024a1fc467685f9000202947ba40f7800213fc007809905d200ec78b40b980023aa2052c62b09ce0064150800f00aa41ccaca84e10ede21e425595dd0c9e201c15e976481330004007883500023aa400fc00f003e4d6402380a50172455c3b587f722661d9c3b9876f1fc241dc83584e90e2616d415080fb2a3203dc6c78d93013103ee007801f26b2029405c82e90301007e02380a5054213a405c871322ae1dbc83b87670ee613fc00782e90076007c07b840f0ed61fdc8998fe120d616d400c8503054235c46c780998be2565c96a873f0c5a18bc29885370a7e15bc04c94fe81ef0afcb8681ef05ed02e605280470002003c8ab812526b235546a883891ee9029605c8047001e03dc22e80a501ef003c05c804709d203dc9ac82a7266617c43b4882101f61422085d5431f1103ee007827d008e00042da92fd0cfa59dc381874105e64ba207bc00f0172011c9ac800f04fa00047ba914315ad03562e196a48173011c00c800109fe02e4797971f0a063cfa05cc00f04fa011c092971f0be202e433980d50002107206ac797003e006427491871ef902e6007827d000219f475c80b90b860c5205cc0192a863dfa04dc4df013502960008f3480d300ec7814047826a13fc00780d5007601a402380b9014a03dc59385470032048cb5e40a58002003c00f93590a3a3a0474383451d15011e034800f026a13fc00c804701ee2c9cb5e4047801e13fc09a80d500d2029405c80f7164e18ac00c80291d621064acb85f1008e21ac43883c121c903de00c8001001e3aa428e8f668173035403480010aa9029627f800f0076007c28e8e88813715fc05c406981aa04d4007806901ee03ec9ac8181013602947c48c7921c23be2052c46109d201ec31580a50a125c5441090570fea17c496a952b0c7e162c7a340a589fe003c01d85b70149) (ReplayFast.packedGroup 6 0x173c00080e5041e53c42a493e701b631ac2f281e91e96364414c8271010e1dbc7f082530676095425841e98b9e083c2a48c6b27ce135c0c8878f0be607a4258812b048f04b4a0c420f841e586c0008f3503223dd210ec0011f01083e8c6961b01ca083c5c78f3c841f463400080e5032248c47c0419181ca00cc6234103873e5644081416ba2a600ea072c0e5032219240b5915304110646072800102d6454c0eb40e58002083cb8d961b01ca08740c840e5812e03946f185c9246d08760c982a7010e1dbc83582470e061c2c10e84b0848f4e5c6f142338002381a10ec67b0815064614480011c0902f663e876d1fd2064429d95430e1602f210dd15302b1083eb8d8e0682d700ec07d81d68283099c01782c481f3082c0ed94150271032eae78431274101ce298836c8003018403980010b9e0f22000c16b01f201fc065807302821bfc00082a9041e07743b5876d22663fa40768211062e1c2c65b81c0828303e415380cb01f205ac0ee820f0ece3edc06d80ed042205041c8850305565cf2107c0cb033d05ae281806109b615242408017285a17cc2fa80f900e6171463582e900a6439c8bf85a902de06a438186ff055205ac3b787e306760b34b7590ae81f3140c0308073239a0832065c50300c201cc2e8845b0cee58ec174805329e2032c27b86110e924bdc86791050661032e03985d10cee116cb1d806105d2014ca7892f70cee116c2e8958d24424f243939213043a1c72039c06116a601cc10540c98dfe152426d847f248e1794095833b04a6015c547407380e60324065839b0412067c0c2803304ed032e03980c904120614019813301021dbc3b58fe10ebe44cc02c826901961bfc15485032cee179419f40c98192082a065d2f70a050326030904d00e603241cd819f06ca0842064d359019601cc030818526da1db47f4876f20d600ac07c86ff05521c2c06440f9a6da1d9c3b981391f7a0ad496981b7053a0964030820f0a9a091c26192332222177c07c420f80561204261824681970184826821080e7083c039820d0416018402a83a700c2032ca05854d09ba015404b878b0dfe08440c7829d0e160d443629009054a0cec10d40cb8196082a10dcbb1152a2bac59740cb80aa01841d3805500c2025c3c586ff04221c2c0998139031e018401684dd019614c4152833b04ea04343c3877f0fc61dcc1e981ef25a5032e240806080e70824106850300c202140658072841f0184951820c82b35c6c01d41458aba0514a3c40f38bca09a424540958c364e92030c23300c20254019807b03fe13cc33885c72c36440c2e7851101a213149d2821b01e629f404087670ee63dc46a98f351dca083c15085771ece118c0ac8fbc81e7086c0308095046607fc27986710b9e144426293a522060344b0d85c70066354c79a8f71041e455c15081931ece1d9c1f584ed0ffe06dc48982b50cce040c2fc860b01e64342119c061043601fc04a81ff00aa025c5b580951e2e018404a81ff0b8e086c5e980810ece1dcc3b5875f0ffe19c42798033026601646a98d5704d258dc7b384ed1f7a0ad42e68511098a199c2fc84950aa6583c2b383c123e5086e04a81ff09e65d0472b4159856a056205ec5ed0bce02f20ddd2d31f7a49ac1be93a28333128c27681332bfe4c5c3ae875b03761fd43b987ff08ee11d47de937d0d4a179c18d40bd8b36166411985750ae64afa04ac19917220254030819900fe02f402a80971b12362c10d8f4724623df41078b6a8437362444384a306f63df20ccc095017a018410d81990ce213cc88185cf01a244d46468c8f098a083c2498e5e8333018405e80950332086cb0d82e908f64c7c71b8ac106f6397a10dc4f32e8239a2107c5cf226a131433884f30c12184424b903b263218748f9856e833301541e6814f812e2daa04ac095041e1e5c2814095817a0184107820d0422015428180cf029e02540cc85eb033d06660cc81270dfd053e14e814e841f02f40308055053a082c10892c5012a0dec28140bd8b8e02f20a9c4f30cf244da05ec061017a083c23d8b8f0272073c0a7c2592c6d02f62e3820f0b8e02f40e7961f027102f62e380bc81eb034483240bd80c208340e784a3017a45ac10540bda5b657fa030c0611bea02f403080f5041e171c1ed40f5817a01841048de30f2e19e4279913701ea2e446ea40f5a0e61dac70187f72a7102f605e83cd01e9044e07681710372054a07ac0611b4d03ce1d2821b092902f61048061817a0f5c03080f303fe5c6c78b40f381ea07fc7b381e301e62f4c03f8f350542044c04383eb07561dbc3b381b70fc61dcc7b88fbd056a5cb426182470962434421883bc81e73d9c79a82a10226078c0c280f3075503d60ff8b5f1cad02f603082d103fd01962a991a680c303d405e83d7063e0184b8d8f1e80c30b44b8d8f0322ae1d9c3ff82a124920ad401f84ed09e619c40a785cd2e5a507c26295b90cd2199c39585f9092a154c2b6806100ca422494e431f87ae02f407a831f0b8e06142ce8f7c863f02f407a90730ece1dcc7de82b50ce2053c01f84ed0ffe1dbc7f084f300f618dcb3786690cce17e430584950aa60ccc3e28295063d0cce21083e6863f118485782310e9617c495494be80eb01d418f812d2c1903d605e83330a0609f407a82108667140c1eb867304fa107205ec3d7017a))) (q (ReplayFast.packedGroup 6 0x44dc26484d7096231f43b5801b0ebe01641348eb880cf002c7b340618016019c7b3806700ea0184005803f00d64c743b387731fba3cd2035c06b1e65019e07d803f010a01d4277806700c206140828111263a49d43b787670eda06dc83587731fd23f747de8d211a4a0ad401082a7019104460358f4681f701d4088931d01f61d9c79e8773238637ea088c0611ef903ee04293450bca01d45cd8f3c80eb00047c080750002019c00580fb1ee90416042805700fe053a07dd31d0ece1dcc96981b71f7a0ad43b68fe90ede41ac0c2808500ae01fc04b8f4b1b223654150802116d6032626a8c292c82484c38586e7220d01d600080611f11019e000806100ce0efc0338001263a057c3b38eed0ee60ec4969406780ce4c740af87670ee63b448418eea80cf01840338cd71d9e334c2af406780c249dc7be40618002002c0c2806700c201ac088904d05423fd41a3406b857e49a2030c06100163dd2030c08500ae01fc04b806080cf002c042805700fe025c79a8061a09a2daa005c00b01f641cc3b7906b08e201840648f4a8017021403396c100d641cc3b591330ebe1d9c230818500f637ec019813300b245d42f882a7001501ae839876f20d611c403096d90192381a033d0730ede41ac2388061020a5b64033806b17220324702406ba0e61d9c3b98fbd056a06143b687ab010a036433f827d2d7e16d403a406781f63d1c02b847100c2021403f80972a861794b09960f0cf6037430e827900ce01ac30994132831042e08585e70bda15cc2ba970a820b2e447be410181b25a7207dc0fb297d027e367809e81f741cc3b38773025e4b4c0db84ed28de06141509277020a0aec15b847100c203ec6c7876d0f561dbc3f180850a6214ec6c98ef91f1204042e0909909ae2144258975d0f9610c4381833707a5040629d85311df23e2484c84d70b8212c4bae84310e060f4c080823b040504be238806101f63e02085c22f08e9041607d90730ece1dcc23880611f7a3e0207dc2a120e61d9c3b9970d0ede41dc07d40fd9d5a583a07dc2bf21560412042c00103b6021402b820a810b0214b0281fe81930a9c94f400b80161dac3fb876f1fc24aa423c4085828a0324085812f010a4db43b3877301f6015c03f936d0ece1dcc2c281af09de03f415a8389041103f61cf82ab05d21e3c16d96dd051606dc262863b002e45cc17591e2810b04bc08580c90002015c0ba80850322090407e419189de064c83987670ee606a493a8191013906a63b591330ede41ac3b8827d0c56064c0188003000e424c2b4812d020e14c42c590670bca0a9c3224191836e161402b807f035e0ad416d417580aa032402b807f02160eb40de81cf26da1d9c3b9876f20ee0afcb8682a1020a408417b412f82160eb431580c9032611c402b807f012e04bc02a817501c606f49b68a4f117e34ec3b8822b0ad2201c2ba87d50732292c1cf818106060c042af41758002021413e80fd0cfa5a6207ec2ab00562d2407e81518592549207ec2ab06be09f4b5483d9253a54742259463071e00748f6830501f904be08580c90326015c9b687670ee603ec03f809705560a9c1e340fb84a603ea085c0c928921bfa064c2110002015c82684db0a9250b42f285f30bea032417582fb03ae043c873862b20e60a9c3b7906b25150326a1685e509b6152402b807f012e413406f82a726661dbc3b3906b1fc21dcc064814509de18ac8b986450e0654a41cd40e589b61714a1685490bca17cc2fa8c6b265a191202bc0e50552064431581bb00ae5124a4484e10bca1c0ca16958d0215039615380570376064407284ef26661d9c3b99101056a45cc0db86ff02a20b043b591330ebe1ffc0198c4708e2078c09784390fd6224440581750352089415581be835301ec01982b5036e040c0d48fb7064e0ee418084b9232d06fe36786d1092a08b45e241a98066078c0f481bf033d054608180da825f015c37f819109de039499987670ee645cc0db9101056a1dc40198c47020607040e7812f0ad21bfc22d82ab162a06a40cd958d02a20f8c5da41c180ae1bfc0c884ef01ca06ec99987670ee645cc0db9101056a00cc623878f020607040c082e708b60aac2e8958d0cfa0c7458a871107c6085488382c28383015c37f819126661dc40728033188e15dc2b481cf025f116c155897281d70a9c9b6876b22661d7c3b787e303261c2c19d83d303d203ac09781c083d3401c9d891aa837707a40dd4253a386073a0f4c79700ae03940c88033188e073a0ddc05703fd064602b81458002076a05ec06103bd0086347869b0752008202bc0e50002015c0c881e91f124db43b5875f0ece1ffc05e8b911ee902f617485cf000200cc02a84d504e20164096867b051a46fca0c96b709c6154c2938f81092a05144704057ac36015c039c0011e95015e07284ef04a64db43b3877322020ad40c991fb036e173c0f1961b04ea040c2588d1f1a46015c79e84f1227a02f479a405781ca13bc129936d0ece1dcc88082b5032647ec0db85cf03c6586c13a81030962052c68f8d230ed644cc3af876f1fc206ec2518f3509aa04ac096805700e6506213ac4ef26da1d9c3b99101056a3edc3b8876b006601ec768857704ea3cf423187cf0c52083a13ac4f1227a3cd412ac4610ad1094e0f4961b1e8d083e076919922261d3a0f4d61b09ae) (q (ReplayFast.packedGroup 6 0x323c0f180010b0a03ac3bf87850ee61d848808059056a09a4b6e80212cee47b40da91e308fa535456d40eb820e0434074833b0dce05b204ec46302660624019862b09de01ec8b98329013a1dd43bb87b920ae1e043af810d048a0162067c10100eb002c03a820c8193174433e962481430aac2e8845b0cfa01dc91186ef039a40248a68485002a005c5c0407788b6042203ac0a10dfe0dfc03a8077028901d603a80c901421bfc0fe81fe8143032403a80cf238a028203ac07507360c5c0a284ef01d63b1c8ff87990f3a1de407d9173021d03ee03a80c9028a16145a7825503e503ae03a839b062e03240a28585033e47fc3cc879d0ef21be41048b4f04aa07fa03ad0e10dfe01d4050c12703fd01d687080c9254e1bfc105818f028a18ac385940b1f42082429885e502660282006c46125ae01d2003c0eb000e13bc00680eb8aee18ac277832b0ad2000c3ce96a68193032437f80eb039e05140a1820a81d7032437f81cf028a573c433877323860f0a064c1cf019205145c983c281930324870819e801b00348fc40c9828a18ac277820b07be001c57b40a186760a9409e409f894611da04ec4ef00f64b4c1c287750b0e20ca042d1d502aa0ad405040778a760d3203ac2a52c3901ae15a820e80cf00cc15f865480c3021c7d9939680af163432240258c36012a00dd223062247b200cc5f100d5002e03f809700ae021400580610036009400c806100ce37d2012c019000201847038001004a41cc3b88461003201842b48e0300020094839876b0fee44cc00c800b030a0184244953718c201d200cc07700020094099803320e61dac3af805904d206143b387731f6e41443b7906b010a0064277806723f644040db82b5013a027c77282db0962450c035409f84d203f204ec001004a41cc3b38773003213bc88082b5030a47ec0db807700160214b5c8067026600cc7db90511dea3dc416d833d0961006603b80010016021400c96b91f11006603b8001004a04cc01990730ed61d7c02c8269010a002c2c285cd0d025adc26a80191ee901de0428057012e01fc0308b6a80eb14ec085954280c30004042800b09e2508c012807520e61dac3fb95391f12009403a90730ede3f848358771010a002c030952b0be254f468e807680eb027403a40618cfe036403096be813b002c0428375010a04041c0407788c20214005946d0bf20154244862b0ad20a9ca5f85f1110e19142ec822f0dca13f44044075801602141ba8f7480cf021426a9545001500fe1ba80dc804b021400584f12e8a015c7958085001613c402b807f004a00fc0b7819301b6339417f82ab26de220a030d5110ac601da01fc02500ae02043b587f71e2e54e47934025810a4634005401bad7203fa005c00100ae002c795800b004a015c793936d0ece002c02b807b1e3e39341e5801b26da1d9c03d8057001600cc2778f1f08c60ee43ff809f003613bc9b687670ee6440416082b5032600cc93a81b7007e0ba400582db01d612c201fc01b00aa0412012c00b00ae3c7c00d8b8f010a01ec153800b00ae009478b401b8016015c00d8dd6804b13542e08549285a1794033401b801600fc00d800b00ae00940308ceb19de157c77e406180ae01847814025804a0212018c4d70b51009613e93f280370094005801b006200042f2805700ea550c1a18f1880eb00c402b807f007e071403a8531297d01d602b85e5007e021417f85c109ae01ec15380678c56020c3b7876720d639348b2864480c30a840ad403f8002015c7954031810a000402b8c29209a1b0c01882ff1e5100c601f84ed00ae064c9b692750ede1d9c3b5876d036e41ac3b98fb71fd23ef415a803121063c0a018c193010a30a42a284d5000200fc231805700f634247828d0d05425904894820f0e163b1c7878021073e441c909402580ae3c7c005c031004a0184174800b00a6021426a85c10a92217c5d98c6b002e19fc2fa85f3226e439c265917b0b521c0c46a80851766179431590730ede12c483582d28063009427780610016021426a818500ce03ec98e815f0ece1dac3b991331dd604440db8031013a0ad416d8074806300c4001803301910446042800b004a13bc030818524ea47ec0188003019303246fd40fb80ce3df2064c0d9185200ac905806e80d718ac1548fd680cf019c0128185007e13bc93a808500161354035807589624c743b787e3030a0a8c095833b03d61c2c1e9406b810a01840128649001605fc98e87670ee63ef415a876b0ebe061401f84ef24ea06dc93b867f05560b6c6e381330f6e0162033c085001649dc01f802509de0184174805309aa061402b807f00f63bd46c5907324ea1d9c0db87731c9a3ef42b882b505b600840da846702cd0096030800b004a08740008f89010a49dc01f84ed030a4c7493a87671df206dc3b98fbd056a019c0808e0680cf135409982db07250096012800b00023e04000808509aa0614276803f24ee152442f801524ea3be470381b70266403c0d18392804b4134005c061010a0404005401b82020212005c00b1bea019c030800b003602140999277007e13b4231818500ae01fc03d8f711dca4c748fd87670ed606dc3b9875f22663ef402c82b505b606d4035888309920092035c4c3004b059c07491748037019c0999277007e01840058057012e3b9401280850cfe) (ReplayFast.packedGroup 6 0x397c25193ff26fa457423a40758016007c8c6820c80cf007c0088001001641347368b931b4d00ce0058e57003f00441748001003e00cc0ed8e07254605649a5940d22e23dd47958f8103563be4258927102261dd425d9057012500ce00f84df002213bc31580332546170403384b1035650346fa829b0209019e01992a3003e004417480671bea05649a58f170dc63d9a033c011053e00cc00f803d00ce375c06696130065019e01985c10c5613bc26f81a7020900f601e80108067004400f82e907860824105904d03fe00cc01e84b08067007c21f8208803f004400f84b1053e00cc31582bf2386019c3ba877b0e3e415c83b860f05ee10a403a820b0b8a03ea03ac0110066007c258829f291e09a418485f9013d00ce008800125463dd40198fd31f0100ce000918d03b5007e00884df05d2000404b81ab0042076c6ca8d912546170414d82711eea31a47e986a10d223e04190801f055e08e41218f2b076207645a6402197260046008802109de02f426f80751a42073c69292a30b823cd4230807b1f62378c01994ed1e06022404d84b121c231a4768863901da4ac40dc8171231e021204dc075017a01ec00881cf29da3c0c7d88de300424a8c79a85c10c56026c0708ed0811301d400880bd039e01eca768f031f62378c01081a103563b4407084b080f701d40e780bd00224a8c79a8295011201ec78180d1020d01ee03a80bd039e0224a068de300f614c400892a31e6a4ac490b8ed1003e3cf2044c075039e022405e407b852a01d40e780bd00f60226044961280f701d405e80110042073c9518f3508c2170426f862b09de01ec9954075817a004403a80fd22d60ab406a8011017a082c2588109030e0a9419d81a1066a2c42084c02104160824070819e81fb004451880bc81c305ec07681330df203843ba87810f2a54d41d783e481c306e43c186f8817b002c05e8e4280cb01942b340bd8016083407e8010804300040058e6d00023d2c0108001065a076a010c01100024a8c03a8165017a000426f8021254a075a010c001033245ac14340118002001c7c4803f000e00840088e031f9a3d1a008c011096204240108011000e3d1c06982a502660382084c00704220424003961b1e4d04260038f468023001c0088021021207247804109800e06947934011800e002c008805500520d740848227058e0b541588091098a054413e96a88213001c6408f46802343840038ef5000e380c37c87750eee1d7c0088aa3000e3dc2008c03300f6118409980590f0203b40b88011047a54d2083c5f10b9243fc2d6917b06de5942082c5f108c201ec1d9932a81ff035437f409ba3fa026c298870306e503f6000801b8d02554408085c109ae586ca738883003603f4a0c856d0a86501200dc36306ce006a07ec149280e0d548f640fb88361d12067c67b0e8d027606c94e680eb034c2e094e6807f001c0058e688043001c108401f869e13c462b400780ea00fc78680cf0042007c03a80070066470c18487770bf21d7c099805904d2027a003c0cf003e00840038143007e12c48708075007e50cc6e340738266041a010c075007e136401095451e7900860678075007e008479a9613019a2b046f14021807e01d4a0585311f42179400f80cf2c26033431580071bc63b440998194801b18ac385800c803f01d401f801f00e6034c8e280fc803f00840008f4b007e01d404e8001003e381a04ec001019e00fc03a807315820cb47c0407380e6008604e8271019e03ec04e8033158204cc0008075007e136402c875b0ee64b4c7de81b7056a03fc6ca8d91004203f207fc0010762033a07ec0011ee903ee0008f8100ea2da401f409d813a08ca067c03f019e01d4079c0d12c25033e07980cf013a2e4c6eb4021805a00848f140f380ea00fcb0980d31e05033e0008f2a813b00fcb918074807f01d404e80cf268a179404b80012e3600fc080800b1cda390c1d18e5e819f033c0058e56819f00040058e6d019e002c1a28e42819f033c04e409f8cf6189204ec00b013a395c04f81270961027e079809f00ea000433f85cd08a2488cb11874702ae4cbc16d40f38002002c736809f00ea586c0058e370016001c713409f8016369c04e800b1cae002c079809f0612390a04fc075013e014427880010016324407d804f86ae0d8c02785b080a30144306968881f7000400580fd00ea027c2788c57013a03ea07ec14f00e903ee64885cf0cf6422c91392232e6e58b2079c09f0002002c736800b1c8618ac36784890016470c19180670eea15cc2ba87f5191646b42f685e710321f9443088b128860d2c392409f8002002c07e80f30bf2027c6d48da11b3a13bc31582bf0ca621ec3be9082813f03f407985f9000201d407f84ed09461a9440087ff01f61fd413496ad013d03fe0058e61061238f207ec00b013a395a079c00b1b4e03cc3f980ff001618742f2809f1cbd03ce07f800b278a00043b980fd09461874079862481ff19ec03a40fd801639848e18e3c81f71d6c9d1409d8002002c736809d00ea002c6d38e371726586c721403f89aa17348eb96b70d0200fa04ec00b000e389c64680750016369c5c98e430cfe078c27784d500021734b0996b71cbe02740db80fb0a6250642b394d50242501c8f640fb80ea135444184cb099219fc2e696b70016369c09981890066)))) (q (q (ReplayFast.packedGroup 6 0x3cc07e80010a7602541c18127020a5b5c06a4095800213643158095014601f42bb80cd01360344069870b0306035c05e84610a76418cb2d40d7ac36026a069c1c90961033600080950146161406980d1019a2f2c25840d3820a034ca1b40cd80021c2c31580d11ff20a54321800103061c2c016857710da3fa42cc853110bd028e0858ec701a606940878127238a043204ac0010146033425895cf10d61ec489984d9011202540868109005a09c41ca4095800205f42bb807d05361c2cae788671c9a356404a40cd868a0002051c1c90135025604a832101f9000678680eb0066022495180bd019a0a6c00080f301f9000613885c12546136405181330001028e17c82f508620ad405180d68003044409e87bf0f821ebc3af8059000a00e4127824d012a17940009655035631a2075cf0d2e8213c4065803f2a7e128c05240cb81320226b91804280eb0a7c065406f8072122a01dc6a1283900c62e484d72c26220ca0c821522f5009e33d8030804b135404b4007804a1bfc1048043000e02d4593836103fd001e1068007004a1bfc104814300ea01bc0c6803b073e009c298804300822c9c18581ff005615342a2931d0ede1dac8359077226609640ed9129053249cc2f29111097e130c1899093025a051c09f80eb0112154201dc03b0411050e0038209028601d40374143841a05dc10480270a62050c18b8151029e16520a8c1e310961dc4248414f8412009c298819f11661dac899814e828708240138531008602fc0c08577028641ca003c2090086001c185820d26c61042003c209008602fc00381ce829f0d940f69278800f08240218b2703fe41340c280070ede41dc3b59133029e010c59381ff0056009c298804104220c5c9c8819f24f20a84840414f8412009c0218b2703fe1514185854d04b218cc02082e50056009437f95a705c20e7c0e996af0949001e021808726da001a092c49f024900960128208828b4a8c0ff4025804a01d6021904d164e07fa012c3ad03c608240218027017e0094109822700de0b1c14b8f97067610440c381b505662c42012c18f0412009c02180bf075a078c01280b5028a06d47cb82b32cbd009610481e3029e010c05f807503fe54cc0129122829f08240a783ad036a107c9fa414f8316063c1104145875a11ac14b80b8801f04cc0e384a3001e04d20a1c89d27221dac0f683b6800300040bc413d8002328a097c001195d04ae0008cb0824700046dd4113800232ca088c0011941043e0008e70821b0004739410b800239ba084c0011b55041e0008dac820b000473e40fd80023a0207dc0011c2903860008ebe81b3000474540d780023a6206ac0011cfd03360008db2817b000474640a580023ac204dc0011d1102660008db8812f0004754409580023a8a049c0011d0502160008c9880f7000464b40478002011a03acb27008501a672682068077010c05f81ce804f010c59381ff286a01ec03a802b0902121425f84c5041a1794021955f005602fc0208027044601a498e82a70ede41ac01d82e124fe0b7c237403b808602fc9398228804f179402180bf0076455c14c876f20d602140139273050d009e2f28043008249cc12d8089016606dc04a84a5046e5abc0138161012502560db804303aa024e1b281ac8113010416e82d909490216021804105c2569c9b1808524fd01ee03a904d0086557c015804100aa01bc16384fb2b4e18dc242807b010b109c237407baabe00ac020927f014e0b8c04a807080eb010c05f804120ce04fc012909280df002c0e84067a6c629848a58688808b082c01781da8087000405240318a3203640008519019a010c2c28055008a385474480310e06061403040318002135c28884c90b5e05bc01885310a32033470a82a1010e1dbc83592730bca3e2ca5f8ea880c30a840304045801655a401f40438b92035c28c403f80023a52005c00b003e00fc0008e93044e0304b09403f8002007c05f81010131007e0008123001637846db801f007b031ca73400b80160a6c1088649007a00fc7d582d9008213d406080431f560ad48b1862b008a565c43887710f26455c17a8c8719124b32022c2b51caa3fdc8ab82690ede41acb569272808700ac9a284d52a4601c201fc0010c56026470991570ede41ac93995970bca4d14753403d800200fc04c8cab195a50cc74e8067003a0114021803d0cf64d2c06685151542132c8f6806f229100f60008099086200f2037c41505fa0a4a033c001013250340b78e9d019a00a4038806f04d204b403385190b6a0864743843105f21f0c1014067800219ec04c403f807e13d433d8514807f02d40208029164e08041b08fa100e21b141ee86fe807b5c6c743403380023aea005c00b003f1734091400b8002007c6db81230042002c6d2402189ea02ec26c8516803f19ec091401189b25d0a005c29b22ae1dbc83593970e0649cc2f29077024619ec2e6907e800f0a5417480f104020a8424382208003001c00580111c06002c003800100423e22008c00b000e0844b91803f0017002c00f80011cda019c019801105d201d40ac8e37007a12c4315820d09ae17046478c8d00f651b42fc8607256a31a40d18e2680f7002c00f80011cda019c01980111cbe582484140758016007c10685c1000239b400880670066369c8e187750eee1fd43af880300ea) (q (ReplayFast.packedGroup 6 0xbbc5c640058c5601f2001c113003e03ec5c8801f01f6038409794490022007c07d806501520384023800500060ffc02180650152078c00f85cd019619ec28c80dd08a212c2002c011003e03ec03280a9263a1dac3af82a70ede3f8409b827300b2001419c824c80070a9c0c6931d0ede41ac3b5875f0c5644cc01b8003007200d4403822d026644e402f953500e6092402b403780f20a9c0c6931d0ece1dbc835876b0ebe1db43d580370c5603348998771026644e40fc805900b6019c03584b90aea162432285e9047e1e9c3a781170e9901ae31580cd1c9a08b4403880f0f92045cb4d882b2a6a1c1413f40678c5611942b98e4d045a201c3e4811702361d2c292823f00ad011e07d80a9263a1dac3af8047006f09ac01b90f2808f10a407d80a903c60a9c03383ff0692021c44686dd0196011c37f806b05562a12065c5cd0cf6488a043c62b01f602a498e877100ce10042038087080a0a9c3b7906b019a1db43d580cb0ae61d642f486450b123efa066c7070bde1912065c85b01f602a498e8067080e100c3b3876f054e01e4726887920d618ac32094430ca1021e38285750dd9019e98e876d0f561dac3af876f1fc241ac3b3818d054e01e4033808700b2016c13984350fd61f9c3f4880b0f96032c0fd8117019a1c142ba9210819b01e498e87671016063406682a700f212e42b9874b046a08fc3d3870724c9032e315822d1c9a15d42b985890c8a17bc54040a98086026cb0d803e810f0014043827306e20932043cb030869019e1bc81311f850196070862b003e03ec008807922ae0a8424d84e10ede1d9c3b587070e0a41ac83b8fe10ebe44cc32080a92a56300c9fe82710bd20bd415e811301960934002805d00b20de40328067010e1f243d388070ae60332032d1570ede41dc9fe82710ed61d7c02c837900ba0a8417a82bd0c5641ac32085e91fc254ac27087050e0e1d9c24d8079086e01943f5857310160336726822c8197032c0c680870f4e14d4077807281970dc421b87eb0fce044c3e5803523bd02a615c826d05e9021e219874d00cf04c4a4b406598064ff4138875900b20bd43f38379057a10da00fc09501c1004604c80a901a2380c008801f031a036c03295e91bad007e00f82a7010e1dac3fb95391be9019606880cc803f082426a84f511060822008c0111b4e0344033801f0c9211ac03280cd010d0196032876f20d6378cae784b080cf082406580650022019c6fa8e0709aa0b8469b90d102c64294009848080cf381c032801105c24344104867109ea104c1d286370cce182c03383572322298423880cb0ce217342b38fef07821572069c86907c24692068d4550411032e10480cb1bea1354ba180988197034470385310706032a066c1930199034604c8531015208245a98df50b9a19d41538065163a1794808960f0c3a097c05c8280819701946f140b986ae52843d140a98022369a050d09107c60fcc90c406581325a3410440118022010c26c972d00c9004600880bb0411022e17090790c6e045496e40118412004410484d91fb2019203ec2a1208a1382035c0e30196037a032c0890245018626a974280a713d405d9388807b04ac53085cd00c2014c690847b007a0442030c5cd06b61a7c3968063025600846c88c8d054218ac03196d509c1002603080092c36002427a803f001213d427980e1012a03ec27880a5054218ac03c862280c3002427884f309ea138c05280e10136118c04a80fb00f206343158065007e0a8403094a90b12490a032c00909ea16d427184f309e2026c070809501f6063403c80a50d02040404c8039171e4c7404b87670ed61ffc726875f2266161c099807300b203a413493f3013e01942f9847d043d0026021800909f613e407c8139009603c40e781ff00d608347d085e50c36448c104803903b6082c31581331f8901ae27d800909f203e409c81cf0542064c043876b0ebe082c3e9800680d31e6c96f9371062e03c401186ff060e1c2c6ac81fe802b0cbc045400d85ba02a416c94208013010c25f8009001a02dc9b88306801b1614264800d03260c52006c3c50631002602180a100120c5c3cd820c801302840b58209008613ec27c84cb099212fc27185b5001201a44338841002a18ac03e813508c600e44198815097a21d43cc800d0dfe0f1422982610172562c38187450e3e01ac80240b9852a0a6c26790350171003631584bf09c61c2c00682a501a203da03ec0b726e2008c87186fe802b0b1405b92df26e203c401186ff08b2077a004c07d097e002405b879b25be4dc407880230dfe11640e14009801201f42c284c9097e09840e583c50dfe1c2c1e7833b01ee1094298848108fe005492385f502da33ec4da406980d204d472682c480d302dc96f937101e21bfc011845900d1028602184fb09f202043b380d301860b2c3cb80790b0a076c09c81ff08b6393418b867d2b1a028418e40d381021d9c03c804309f213ec0ed8139039e1f6c030406980d2077a068c599173a1912067c0430f2e03c2066c00b1c09032e05f804280df128c03740bd8b9a033a04ac0430113022404a829b019609c405e95a524e502f62f285f11f42025a051c27105364bb493940959e1a00fa044c09521c20254051802d23260224887810481130254051802d23260354044810700021364138873c8147) (ReplayFast.packedGroup 6 0x5a40a68bf6809f00d4286850f180a2ffc0f781f703ea2d6c5798b3d00b2007c5f2840318121d244a9934317ee169c5f74035801e019402280670a1e135c286803500b2013a064c25d0191013e15a8269180a2ffc5ad840503de01dc06d8c0b009e01dc17a87bf0ed21fd40418e2f2bf238d206dc077056a09a406d8bc305ea0a0c66187bf0f822fdc5f787690ebe0c9c1d783710106017421b8c6f1605036e03b804f8542013a01ac50d0a1e019c0228065180a2ffc5f28749006a0bb43c7807700e607dc05980af15e627743a34035978600d40fa80db167900d65e18cc317de0dc41928be5080609a460486cb1c6e020c3b5875f00ba00d464a40dd87e606d206dc3f31f25007e5f2801f17fd029605b81fe813b001c1334071807e010403380a480ab015404e406b80aa01aa008c0710021036610d8010805700ac008402980520042033c06700210136026801080830104008400d84e2003206bc0430bf9016e02d81028127025c3334071808201c2046c07d0f8902262b78627071a18742b381211f4d013e14d804e80ef020406a8065012501ce039808900ee033c04040898102034c06b8073010200fc044942301190226040808500e600fcb6c94230111035e068808080e7035c03980851582024a06bc08100ca0356b098080810b0214007808081a70194b0940d189b20332067c4d7019b00fc441400d853600c417c4001801a0002034c0690001014e02980008197034c000402180420002002c0050a05012e002804a8117022c00040c9800a095a063d0a50001031608c80008187526400040c1823e000205fd3f9000102eeb058000816f000400280f0816b127c00040b399da0002058d079000102be86b8000815b1e6c00040aba7060002054d0110001029e90f8000814b02bc000409d800a039a04dc0ab00010266059800080930124000409789f6000204ac0051e8d024e0028f02811b00147204089800a3c02043c0051e9502160028f34810300140e7407d85c2000203dc005056501de0028f3a80e7001479e406b800a0a02033c0c100010106020800080cb03140004061816e000202fc0ad0001016e0e5800080b3029c0004057800a390a027c0051c55013605a8000808b02ec000404389f2000201fc4f5000100de026800080631efc3e087af29ed00763b795c90ed5003e0308000800b0014000801d213a000400e918b001d009e18b8210801f007442a82e90f1e009c03c800f033e076c09c8463019e07fc31582a703ba1dbc3b3906b0f9e03942bb8210803b0074105801d0062003c0cf4031806e000405f8011004e05cc040876b22660b5c00e82e90f1e003c09980ed21521bfc01f813921ae0234018403f80021dac899875f0ece009c03c80bf0022118c01c917500b100de0008027003a01fc022401b94a6006c5174027804e19fc0008037004e031c86c4037804e007600080c709ea5a0c2628001018e13d400782cb1f9602c400e80492b320a4a018c0310c3d009e013820c80630d5c946402f945e28ec0fa8a36801f000401b85c3004e003c06181cb033a46a2007c0370afe001400781ff000215242e182e90f1e02fc132867d0062159c2b7812102920d541a9845704f622943a3862509f60a42007c037001e1c5438782e9000a1e3c0178267048200fc027866c805f00bc002820c805f00142388037001e1c5438782e90f1e19f4018804f00860004017803f02c9013e0009399230a33b2021c001006e1c542e182e90f1e13ec16b8043009e182c800813b0e8d013e35d923c801f19f400280370b860ba43c78031001e000427c8ced2c6e183402782f32e0d003e00280370afe011c0ff800f04ce00fc33640478a92136c944400f806e00140238001017e00440c2800f01fd011e0008005017e00440a081350946071c0f04037800a00dc108403f800202fc5c78010806f001401b820b000a009c1068001007e19f402386371109011e000931d0ede1f8c7f0818d05d200143c7867d006e00c401f84fb05ae010c97b80010dfe1c2c154867d00620ba43c78f8f06760f441c891a50462450c128404380020d5c1b181d3023100fe0008005004e011401bc00105d21e3c06181cb00ee079c064921d03c900ce00081d32b5d00c6000812520b61d8c12d4027a5be0002012ca4f0366291200dc1f71499001633f8001018e507a001c0010092074c05640018002010c012972d0005000600d80050001006e00183cd0085000600080328007000c0008033012e038404a8005972203ea001c001008600cc00280030202038404a80fb0086000c9a285e5007e4db43b7906b054249ca004c5b50012144a002cb530085000602380e1000a000402184d70036021403d85c12546152407d93e70bca17d42f990e70c560a9c99985a906821dba002c043000215240184001800a010c0a98097000a009c2c28043006e03ec00080e0806f015c02185c1006e024c04e8b8f013100de91b8042800b025c01f802700b6011c04d80432e36010c2e4807909ae004407091570ece00dc05284a31c9a15c4002405b81f6009c021808900b603d4070405b8086022402380d8804f009c02181530037009c00d804280af5ae40214027804e010c2e3804303c6038404a8b6a804f011c02185c1004e0382023c5c7008500de02185c109ae5adc33d8042803f))) (q (ReplayFast.packedGroup 6 0x1201dd60f000900ce00080ba80630004215402f89b20012016c001012900ae0008e6a805300040048e54804f00040048f72804b00240008f70804700247ba400380060be2010c00100123d9200fc0011cb9006e0008f1c802f19ec00240158012395a009c045000900462e68004800f000c003812d03f206dc04c8d1b04c5002e002800b00a20104221844d01ad003e0688004801b001440088050fea1d9423b973100b9002e01e80048013003c0024007807e00160258007000a029401580d9013a01340088fa0800b000c00380b7010208340ff8013041600147d0400780060204003800b26da1dbc83b93fc800f001c06c820a800b1794099800c80070024002800703c6000c02a82590266012c03180a5005a137404084310dfe0abc8f18b4907420a3c023827105360ad40184003801200140038003026600ea001c009000a029404084310dfe0d8400184bf012e13240218021000e11fc2a28023002e009400f801b07e2005200fc003000a0024052808108621bfc1b084bf012e11fc0118007002e0084012804b0e72009a00bc0010012001404084310dfe078c05283610006025c25f847f0046120c00b85450a9a012c03184cb0992010c01080070c3203042f190910d4e0054399801f00da06ba00ac001000a078c21480150ada1d140d7855d243a00ca011c0050012001c0f193bb0ac2159400d87a316320d9c035401b8002008400281e3003616ac0d7814b005d006e0048005010210c437f8429243a1d141f083e3148e0bc4522400380020024002808108621bfc0f180a506c2001c00d81af0296000c014812d00462c641c3803b073e00be00480050102001c1388009000a020421886ff14de299c01783f30496299201dc009000a020421886ff014a0d8400385e5183a0832017c00500120204216843114e6299c53a8a69061a4b1a014c01b0012001404084310dfe078c0258063000e00a438b8739009e15b42b7852722520282014c01b0012001400380278266000400281e30012020421886ff014a0d840d7814b085a10cc51f8a410d561b6c44687d5299a0e5a00dc009000a020421886ff014a0d84010801b003d00860008009000a06140c48220803f0024002926d000d006e0028009000e02040f1802304e2291200ac005085200bc0f8801a801300040028021085202f42e6867b0e9200f400781e3001200ec1da85270ada0054911836306a62c6200ac0010b9a0024007803b085202f433d8749007a0ed4293856d2c76584c01f800503c61cac00a94070f46032408e80c4802b003c21485cd0cf64722004c0050852584c2e6867b0e92003c0f194190ace0484a03962c800b00240698009000a08340528013800202b403080d901020f5426e8ff928163e8437f82950a621794009819b067609c400a401380c201a2002c0010012002c03c808101b2001400983ad03b618ac150915703261ecc3b7876720ee09bc15a82ef1772007c02d88550272009c7c6401f809600dc02180b3014e186458640138016001404086ff18ee020c3b7906b0102573c0ed400b80020842004c20b0002002c01f800f003e38dc02284d9055e024487080131d8e017c0db8f1700123c9a00fc02100ee002c214801f001e33a40148041817e155c2e6803d0cf6036cb7b4029801e0a8404185cd0ede41ac01e867b017a033426287490e064e5c78c872b00fa032c049962d046e185c03580b90111007e0108077085200a479580a92c26033478f84a3003d00a615080830ede41ac9cb8703283500860339612801701dc10585cd0852002c33d80211c6e0a8400784b101061dbc83580290082573c01a8f18808312c433d80211c6e00a415080830ede41ac01a95cf2c26033405e96232446007c21384a3015e3c8201ac001007a2cec05e872b0e4e1c7480486bd011100a600080211c6e003c78a80291e5202a401a80ab2c2500a615080830ede41acb1893968017082c258802900fe01ec00084b1041600a4005819700fe019c14f951e8017000410580670082002a014c00100ce0104014800b801602c479440298052003c0938e2e8053000403384d90052023c0d88067008200fc02f807109b200a4048808f050a0574269408d87760fcc1f1808c81830d641b4806a8137000478a82cf1e51011e7d080a4806b000478e84a31e29008e060838d1631000601a800f000a00d4a1685e5008e003c01180770002099c5cd8286800300d42a484db0902004c00785c30ade31aca1685f30096018c1ce8215040a085c02f80010135011e951803581ba00d426b81fe806b03340ff4023819e008c01a80dd03c607fc95180548047037404280df018607fc0708549006a078c2e18567280215bc090852b1632011c1c587190dfe008c03d8a7a81c350b402586150165037e061814481bb033c05b40db8c0e02ca018c2f50bca00c201ac0d90069004630d8010806b036c06e84d700690376003820a81b7170405b81ff09b600ac95040ab80ce034c8ab876b0ebe0a849d48531019e3ca40548f1d048e4ffa032c55d009204a4063400980124dda02cc0d31c6d013e1b583591632196201ac0670155007e2878035009e01dc00f80590a1a135c261804500ca30145ff8b8d16b60ddc1788bc301b6302c06e843b0fd622449718c0881bb0a0c64940db97862d6c06e8283167a) (q (ReplayFast.packedGroup 4 0x40288ac10016001c0018e5e8017000c00b804b0016397c0058017009600342758e6c8017000c0398001113e00247c04003800601dc0428001001e4c743b7906b016a02a40058087003212c2007c00301aa004c02b4003800602a4014804d1c6e3cac004d1570ede41dc15080528007000c14f80b5001612c2001c003005202d400580a9000239b4258827100e9000e05a800122ae1dbc8359077000609a4005803b061e12c2003c0130069000601e800f009a00940008077003638dc0548008800300b400e80a9001e0a6c00b8021004a00cc005807b000e010c0158383014614c458d8001007d001e00e80250066002c05980a9006e0a6c01091570ede1db483b87ab00a6004400b804d006252fc0038531007d0076007829b0042009400f94bf266609c42f8801d0a6204b401f402f8022009e2b6803f0a4e0192010c0250042009c014c013005e0102013c02500420214014915705421dbc0549077004d009601284a3091214e4039400d894600e400686a50bf2011c30e82690bca01ba013c02700a72e6c00185e504d200ea01ac02f0115001601a80048013002404d405180b20012027c0670009013606980048097014c0024047813e0012000c0011f290116000800917a5010e004800107d101068eb8004807f5064002403dac26) (ReplayFast.packedGroup 2 0x1e804f0006000400b804b0029000e00180730002002401180030022009c00b804d007a0004008800300e6011400394071632011c1c58b3b000a098c04640018006002c0178001000f012408e80c68003002c026800300e6001c0178001054200f4a0393d30bca496a003c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42641 : (runProg 6 (evenMask 217) (s42641,get4 s42641 0) p42641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h54 h56 h74 h82 h85 h100 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42641 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z802 u8 8),Z4620,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5748 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2619 u52 52),Z6861,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3835,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1036 u82 82),(R Z4807 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1760 u100 100),Z6070,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u128 Z2905 128),Z7072,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4107 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1234,Z5076,Z1234,Z1234⟩,⟨Z2016,(R (R Z6329 u47 47) u111 111),Z2016,Z2016⟩,⟨Z3155,Z7428,Z3155,Z3155⟩⟩,⟨⟨Z680,Z4352,Z680,Z680⟩,⟨(R u27 Z1404 27),Z5361,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R (R Z6612 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3413,(R (R Z7789 u47 47) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R Z4696 u56 56),Z821,Z821⟩,⟨(R u91 Z1592 91),Z5907,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6923,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z326,Z3873,Z326,Z326⟩,⟨(R u54 Z1111 54),(R (R Z4855 u8 8) u56 56),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1819,Z6130,Z1819,Z1819⟩,⟨(R u121 Z2942 121),Z7126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4164,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1253,Z5101,Z1253,Z1253⟩,⟨(R u57 Z2076 57),(R (R Z6474 u47 47) u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7459,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z706,Z4416,Z706,Z706⟩,⟨(R u85 Z1482 85),Z5431,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2367,Z6722,Z2367,Z2367⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z888 18),(R Z4749 u8 8),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨Z1635,Z5991,Z1635,Z1635⟩,⟨(R (R u54 (R Z2776 u38 38) 54) u56 56),Z6976,(R (R u54 (R Z2776 u38 38) 54) u56 56),(R (R u54 (R Z2776 u38 38) 54) u56 56)⟩⟩,⟨⟨Z386,(R Z3980 u8 8),Z386,Z386⟩,⟨Z1167,(R Z4884 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1890 101),Z6252,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2979 121),Z7296,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,Z4228,Z608,Z608⟩,⟨(R Z1355 u82 82),Z5163,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2138 u44 44),Z6534,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7661,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z745,Z4480,Z745,Z745⟩,⟨Z1513,Z5462,Z1513,Z1513⟩,⟨(R u108 Z2472 108),Z6769,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3547⟩⟩,⟨⟨⟨Z172,Z3789,Z172,Z172⟩,⟨(R u91 Z977 91),(R Z4778 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6011 u47 47) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2850,Z7007,Z2850,Z2850⟩⟩,⟨⟨Z402,(R (R Z4033 u8 8) u56 56),Z402,Z402⟩,⟨(R u85 Z1190 85),Z4937,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z1957 u118 118),Z6305,(R Z1957 u118 118),(R Z1957 u118 118)⟩,⟨(R u57 Z3106 57),Z7354,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z656,(R Z4299 u56 56),Z656,Z656⟩,⟨(R u91 Z1387 91),Z5316,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6578,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3355,(R (R Z7725 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z776 u111 111),Z4548,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1535,Z5515,Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z6823,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3653,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z806,Z4644,Z806,Z806⟩,⟨(R u27 Z1564 27),(R (R (R Z5783 u56 56) u100 100) u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2626 116),Z6886,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,⟨(R u85 Z1077 85),(R Z4815 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u57 Z2926 57),(R (R Z7077 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4120,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1239,Z5082,Z1239,Z1239⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6342,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u54 Z3176 54),Z7435,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4360 u124 124),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1425 91),Z5371,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2332,(R (R Z6654 u47 47) u111 111),Z2332,Z2332⟩,⟨Z3420,(R (R Z7835 u47 47) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z826,(R Z4716 u56 56),Z826,Z826⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨Z2700,Z6930,Z2700,Z2700⟩⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,⟨(R u54 Z1115 54),(R (R Z4861 u8 8) u100 100),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6138,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2946,(R (R Z7132 u47 47) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R Z4176 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5117 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),Z6494,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u128 Z3241 128),Z7477,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z713,Z4436,Z713,Z713⟩,⟨(R u85 Z1493 85),Z5437,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2376,Z6729,Z2376,Z2376⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3747,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z898 18),(R Z4755 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u128 Z1642 128),Z5995,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2806,Z6983,Z2806,Z2806⟩⟩,⟨⟨Z390,(R Z3992 u8 8),Z390,Z390⟩,⟨(R u85 Z1176 85),(R Z4892 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1895 101),Z6260,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2998 u124 124),Z7333,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4244 u124 124),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1363 27),Z5181,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2154 108),Z6538,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7676,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨Z751,(R Z4504 u124 124),Z751,Z751⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨Z2476,Z6777,Z2476,Z2476⟩,Z3572⟩⟩,⟨⟨⟨Z181,Z3811,Z181,Z181⟩,⟨Z989,(R Z4787 u8 8),Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6030,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2856,(R (R Z7022 u47 47) u111 111),Z2856,Z2856⟩⟩,⟨⟨Z406,(R Z4044 u8 8),Z406,Z406⟩,⟨Z1201,Z4953,Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z6312,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z3117 57),Z7364,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4308,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1391 91),Z5340,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6582 u47 47) u111 111),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩,⟨⟨Z781,(R Z4568 u100 100),Z781,Z781⟩,⟨Z1539,(R Z5584 u124 124),Z1539,Z1539⟩,⟨(R u54 (R u18 Z2548 18) 54),Z6830,(R u54 (R u18 Z2548 18) 54),(R u54 (R u18 Z2548 18) 54)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3660,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z811,(R Z4664 u124 124),Z811,Z811⟩,⟨(R u27 Z1571 27),(R Z5803 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z6893,Z2639,Z2639⟩⟩,⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4832 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1787,Z6094,Z1787,Z1787⟩,⟨(R u121 Z2932 121),Z7110,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4136,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1244,Z5089,Z1244,Z1244⟩,⟨(R Z2058 u100 100),Z6460,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u128 Z3188 128),Z7444,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u10 Z688 10),Z4380,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨Z2345,(R (R Z6682 u47 47) u111 111),Z2345,Z2345⟩,Z3437⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z830,(R Z4734 u8 8),Z830,Z830⟩,⟨Z1620,Z5969,Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z6937,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3883,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1135,(R (R (R Z4865 u8 8) u100 100) u124 124),Z1135,Z1135⟩,⟨(R u37 Z1878 37),(R (R Z6150 u47 47) u111 111),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2950 57),(R (R Z7140 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z570,Z4192,Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5136,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z6510,Z2117,Z2117⟩,⟨(R u128 Z3293 128),Z7644,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4456 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨Z2380,Z6737,Z2380,Z2380⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 (R Z908 u2 2) 18),(R Z4759 u8 8),(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u128 Z1647 128),Z5999,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2828 u56 56),Z6992,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z394,(R Z4007 u8 8),Z394,Z394⟩,⟨Z1181,(R (R Z4900 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z6264,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7338 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z634,Z4264,Z634,Z634⟩,⟨(R u91 Z1378 91),Z5197,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2168 u74 74),(R (R Z6549 u47 47) u111 111),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3322,(R (R Z7692 u47 47) u111 111),Z3322,Z3322⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨Z1525,(R Z5490 u56 56),Z1525,Z1525⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6784,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3578⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3817,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u18 Z1001 18),(R (R Z4795 u8 8) u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1712,Z6044,Z1712,Z1712⟩,⟨(R u116 Z2891 116),Z7057,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1212,Z5005,Z1212,Z1212⟩,⟨(R u101 Z1985 101),Z6317,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z3136 121),(R (R Z7372 u47 47) u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4324,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1395 27),(R Z5349 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6595,Z2276,Z2276⟩,⟨Z3380,(R (R Z7754 u47 47) u111 111),Z3380,Z3380⟩⟩,⟨⟨Z789,(R (R Z4580 u100 100) u124 124),Z789,Z789⟩,⟨Z1545,(R Z5639 u56 56),Z1545,Z1545⟩,⟨(R u54 (R u18 Z2560 18) 54),Z6840,(R u54 (R u18 Z2560 18) 54),(R u54 (R u18 Z2560 18) 54)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,(R Z4680 u56 56),Z816,Z816⟩,⟨(R u91 Z1585 91),Z5841,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2680 116),Z6917,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z317,Z3864,Z317,Z317⟩,⟨(R u18 Z1107 18),(R (R Z4845 u8 8) u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R Z1813 u100 100),Z6112,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2936 121),Z7118,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z529 27),Z4148,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1249,Z5095,Z1249,Z1249⟩,⟨(R Z2062 u100 100),Z6469,(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u128 Z3200 128),Z7451,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z699,Z4400,Z699,Z699⟩,⟨(R Z1472 u21 21),(R Z5413 u56 56),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2354 u38 38),Z6715,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4742 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1630 u64 64),Z5984,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6944,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z382,Z3922,Z382,Z382⟩,⟨Z1155,(R (R Z4872 u8 8) u56 56),Z1155,Z1155⟩,⟨(R u37 Z1882 37),Z6234,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2955 57),Z7150,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4208,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u18 (R u10 Z1321 10) 18),Z5146,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨Z2134,(R (R Z6515 u47 47) u111 111),Z2134,Z2134⟩,⟨(R u128 Z3304 128),Z7652,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z726,Z4464,Z726,Z726⟩,⟨Z1507,Z5448,Z1507,Z1507⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6743 u47 47) u111 111),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3774,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u27 Z945 27),(R Z4766 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1651 128),Z6007,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2837,Z6999,Z2837,Z2837⟩⟩,⟨⟨Z398,(R Z4020 u8 8),Z398,Z398⟩,⟨(R u85 Z1186 85),Z4910,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1935 101),(R (R Z6274 u47 47) u111 111),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7347,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z643,Z4279,Z643,Z643⟩,⟨(R u91 Z1382 91),(R Z5264 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2200 108),Z6562,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3341,Z7703,Z3341,Z3341⟩⟩,⟨⟨(R Z772 u111 111),(R Z4539 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1529,(R (R Z5503 u56 56) u124 124),Z1529,Z1529⟩,⟨Z2511,Z6791,Z2511,Z2511⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3824,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1025 116),(R Z4801 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6062,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2895,(R (R Z7063 u47 47) u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u10 Z463 10),Z4088,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5060,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1997 101),Z6325,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z3143 121),(R (R Z7390 u47 47) u111 111),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4336,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1400 27),Z5356,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2299 u47 47),Z6608,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3386,(R (R Z7771 u47 47) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z798 u8 8),Z4600,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1549,(R Z5694 u56 56),Z1549,Z1549⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z803 u8 8),Z4624,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z5757 u56 56) u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2620,(R (R Z6869 u47 47) u111 111),Z2620,Z2620⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3837,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u100 100),Z6072,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2915 57),Z7073,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4108 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6330 u47 47) u111 111),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z3158,(R (R Z7429 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z681,(R Z4353 u56 56),Z681,Z681⟩,⟨(R u91 Z1421 91),Z5362,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6622,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3415,(R (R Z7803 u47 47) u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,(R Z4700 u124 124),Z823,Z823⟩,⟨(R u91 Z1596 91),Z5953,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6924,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨(R u18 Z1112 18),(R Z4857 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨(R u121 Z2943 121),Z7128,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4168,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨(R u57 Z2083 57),(R (R Z6475 u47 47) u111 111),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z3233 u64 64),(R (R Z7463 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z707,Z4424,Z707,Z707⟩,⟨Z1483,Z5432,Z1483,Z1483⟩,⟨Z2368,Z6723,Z2368,Z2368⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z892 18),(R Z4751 u8 8),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u128 Z1636 128),Z5992,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u54 (R Z2777 u38 38) 54) u56 56),(R (R Z6977 u47 47) u111 111),(R (R u54 (R Z2777 u38 38) 54) u56 56),(R (R u54 (R Z2777 u38 38) 54) u56 56)⟩⟩,⟨⟨Z387,(R Z3984 u8 8),Z387,Z387⟩,⟨Z1168,(R (R Z4885 u8 8) u56 56),Z1168,Z1168⟩,⟨(R u101 Z1891 101),Z6254,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2980 121),Z7297,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4232,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1356 u74 74),(R Z5174 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2144 108),Z6535,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7662 u47 47) u111 111),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R Z747 u47 47),Z4488,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1515,(R (R Z5469 u56 56) u100 100),Z1515,Z1515⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6770,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3548⟩⟩,⟨⟨⟨Z175,Z3791,Z175,Z175⟩,⟨(R u91 Z980 91),(R (R Z4780 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6012 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2853,Z7010,Z2853,Z2853⟩⟩,⟨⟨Z403,(R (R Z4035 u8 8) u56 56),Z403,Z403⟩,⟨Z1193,Z4945,Z1193,Z1193⟩,⟨Z1958,Z6309,Z1958,Z1958⟩,⟨(R u57 Z3110 57),Z7356,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z660,(R Z4300 u56 56),Z660,Z660⟩,⟨(R u91 Z1388 91),Z5320,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z6579,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3357,Z7733,Z3357,Z3357⟩⟩,⟨⟨Z777,(R Z4556 u100 100),Z777,Z777⟩,⟨Z1536,Z5526,Z1536,Z1536⟩,⟨Z2537,(R (R Z6824 u47 47) u111 111),Z2537,Z2537⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,Z4652,Z807,Z807⟩,⟨(R u27 Z1565 27),(R (R Z5784 u56 56) u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2627 116),Z6889,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4822 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1771,(R (R Z6081 u47 47) u111 111),Z1771,Z1771⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4124,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1240,(R Z5084 u56 56),Z1240,Z1240⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6343,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u54 Z3178 54),Z7438,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z685,Z4364,Z685,Z685⟩,⟨(R u91 Z1426 91),Z5372,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2335,(R (R Z6656 u47 47) u111 111),Z2335,Z2335⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z827,(R Z4724 u124 124),Z827,Z827⟩,⟨Z1608,Z5960,Z1608,Z1608⟩,⟨(R u54 (R u37 Z2703 37) 54),Z6934,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3880,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1123 85),(R (R Z4862 u8 8) u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6146,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z7135,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4180 u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5121,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2102 121),Z6496,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u128 Z3246 128),(R (R Z7481 u47 47) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z717,Z4444,Z717,Z717⟩,⟨Z1496,Z5438,Z1496,Z1496⟩,⟨Z2377,Z6732,Z2377,Z2377⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z901 18),(R Z4756 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1643,Z5996,Z1643,Z1643⟩,⟨Z2819,Z6986,Z2819,Z2819⟩⟩,⟨⟨Z391,(R Z3996 u8 8),Z391,Z391⟩,⟨(R u85 Z1177 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1896 101),Z6261,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7334,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u27 Z1371 27),(R Z5188 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2155 108),Z6539,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3317,(R (R Z7680 u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z752,Z4508,Z752,Z752⟩,⟨Z1520,Z5475,Z1520,Z1520⟩,⟨(R u128 Z2477 128),Z6781,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3574⟩⟩,⟨⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u18 Z992 18),(R Z4788 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6038,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2857,Z7025,Z2857,Z2857⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4048 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1202,Z4960,Z1202,Z1202⟩,⟨(R u37 Z1970 37),Z6313,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3118 57),(R (R Z7365 u47 47) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1392 91),Z5341,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z6583 u47 47) u111 111),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,⟨Z3375,Z7742,Z3375,Z3375⟩⟩,⟨⟨Z783,(R Z4572 u100 100),Z783,Z783⟩,⟨Z1540,Z5596,Z1540,Z1540⟩,⟨(R u18 Z2551 18),Z6833,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4668,Z812,Z812⟩,⟨(R u27 Z1572 27),(R Z5804 u124 124),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z6895,Z2646,Z2646⟩⟩,⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4834 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨(R u121 Z2933 121),Z7112,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4139,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1246,Z5090,Z1246,Z1246⟩,⟨(R Z2059 u100 100),Z6462,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨Z3194,Z7445,Z3194,Z3194⟩⟩,⟨⟨(R u10 Z689 10),(R Z4384 u100 100),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1468 u21 21),(R Z5400 u124 124),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2348,(R (R Z6683 u47 47) u111 111),Z2348,Z2348⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z4736 u8 8),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1623,Z5970,Z1623,Z1623⟩,⟨(R u101 Z2738 101),Z6938,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3886,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z4866 u8 8) u100 100),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u37 Z1879 37),(R (R Z6151 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2951 57),Z7143,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4196,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5141,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2122,Z6512,Z2122,Z2122⟩,⟨(R u128 Z3298 128),Z7646,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4460 u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1504,Z5442,Z1504,Z1504⟩,⟨Z2381,Z6738,Z2381,Z2381⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z4761 u8 8),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u128 Z1648 128),Z6000,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R Z2829 u56 56),Z6993,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z395,(R Z4008 u8 8),Z395,Z395⟩,⟨Z1182,Z4904,Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6269,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7341,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z639,Z4271,Z639,Z639⟩,⟨(R u91 Z1379 91),Z5209,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,(R (R Z6550 u47 47) u111 111),Z2170,Z2170⟩,⟨Z3327,Z7695,Z3327,Z3327⟩⟩,⟨⟨Z761,Z4528,Z761,Z761⟩,⟨Z1526,Z5492,Z1526,Z1526⟩,⟨(R u128 Z2481 128),Z6785,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3579⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3818,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u18 Z1003 18),(R (R Z4796 u8 8) u124 124),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨(R u116 Z2892 116),Z7058,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1223 u56 56),(R (R Z5017 u56 56) u100 100),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1987 101),Z6318,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z3137 121),Z7375,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,Z4327,Z673,Z673⟩,⟨(R u27 Z1397 27),Z5350,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),Z6605,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3382,Z7757,Z3382,Z3382⟩⟩,⟨⟨Z790,(R Z4584 u100 100),Z790,Z790⟩,⟨Z1546,(R Z5648 u56 56),Z1546,Z1546⟩,⟨(R u116 Z2570 116),Z6842,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,(R Z4684 u124 124),Z817,Z817⟩,⟨(R u91 Z1586 91),(R Z5858 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2686 116),Z6920,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u54 (R u18 Z1108 18) 54),(R (R Z4846 u8 8) u124 124),(R u54 (R u18 Z1108 18) 54),(R u54 (R u18 Z1108 18) 54)⟩,⟨(R Z1814 u100 100),Z6124,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2939 121),Z7119,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4152 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1250,(R Z5098 u56 56),Z1250,Z1250⟩,⟨(R Z2063 u100 100),Z6470,(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨Z3203,Z7453,Z3203,Z3203⟩⟩,⟨⟨Z700,Z4404,Z700,Z700⟩,⟨(R u85 Z1475 85),(R Z5415 u124 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2355 u38 38),Z6716,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z884 18),(R Z4744 u8 8),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R Z1631 u64 64),Z5986,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6972,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z383,(R Z3934 u100 100),Z383,Z383⟩,⟨Z1156,(R Z4874 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1885 37),Z6246,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2956 57),(R (R Z7158 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z596,Z4212,Z596,Z596⟩,⟨(R u18 (R u10 Z1324 10) 18),(R Z5148 u100 100),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u10 Z2135 10),(R (R Z6516 u47 47) u111 111),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u128 Z3305 128),Z7654,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨Z1510,(R Z5451 u124 124),Z1510,Z1510⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6746,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3784,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u27 Z954 27),(R Z4768 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1652 128),Z6008,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2839,Z7001,Z2839,Z2839⟩⟩,⟨⟨Z399,(R Z4024 u8 8),Z399,Z399⟩,⟨(R u85 Z1187 85),Z4912,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1936 101),(R (R Z6276 u47 47) u111 111),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7348 u47 47) u111 111),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z647,Z4280,Z647,Z647⟩,⟨(R u91 Z1383 91),(R (R Z5273 u56 56) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),Z6570,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3351,(R (R Z7707 u47 47) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u111 111),(R Z4540 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1531,(R Z5506 u124 124),Z1531,Z1531⟩,⟨(R u121 Z2516 121),Z6819,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3825,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1033 116),(R Z4802 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1756,Z6065,Z1756,Z1756⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7066,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u10 Z469 10),Z4096,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1230,(R Z5069 u56 56),Z1230,Z1230⟩,⟨(R u101 Z2000 101),Z6326,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z3144 121),Z7424,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4340,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1401 27),Z5357,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),(R (R Z6609 u47 47) u111 111),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3388,Z7774,Z3388,Z3388⟩⟩,⟨⟨(R Z799 u8 8),(R Z4608 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,(R Z5695 u124 124),Z1550,Z1550⟩,⟨(R Z2615 u52 52),(R (R Z6851 u47 47) u111 111),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z804,(R Z4636 u56 56),Z804,Z804⟩,⟨(R u27 Z1559 27),(R (R Z5770 u56 56) u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2621 116),Z6872,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3839,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),(R (R Z4810 u8 8) u124 124),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1762 u100 100),Z6077,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2917 57),Z7074,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),(R Z4112 u124 124),(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1237,Z5079,Z1237,Z1237⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6332 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u54 Z3166 54),Z7432,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4355 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1422 91),(R Z5369 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z824,Z4704,Z824,Z824⟩,⟨(R u91 Z1597 91),Z5954,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6926,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R u54 (R u18 Z1113 18) 54),(R Z4858 u8 8),(R u54 (R u18 Z1113 18) 54),(R u54 (R u18 Z1113 18) 54)⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R u121 Z2944 121),Z7129,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4172,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2086,(R (R Z6476 u47 47) u111 111),Z2086,Z2086⟩,⟨(R (R Z3234 u47 47) u64 64),Z7466,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z711,Z4428,Z711,Z711⟩,⟨(R u85 Z1487 85),(R Z5433 u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2371,Z6725,Z2371,Z2371⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z894 18),(R Z4752 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1640,Z5993,Z1640,Z1640⟩,⟨(R u54 (R Z2778 u38 38) 54),Z6980,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z388,(R Z3988 u8 8),Z388,Z388⟩,⟨(R Z1170 u21 21),(R Z4887 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1892 101),Z6256,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2981 121),Z7301,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4236,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5179 u56 56),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2145 108),Z6536,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7665,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R Z748 u47 47),Z4492,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1516,(R (R Z5470 u100 100) u124 124),Z1516,Z1516⟩,⟨(R u108 Z2474 108),Z6773,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3550⟩⟩,⟨⟨⟨Z178,Z3792,Z178,Z178⟩,⟨(R u91 Z982 91),(R Z4784 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6022,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2854,(R (R Z7011 u47 47) u111 111),Z2854,Z2854⟩⟩,⟨⟨Z404,(R (R Z4036 u8 8) u56 56),Z404,Z404⟩,⟨Z1194,Z4946,Z1194,Z1194⟩,⟨(R u37 Z1959 37),Z6310,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z3111 57),(R (R Z7357 u47 47) u111 111),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4303 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5321,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),Z6580,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3359,Z7735,Z3359,Z3359⟩⟩,⟨⟨Z778,(R Z4560 u100 100),Z778,Z778⟩,⟨Z1537,(R (R Z5547 u56 56) u100 100),Z1537,Z1537⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z4656,Z808,Z808⟩,⟨(R u27 Z1566 27),(R (R Z5786 u100 100) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2630 116),Z6891,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4827 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1773,(R (R Z6082 u47 47) u111 111),Z1773,Z1773⟩,⟨(R u121 Z2930 121),Z7108,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4128,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1241,(R Z5085 u124 124),Z1241,Z1241⟩,⟨Z2052,Z6344,Z2052,Z2052⟩,⟨(R Z3181 u64 64),(R (R Z7439 u47 47) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z686,Z4372,Z686,Z686⟩,⟨(R u91 Z1428 91),(R (R Z5378 u56 56) u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z6666,Z2341,Z2341⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z828,(R Z4728 u124 124),Z828,Z828⟩,⟨Z1614,Z5966,Z1614,Z1614⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6935,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R Z348 u69 69),Z3881,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1124 85),(R (R Z4863 u8 8) u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6148,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2948 57),Z7137,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z565,Z4184,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5123 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z6498,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3263 u111 111),(R (R Z7638 u47 47) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z718 u74 74),Z4448,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1500,(R Z5439 u56 56),Z1500,Z1500⟩,⟨Z2378,Z6733,Z2378,Z2378⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 (R Z904 u2 2) 18),(R Z4757 u8 8),(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u128 Z1645 128),Z5997,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2824,(R (R Z6987 u47 47) u111 111),Z2824,Z2824⟩⟩,⟨⟨Z392,(R Z4000 u8 8),Z392,Z392⟩,⟨(R u85 Z1178 85),(R (R (R Z4898 u8 8) u56 56) u124 124),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1898 101),Z6262,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7335,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨(R u27 Z1372 27),Z5193,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2157 108),Z6546,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3319,Z7688,Z3319,Z3319⟩⟩,⟨⟨Z753,(R Z4516 u100 100),Z753,Z753⟩,⟨Z1521,Z5479,Z1521,Z1521⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6782,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3575⟩⟩,⟨⟨⟨Z188,Z3814,Z188,Z188⟩,⟨Z995,(R Z4792 u8 8),Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6041,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2858,(R (R Z7029 u47 47) u111 111),Z2858,Z2858⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4052,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1203,(R Z4962 u56 56),Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z6314,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3129,Z7368,Z3129,Z3129⟩⟩,⟨⟨(R Z670 u69 69),Z4316,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1393 91),Z5345,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R Z6584 u47 47) u111 111),(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,⟨Z3376,(R (R Z7743 u47 47) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z784,(R (R Z4573 u56 56) u100 100),Z784,Z784⟩,⟨Z1543,Z5602,Z1543,Z1543⟩,⟨(R u54 Z2558 54),(R (R Z6834 u47 47) u111 111),(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z4672,Z814,Z814⟩,⟨(R u91 Z1580 91),Z5805,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2674 116),(R (R Z6896 u47 47) u111 111),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,(R Z4836 u8 8),Z1095,Z1095⟩,⟨Z1791,Z6108,Z1791,Z1791⟩,⟨(R u121 Z2934 121),(R (R Z7113 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4140,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1247,Z5091,Z1247,Z1247⟩,⟨(R Z2060 u100 100),Z6463,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u128 Z3196 128),Z7447,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u10 Z690 10),Z4388,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1469 u21 21),Z5401,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2351 u38 38),(R (R Z6684 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z4739 u8 8),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1628 u64 64),Z5972,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u101 Z2740 101),Z6940,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z380,Z3902,Z380,Z380⟩,⟨Z1148,(R (R Z4867 u8 8) u100 100),Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R (R Z6152 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2952 57),Z7146,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4200,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨(R u10 Z2124 10),(R (R Z6513 u47 47) u111 111),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u128 Z3299 128),(R (R Z7647 u47 47) u111 111),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z723 u74 74),Z4461,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1505,Z5443,Z1505,Z1505⟩,⟨Z2435,Z6739,Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z936,(R Z4762 u8 8),Z936,Z936⟩,⟨Z1649,Z6005,Z1649,Z1649⟩,⟨(R Z2830 u56 56),Z6995,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z396,(R (R Z4012 u8 8) u100 100),Z396,Z396⟩,⟨Z1183,Z4905,Z1183,Z1183⟩,⟨(R u101 Z1932 101),Z6270,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7343,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z640,Z4272,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5216,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6551 u47 47) u111 111),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩,⟨⟨Z764,Z4532,Z764,Z764⟩,⟨Z1527,(R Z5496 u124 124),Z1527,Z1527⟩,⟨(R u57 Z2490 57),Z6787,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3589⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3820,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1014 u52 52),(R Z4797 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6056,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u128 Z2893 128),Z7059,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5025 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1988 101),Z6319,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z3138 121),(R (R Z7383 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4328,Z674,Z674⟩,⟨(R u27 Z1398 27),Z5351,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z6606,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3384,(R (R Z7761 u47 47) u111 111),Z3384,Z3384⟩⟩,⟨⟨Z793,(R Z4588 u100 100),Z793,Z793⟩,⟨Z1547,Z5657,Z1547,Z1547⟩,⟨(R u116 Z2581 116),(R (R Z6843 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,Z4688,Z818,Z818⟩,⟨(R u91 Z1590 91),(R Z5860 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6921,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1109,(R Z4853 u8 8),Z1109,Z1109⟩,⟨(R Z1815 u100 100),Z6126,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2940 121),Z7122,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1251,(R Z5099 u124 124),Z1251,Z1251⟩,⟨(R u57 Z2067 57),Z6471,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3209 u118 118),Z7455,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z701,(R Z4408 u56 56),Z701,Z701⟩,⟨Z1476,(R Z5416 u124 124),Z1476,Z1476⟩,⟨Z2359,Z6719,Z2359,Z2359⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z885 18),(R (R Z4747 u8 8) u56 56),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R Z1632 u64 64),Z5988,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u54 Z2771 54),Z6973,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z384,(R Z3976 u8 8),Z384,Z384⟩,⟨Z1157,(R Z4876 u8 8),Z1157,Z1157⟩,⟨(R (R u37 Z1888 37) u38 38),Z6248,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2977 121),Z7161,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4216 u100 100),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1346,(R (R Z5153 u56 56) u100 100),Z1346,Z1346⟩,⟨(R u10 Z2136 10),Z6526,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u128 Z3306 128),(R (R Z7655 u47 47) u111 111),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨Z1511,Z5452,Z1511,Z1511⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6767,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3786,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z967 91),(R Z4769 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z6009 u47 47) u111 111),Z1653,Z1653⟩,⟨Z2841,Z7003,Z2841,Z2841⟩⟩,⟨⟨Z400,(R Z4028 u8 8),Z400,Z400⟩,⟨(R u85 Z1188 85),Z4914,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1938 101),Z6286,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7351,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z648,Z4284,Z648,Z648⟩,⟨(R u91 Z1384 91),Z5314,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2222 u111 111),Z6572,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3352,(R (R Z7718 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z774 u111 111),(R Z4543 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1532,(R Z5507 u124 124),Z1532,Z1532⟩,⟨(R u121 Z2519 121),Z6820,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3599⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3830,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1034 116),(R Z4804 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1758,Z6066,Z1758,Z1758⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7070,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u10 Z471 10),Z4100,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1232,Z5073,Z1232,Z1232⟩,⟨(R Z2009 u111 111),Z6327,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z3149 121),Z7425,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4344,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1402 27),(R Z5359 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),(R (R Z6610 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3390,(R (R Z7782 u47 47) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z800,(R Z4612 u124 124),Z800,Z800⟩,⟨Z1552,(R Z5703 u56 56),Z1552,Z1552⟩,⟨(R Z2616 u52 52),Z6857,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3652,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,(R Z4640 u124 124),Z805,Z805⟩,⟨(R u27 Z1560 27),(R (R Z5779 u56 56) u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2623 116),(R (R Z6876 u47 47) u111 111),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3840,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1073 85),(R Z4811 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1763,Z6078,Z1763,Z1763⟩,⟨(R u57 Z2923 57),Z7076,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4116,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1238,Z5081,Z1238,Z1238⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6341,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u54 Z3175 54),Z7434,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4356 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1423 91),(R Z5370 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,(R (R Z6653 u47 47) u111 111),Z2330,Z2330⟩,⟨Z3418,(R (R Z7810 u47 47) u111 111),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3694,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z825,(R (R Z4712 u56 56) u124 124),Z825,Z825⟩,⟨(R u91 Z1598 91),Z5956,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R Z6927 u47 47) u111 111),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨(R u54 (R u18 Z1114 18) 54),(R (R Z4859 u8 8) u100 100),(R u54 (R u18 Z1114 18) 54),(R u54 (R u18 Z1114 18) 54)⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨(R u121 Z2945 121),Z7131,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4175 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z6486,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 Z3239 128),(R (R Z7474 u47 47) u111 111),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z712,(R Z4432 u100 100),Z712,Z712⟩,⟨(R u85 Z1488 85),Z5436,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2374,(R (R Z6726 u47 47) u111 111),Z2374,Z2374⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z896 18),(R Z4753 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u128 Z1641 128),Z5994,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),Z6982,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨Z389,(R Z3991 u8 8),Z389,Z389⟩,⟨(R u85 Z1175 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1894 101),Z6258,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2982 121),(R (R Z7302 u47 47) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4240 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z5180 u124 124),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2148,Z6537,Z2148,Z2148⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R Z7673 u47 47) u111 111),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R Z749 u47 47),(R Z4500 u56 56),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1518,(R Z5471 u100 100),Z1518,Z1518⟩,⟨(R u128 Z2475 128),(R (R Z6774 u47 47) u111 111),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3551⟩⟩,⟨⟨⟨Z179,Z3810,Z179,Z179⟩,⟨Z985,(R Z4786 u8 8),Z985,Z985⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6024,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2855,Z7014,Z2855,Z2855⟩⟩,⟨⟨Z405,(R (R Z4040 u8 8) u124 124),Z405,Z405⟩,⟨Z1199,(R Z4948 u56 56),Z1199,Z1199⟩,⟨(R u37 Z1961 37),Z6311,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z3112 57),Z7360,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4304 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5323 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R Z6581 u47 47) u111 111),(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,⟨Z3372,(R (R Z7736 u47 47) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z780,(R Z4564 u100 100),Z780,Z780⟩,⟨Z1538,Z5575,Z1538,Z1538⟩,⟨(R u54 Z2547 54),Z6829,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3658,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z810,(R Z4660 u56 56),Z810,Z810⟩,⟨(R u27 Z1570 27),Z5796,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4828 u8 8) u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1784,(R (R Z6084 u47 47) u111 111),Z1784,Z1784⟩,⟨(R u121 Z2931 121),Z7109,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,⟨Z1243,Z5086,Z1243,Z1243⟩,⟨Z2053,Z6454,Z2053,Z2053⟩,⟨(R u128 Z3187 128),Z7442,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z687,Z4376,Z687,Z687⟩,⟨(R Z1446 u124 124),Z5383,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2342,(R (R Z6681 u47 47) u111 111),Z2342,Z2342⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3713,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z829,(R Z4733 u8 8),Z829,Z829⟩,⟨Z1617,Z5968,Z1617,Z1617⟩,⟨(R u54 (R u37 Z2708 37) 54),Z6936,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1129 85),(R (R (R Z4864 u8 8) u56 56) u100 100),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6149 u47 47) u111 111),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2949 57),Z7139,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4188,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5125,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z6500,Z2112,Z2112⟩,⟨(R u128 Z3292 128),Z7643,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z719 u74 74),Z4452,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1501,(R Z5440 u124 124),Z1501,Z1501⟩,⟨Z2379,Z6736,Z2379,Z2379⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 (R Z906 u2 2) 18),(R (R Z4758 u8 8) u100 100),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1646,Z5998,Z1646,Z1646⟩,⟨(R Z2827 u56 56),Z6990,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z393,(R Z4004 u8 8),Z393,Z393⟩,⟨Z1180,(R (R Z4899 u8 8) u56 56),Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z6263,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7337,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z631,Z4256,Z631,Z631⟩,⟨(R u27 Z1377 27),Z5195,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2160,Z6548,Z2160,Z2160⟩,⟨Z3321,Z7691,Z3321,Z3321⟩⟩,⟨⟨Z755,Z4520,Z755,Z755⟩,⟨Z1524,Z5488,Z1524,Z1524⟩,⟨(R u108 Z2479 108),Z6783,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3577⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3816,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u18 Z1000 18),(R Z4793 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6043,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7056,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4056,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1206,(R Z4988 u124 124),Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z6315,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3132 121),Z7371,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4320,Z671,Z671⟩,⟨Z1394,(R Z5348 u56 56),Z1394,Z1394⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6594,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,⟨Z3378,Z7746,Z3378,Z3378⟩⟩,⟨⟨Z787,(R (R Z4576 u56 56) u100 100),Z787,Z787⟩,⟨Z1544,(R (R Z5613 u56 56) u100 100),Z1544,Z1544⟩,⟨(R u54 (R u18 Z2559 18) 54),Z6837,(R u54 (R u18 Z2559 18) 54),(R u54 (R u18 Z2559 18) 54)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z815,Z4676,Z815,Z815⟩,⟨(R u91 Z1584 91),(R Z5814 u124 124),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2677 116),Z6899,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u18 Z1106 18),(R Z4838 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R Z1812 u100 100),Z6110,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2935 121),Z7116,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4144,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1248,Z5093,Z1248,Z1248⟩,⟨Z2061,Z6464,Z2061,Z2061⟩,⟨(R u128 Z3197 128),(R (R Z7448 u47 47) u111 111),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z691,Z4396,Z691,Z691⟩,⟨Z1470,Z5406,Z1470,Z1470⟩,⟨(R Z2353 u38 38),Z6713,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4740 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1629 u64 64),Z5982,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6941 u47 47) u111 111),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z381,Z3914,Z381,Z381⟩,⟨Z1154,(R Z4869 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1881 37),Z6162,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2953 57),(R (R Z7147 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z582,Z4204,Z582,Z582⟩,⟨(R u10 Z1319 10),(R Z5144 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u10 Z2126 10),(R (R Z6514 u47 47) u111 111),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u128 Z3300 128),Z7650,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z724,Z4463,Z724,Z724⟩,⟨Z1506,Z5445,Z1506,Z1506⟩,⟨Z2450,Z6742,Z2450,Z2450⟩,Z3510⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R u27 Z941 27),(R (R Z4764 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1650 128),Z6006,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2831 u56 56),(R (R Z6996 u47 47) u111 111),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z397,(R Z4016 u8 8),Z397,Z397⟩,⟨Z1184,Z4906,Z1184,Z1184⟩,⟨(R u101 Z1933 101),Z6271,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7344,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z642,(R Z4276 u100 100),Z642,Z642⟩,⟨(R u91 Z1381 91),(R Z5218 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),(R (R Z6552 u47 47) u111 111),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3339,(R (R Z7700 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z771,Z4536,Z771,Z771⟩,⟨Z1528,Z5497,Z1528,Z1528⟩,⟨(R u57 Z2499 57),(R (R Z6788 u47 47) u111 111),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3591⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3823,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u116 Z1022 116),(R Z4800 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6058,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u128 Z2894 128),Z7060,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4084 u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5051 u56 56) u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z6320,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z3142 121),Z7386,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z675,(R Z4332 u100 100),Z675,Z675⟩,⟨(R u27 Z1399 27),Z5352,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6607,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨Z796,Z4596,Z796,Z796⟩,⟨Z1548,(R (R Z5668 u56 56) u100 100),Z1548,Z1548⟩,⟨(R (R Z2592 u82 82) u118 118),Z6846,(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z820,Z4692,Z820,Z820⟩,⟨(R u91 Z1591 91),(R Z5861 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6922,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z324 u8 8),Z3872,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u54 Z1110 54),(R Z4854 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1817,Z6128,Z1817,Z1817⟩,⟨(R u121 Z2941 121),(R (R Z7123 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4160,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1252,Z5100,Z1252,Z1252⟩,⟨(R u57 Z2070 57),(R (R Z6473 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3211,(R (R Z7456 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4412 u124 124),Z705,Z705⟩,⟨(R u85 Z1481 85),Z5417,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2362,Z6720,Z2362,Z2362⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z887 18),(R (R Z4748 u8 8) u124 124),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1634,Z5990,Z1634,Z1634⟩,⟨(R (R u54 (R Z2774 u38 38) 54) u56 56),Z6974,(R (R u54 (R Z2774 u38 38) 54) u56 56),(R (R u54 (R Z2774 u38 38) 54) u56 56)⟩⟩,⟨⟨Z385,(R Z3979 u8 8),Z385,Z385⟩,⟨Z1158,(R (R Z4879 u8 8) u56 56),Z1158,Z1158⟩,⟨(R u101 Z1889 101),Z6250,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2978 121),(R (R Z7165 u47 47) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4220,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5161 u56 56),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u10 Z2137 10),Z6533,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u128 Z3310 128),Z7658,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z735,(R Z4476 u100 100),Z735,Z735⟩,⟨Z1512,Z5453,Z1512,Z1512⟩,⟨(R (R Z2461 u44 44) u64 64),Z6768,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3787,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z971 91),(R Z4771 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1659,(R (R Z6010 u47 47) u111 111),Z1659,Z1659⟩,⟨Z2843,(R (R Z7004 u47 47) u111 111),Z2843,Z2843⟩⟩,⟨⟨Z401,(R Z4032 u8 8),Z401,Z401⟩,⟨(R u85 Z1189 85),(R Z4933 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1940 101),Z6288,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z3105,Z7353,Z3105,Z3105⟩⟩,⟨⟨Z654,Z4292,Z654,Z654⟩,⟨(R u91 Z1385 91),Z5315,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2250 108),Z6577,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3353,Z7721,Z3353,Z3353⟩⟩,⟨⟨(R Z775 u111 111),(R Z4544 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1534,Z5508,Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6821,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3601⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R u116 Z1035 116),(R Z4806 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1759 u100 100),Z6068,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2904 116),Z7071,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4105 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1233,Z5075,Z1233,Z1233⟩,⟨Z2011,Z6328,Z2011,Z2011⟩,⟨(R u121 Z3150 121),Z7426,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z679,Z4348,Z679,Z679⟩,⟨(R u27 Z1403 27),(R Z5360 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),(R (R Z6611 u47 47) u111 111),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3412,Z7785,Z3412,Z3412⟩⟩,⟨⟨(R Z801 u8 8),Z4616,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1553,(R (R Z5713 u56 56) u100 100),Z1553,Z1553⟩,⟨(R Z2618 u52 52),(R (R Z6858 u47 47) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42641 ok42641)
