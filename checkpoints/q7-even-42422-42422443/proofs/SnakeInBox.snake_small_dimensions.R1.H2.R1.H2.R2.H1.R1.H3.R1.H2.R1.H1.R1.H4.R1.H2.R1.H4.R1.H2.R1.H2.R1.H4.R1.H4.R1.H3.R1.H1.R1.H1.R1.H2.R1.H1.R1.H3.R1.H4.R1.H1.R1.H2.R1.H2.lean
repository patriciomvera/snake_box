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
private def s21310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320024813612) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7084333445201925619756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568553951382) (lf 96767358402586) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023611969)) (node (node (lf 9961593097067773902854) (lf 1135023667417153620) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 417811) (lf 135800692178956) (lf 417811) (lf 417811)) (node (lf 13134568224772871192612) (lf 130854501072956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457321)) (node (node (lf 10404368998033136959498) (lf 810731502253277208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665770) (lf 573491) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 131407344877742) (lf 3514795)) (node (node (lf 99517413499043) (lf 105563586035776) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 999883785980035084) (lf 4362575921) (lf 4362575921)) (lf 17249018041) (lf 1144021517937393688))) (node (node (node (lf 1597575) (lf 107214464090164) (lf 1597575) (lf 1597575)) (node (lf 1062952877965025444) (lf 1135001672419770412) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376087579) (lf 1153011673150603300) (lf 6376087579) (lf 6376087579)) (lf 141304224751809)) (node (node (lf 10134659219) (lf 138551552344160) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9933086740) (lf 134702322458773) (lf 134702322458773)) (node (lf 135255904018658) (lf 15972810822) (lf 135255904018658) (lf 135255904018658)) (lf 3408183)) (node (node (lf 103364630364308) (lf 1116979579476443166) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810925) (lf 999877188910170120) (lf 68723570810925) (lf 68723570810925)) (lf 2056437) (lf 3482023)) (node (node (lf 2751782947) (lf 136349911810144) (lf 2751782947) (lf 2751782947)) (node (lf 581699) (lf 1062946276330831884) (lf 581699) (lf 581699)) (lf 9372081034554964132026) (lf 126456924700774))) (node (node (node (lf 4630683653) (lf 107214866874426) (lf 4630683653) (lf 4630683653)) (node (lf 855780697969049742) (lf 1116998268757999680) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 69825498701855) (lf 11811553322) (lf 69825498701855) (lf 69825498701855)) (lf 3293449)) (node (node (lf 86321931657349) (lf 136348770959472) (lf 86321931657349) (lf 86321931657349)) (node (lf 2023615) (lf 96760446189610) (lf 2023615) (lf 2023615)) (lf 16846282987) (lf 3178821)) (node (node (lf 122606218043535) (lf 837764099160358956) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 344072) (lf 139101174472885) (lf 139101174472885)) (lf 8121131061) (lf 3375485)) (node (node (lf 26940786647049) (lf 7084306415907579953182) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 90169483231246) (lf 876635) (lf 876635)) (lf 1153060609606975724) (lf 878300894658461736))) (node (node (node (lf 1188972293469052934) (lf 1116999922857476160) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11215908654132681343016) (lf 1144050653250650224) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6913040483) (lf 17180917802) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 5838725143) (lf 6641539518842936737816) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 103366106054716) (lf 12953526453) (lf 12953526453)) (lf 130307833233580) (lf 3408207)) (node (node (lf 1335331) (lf 95667981516846) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 130849266253832) (lf 8523341883) (lf 8523341883)) (lf 16443416757) (lf 878294296514854936)) (node (node (lf 90067113590792198824411146) (lf 9150359772062875484200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 8707601874500905631764) (lf 5704933395) (lf 5704933395)) (lf 140204578824415) (lf 1134999474403246120)))) (node (node (node (node (lf 286727) (lf 954870335063883822) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711868569) (lf 1062934181703090202) (lf 16711868569) (lf 16711868569)) (lf 70926889525345)) (node (node (lf 10671480967) (lf 117660831318102) (lf 10671480967) (lf 10671480967)) (node (lf 1466515) (lf 2023436) (lf 1466515) (lf 1466515)) (node (lf 134706081079461) (lf 573508) (lf 134706081079461) (lf 134706081079461)) (lf 3326251)) (node (node (lf 120409073885339) (lf 1116976278525444120) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 140746079264838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 70926084202605) (lf 3359079)) (node (node (lf 125905692598437) (lf 116558702313556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575985) (lf 846766893925957644) (lf 8657575985) (lf 8657575985)) (lf 8389615723) (lf 107213927710764))) (node (node (node (lf 1335443) (lf 98965375549492) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 810743597954924590) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967070875) (lf 8707709969688055742500) (lf 14967070875) (lf 14967070875)) (lf 141304291852480)) (node (node (lf 7748434236364146507923) (lf 125353654616164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417831) (lf 84665818234906) (lf 417831) (lf 417831)) (node (lf 7449976939) (lf 130856782774366) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 2080595983) (lf 783718704608559144) (lf 2080595983) (lf 2080595983)) (node (lf 11658900736126696718380) (lf 999883785980035080) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 2056439) (lf 3473779)) (node (node (lf 11342766243) (lf 1135032460892930148) (lf 11342766243) (lf 11342766243)) (node (lf 1459221259480481796) (lf 557068) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8658067565) (lf 136352529350776))) (node (node (node (lf 1006706695) (lf 954868683447631936) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 1135012667536048192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 140202699612319) (lf 1062952873400696874) (lf 140202699612319) (lf 140202699612319)) (lf 3244301)) (node (node (lf 99516339626117) (lf 139647305891952) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361316282518) (lf 974890) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68727060930661) (lf 3293509)) (node (node (lf 999903581552459926) (lf 1026915283510263852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103915996946589) (lf 999895880608120840) (lf 103915996946589) (lf 103915996946589)) (lf 7852564565) (lf 3539325)) (node (node (lf 10920724715757726105608) (lf 774706003769131038) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 8191201123528620867598) (lf 1925339) (lf 1925339)) (lf 1139548161054703804) (lf 954870334661230632))) (node (node (node (lf 122891) (lf 1144021520621748288) (lf 122891) (lf 122891)) (node (lf 106114751783085) (lf 90163376324616) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504023779) (lf 11811717168) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 14429708439) (lf 7084306412609045069848) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 12617932860) (lf 12953526441) (lf 12953526441)) (lf 1957999) (lf 3473751)) (node (node (lf 11208532131) (lf 837768497206870068) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 1153043558988234760) (lf 12953575599) (lf 12953575599)) (lf 974935) (lf 878307490654584856)) (node (node (lf 1417261) (lf 864783493874843688) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 103364025614356) (lf 7852433477) (lf 7852433477)) (lf 9445881518900173848766) (lf 878300894926897196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214061568046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 2039961) (lf 122056126218266) (lf 2039961) (lf 2039961)) (lf 70926621089857)) (node (node (lf 1450127) (lf 125353654517856) (lf 1450127) (lf 1450127)) (node (lf 93091568025198314593337364) (lf 9530433550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1099008066820260004) (lf 14898937924) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 783713207050420254) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026805) (lf 17181335680) (lf 35738222026805) (lf 35738222026805)) (lf 13577380161132323242032) (lf 3539303)) (node (node (lf 125906229436549) (lf 1117009266290393172) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 1153011673150554124) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980599019) (lf 107214867234874))) (node (node (node (lf 872488965) (lf 1135014320561684532) (lf 872488965) (lf 872488965)) (node (lf 34637770743823) (lf 1135002771931267118) (lf 34637770743823) (lf 34637770743823)) (node (lf 8389402709) (lf 11006427172) (lf 8389402709) (lf 8389402709)) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 1135032459752079460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515687) (lf 1062934182441615386) (lf 1515687) (lf 1515687)) (lf 8255299691) (lf 3326269)) (node (node (lf 6375596055) (lf 92369446502440) (lf 6375596055) (lf 6375596055)) (node (lf 139101174472891) (lf 792723697592205320) (lf 139101174472891) (lf 139101174472891)) (lf 2056371) (lf 3375481)) (node (node (lf 11745419427) (lf 1144040759659315302) (lf 11745419427) (lf 11745419427)) (node (lf 12027736546106338197510) (lf 140746078863372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 114852675792889672658419772) (lf 878307491057238046))) (node (node (node (lf 1543626759) (lf 105562445185088) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 9372081002112122585152) (lf 35737416622125) (lf 35737416622125)) (node (lf 139652943790238) (lf 129749620391978) (lf 139652943790238) (lf 139652943790238)) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 1144050657881211000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 846773490995847216) (lf 3825639449) (lf 3825639449)) (lf 13429734148749317144620) (lf 3227975)) (node (node (lf 4362330137) (lf 1144008873822109740) (lf 4362330137) (lf 4362330137)) (node (lf 7084401006900703232156) (lf 1071960072789655560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16712114405) (lf 3441023)) (node (node (lf 828759099802173604) (lf 810734800788160542) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989319) (lf 1152999578522910734) (lf 6375989319) (lf 6375989319)) (lf 115457138711704186634747998) (lf 107213658783784))) (node (node (node (lf 1269899) (lf 116561319559252) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 1466376) (lf 12953460911) (lf 12953460911)) (node (lf 8634112179769926238370) (lf 129754184122416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178785)) (node (node (lf 1677893641) (lf 9297915701458217795608) (lf 1677893641) (lf 1677893641)) (node (lf 16711622825) (lf 135804584968260) (lf 16711622825) (lf 16711622825)) (lf 69826572574767) (lf 3195229)) (node (node (lf 55528088969251) (lf 864793393506025530) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 1071986461069115400) (lf 12819325087) (lf 12819325087)) (lf 2023639) (lf 107212585041944)) (node (node (lf 59926672416811) (lf 1144006672785342504) (lf 59926672416811) (lf 59926672416811)) (node (lf 134154714497172) (lf 1062930883168223252) (lf 134154714497172) (lf 134154714497172)) (lf 70927023841393) (lf 94567328907308)))) (node (node (node (node (lf 1335429) (lf 864790093830291508) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025444) (lf 9371909854331165917228) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745555) (lf 792723697592254500) (lf 745555) (lf 745555)) (lf 116061638501487749844697152)) (node (node (lf 1812111379) (lf 13087146080) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 81367283351572) (lf 103916265447573) (lf 103916265447573)) (node (lf 61029808136231) (lf 17180917828) (lf 61029808136231) (lf 61029808136231)) (lf 3391797)) (node (node (lf 103914386186389) (lf 963857192145567774) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 4697718792) (lf 68723570860085) (lf 68723570860085)) (lf 958563) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 1117010365802020950) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119024) (lf 344076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17114816731) (lf 10470121568))) (node (node (node (lf 1409392645) (lf 102263910301754) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 98963563479092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 191323345518676) (lf 130852890460196) (lf 191323345518676) (lf 191323345518676)) (lf 3383707)) (node (node (lf 99516071190675) (lf 126456924340326) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466535) (lf 11006828580) (lf 1466535) (lf 1466535)) (lf 16040960235) (lf 3440961)) (node (node (lf 52228882915343) (lf 1134999475544096808) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 96760244813832) (lf 139100906021037) (lf 139100906021037)) (lf 2007157) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 1135043456009207928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 17180917772) (lf 876623) (lf 876623)) (lf 141304224719085) (lf 1026907585788018718))) (node (node (node (lf 91269532598407) (lf 1035935129564659776) (lf 91269532598407) (lf 91269532598407)) (node (lf 62126769446959) (lf 1135043453861691488) (lf 62126769446959) (lf 62126769446959)) (node (lf 794719) (lf 140746078863402) (lf 794719) (lf 794719)) (lf 3326223)) (node (node (lf 7822230220957885309060) (lf 864776900563173400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705081) (lf 12013928496) (lf 8120705081) (lf 8120705081)) (lf 130307900350637) (lf 3244363)) (node (node (lf 158333969612824) (lf 954858788983832622) (lf 158333969612824) (lf 158333969612824)) (node (lf 4362592315) (lf 129749620391944) (lf 4362592315) (lf 4362592315)) (lf 16980549845) (lf 3309953)) (node (node (lf 101166882300070) (lf 6420241649148895789096) (lf 101166882300070) (lf 101166882300070)) (node (lf 6375989263) (lf 130851414065166) (lf 6375989263) (lf 6375989263)) (lf 141304358985967) (lf 92368305782824))) (node (node (node (lf 1171471) (lf 116557561593940) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 140746078707720) (lf 12953460905) (lf 12953460905)) (node (lf 64328745918533) (lf 1062952873400762428) (lf 64328745918533) (lf 64328745918533)) (lf 3309861)) (node (node (lf 12416393365) (lf 6641611576436974796824) (lf 12416393365) (lf 12416393365)) (node (lf 33539064422427) (lf 2023492) (lf 33539064422427) (lf 33539064422427)) (lf 110621361578709332567834670) (lf 3162463)) (node (node (lf 55528894341157) (lf 102265051283514) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 1152999578522468364) (lf 17114325151) (lf 17114325151)) (lf 1693419988264583224) (lf 107212585173016)) (node (node (lf 33538124898317) (lf 9298275998224501112872) (lf 33538124898317) (lf 33538124898317)) (node (lf 52232641372183) (lf 130851816718356) (lf 52232641372183) (lf 52232641372183)) (lf 70927023808609) (lf 1035935128222482476))))) (node (node (node (node (node (lf 155653) (lf 1144021519279570988) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 783720899605282860) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761493) (lf 8707655920994969059354) (lf 1761493) (lf 1761493)) (lf 70926889590897)) (node (node (lf 9961593105863866925062) (lf 117657073090646) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482931) (lf 417804) (lf 1482931) (lf 1482931)) (node (lf 13134604253569890156580) (lf 140750105870396) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162411)) (node (node (lf 10404369013426501148682) (lf 810731503327019032) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94905178124558541550665754) (lf 1466438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139654017663150) (lf 3375461)) (node (node (lf 125905692565667) (lf 105563586166848) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 10334978060) (lf 70922862567473) (lf 70922862567473)) (lf 1153058410315284664) (lf 107212988186654))) (node (node (node (lf 1204363) (lf 1026919680415924276) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1144008871808729132) (lf 1433647) (lf 1433647)) (node (lf 6107586587) (lf 96768029491236) (lf 6107586587) (lf 6107586587)) (lf 141304291885304)) (node (node (lf 10403094675) (lf 139647305891936) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1062930883168067604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135255434215590) (lf 17180917830) (lf 135255434215590) (lf 135255434215590)) (lf 3424567)) (node (node (lf 12617752724) (lf 1134993977985957918) (lf 12617752724) (lf 12617752724)) (node (lf 11658630518499585720364) (lf 9529573384) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 2007267) (lf 3359091)) (node (node (lf 3154452519) (lf 138548935098464) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 103358656905228) (lf 1728707) (lf 1728707)) (lf 2072701) (lf 10470121584))) (node (node (node (lf 4630814725) (lf 1116999922454822970) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176731410598) (lf 1135012667535917120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 69825364418591) (lf 1062946276330831914) (lf 69825364418591) (lf 69825364418591)) (lf 3326217)) (node (node (lf 99516339658901) (lf 136352529055856) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 103358119960618) (lf 1368215) (lf 1368215)) (lf 1941613) (lf 3195205)) (node (node (lf 122608365592719) (lf 864785696924631084) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 129749620178952) (lf 106115557073053) (lf 106115557073053)) (lf 8389566565) (lf 3391869)) (node (node (lf 31339370061833) (lf 756691605259616286) (lf 31339370061833) (lf 31339370061833)) (node (lf 12175328519692063621130) (lf 9445471634152094990350) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9445872513900345131196) (lf 878304193193394216))) (node (node (node (lf 1188972293469052932) (lf 1135012668542779456) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11216124826914795126824) (lf 1144052852273938544) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 7181475939) (lf 1071986461069115434) (lf 7181475939) (lf 7181475939)) (lf 3277077)) (node (node (lf 84023517438318590189256710) (lf 711652311524687896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 135802303053884) (lf 12416622761) (lf 12416622761)) (lf 138554371817644) (lf 3359063)) (node (node (lf 2885984291) (lf 1116988375569465390) (lf 2885984291) (lf 2885984291)) (node (lf 4228243487) (lf 140746078863368) (lf 4228243487) (lf 4228243487)) (lf 991351) (lf 878296495538143256)) (node (node (lf 90068884478223274941366282) (lf 9297933724652820332584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 9932455956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445881521099734106334) (lf 1135014319756378152)))) (node (node (node (node (lf 286739) (lf 1026916381881040942) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040021) (lf 1071941381092048922) (lf 2040021) (lf 2040021)) (lf 70926889525313)) (node (node (lf 11745222791) (lf 1135024763170685014) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 140754065293324) (lf 1482805) (lf 1482805)) (node (lf 134156258156770) (lf 129749620408388) (lf 134156258156770) (lf 134156258156770)) (lf 3440943)) (node (node (lf 102815008776339) (lf 1116976278525575192) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126003273486450842) (lf 16577708126) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 62129856946225) (lf 3408231)) (node (node (lf 125906229469349) (lf 1026937273742819412) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 90164651393036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8389615675) (lf 95667981738030))) (node (node (node (lf 1597587) (lf 107214464221236) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 1035923578652721198) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698569883) (lf 9445579732637779984420) (lf 14698569883) (lf 14698569883)) (lf 141304157634752)) (node (node (lf 1220629) (lf 125357412712548) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 792718200235491354) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255283307) (lf 140752387571806) (lf 8255283307) (lf 8255283307)) (lf 3391803)) (node (node (lf 4228112411) (lf 837761900137103400) (lf 4228112411) (lf 4228112411)) (node (lf 106115557187765) (lf 10334978056) (lf 106115557187765) (lf 106115557187765)) (lf 2023651) (lf 3506547)) (node (node (lf 11745435815) (lf 1144039660147687524) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 129749620391948) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926889492541) (lf 138551552606332))) (node (node (node (lf 1543577607) (lf 954870336271843392) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 1144019866925006912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 140202699579551) (lf 1071960072789655594) (lf 140202699579551) (lf 140202699579551)) (lf 3260685)) (node (node (lf 117108525670533) (lf 139651063988336) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 2023466) (lf 1515577) (lf 1515577)) (lf 62129722662957) (lf 3342661)) (node (node (lf 999903581552459918) (lf 94568469889068) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905971885) (lf 11811553288) (lf 139100905971885) (lf 139100905971885)) (lf 7852564533) (lf 3359103)) (node (node (lf 10920724719606218145800) (lf 9371720695450234617886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794187) (lf 103363622961166) (lf 1794187) (lf 1794187)) (lf 1153060609204256956) (lf 963877533915988008))) (node (node (node (lf 221195) (lf 963886877818667092) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 135800692178952) (lf 11879702701) (lf 11879702701)) (node (lf 15772459235) (lf 11811733552) (lf 15772459235) (lf 15772459235)) (lf 3277083)) (node (node (lf 7895918115861830975622) (lf 756688306724732952) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 12617441340) (lf 12953526425) (lf 12953526425)) (lf 62129856929895) (lf 3490135)) (node (node (lf 15235063971) (lf 864790094971142196) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 15838576648) (lf 12953575583) (lf 12953575583)) (lf 2040055) (lf 963853892469833752)) (node (node (lf 26941055131685) (lf 92366493712424) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704818709) (lf 9932668948) (lf 5704818709) (lf 5704818709)) (lf 9408965512754617893054) (lf 878304193461829676)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 9298023798844391161900) (lf 130304812916909) (lf 130304812916909)) (node (lf 136353804877976) (lf 129752707727386) (lf 136353804877976) (lf 136353804877976)) (lf 70926620958785)) (node (node (lf 1441934) (lf 125357412614240) (lf 1441934) (lf 1441934)) (node (lf 93091568007182266614972436) (lf 16577052686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134156258156708) (lf 1062971565098647620) (lf 134156258156708) (lf 134156258156708)) (lf 3309873)) (node (node (lf 8043618172539944263818) (lf 837756402578964510) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026797) (lf 17180917879) (lf 35738222026797) (lf 35738222026797)) (lf 1657395039200722992) (lf 3244397)) (node (node (lf 6641602578041397330052) (lf 1135023664799907924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 96760244813836) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980599003) (lf 107215269888064))) (node (node (node (lf 1409359877) (lf 1144021519816441908) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 1144009971320225838) (lf 61026049810447) (lf 61026049810447)) (node (lf 1567320846489043028) (lf 1153011673150832676) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3318163)) (node (node (lf 10182981059645083369476) (lf 1135032463510175844) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515671) (lf 999889283538378788) (lf 1515671) (lf 1515671)) (lf 7449960491) (lf 3350935)) (node (node (lf 4228112399) (lf 1026913084487008296) (lf 4228112399) (lf 4228112399)) (node (lf 103916399665309) (lf 11006148616) (lf 103916399665309) (lf 103916399665309)) (lf 1859795) (lf 3408249)) (node (node (lf 15503515811) (lf 136349911810160) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504384708614) (lf 14898937868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141304224768237) (lf 963877533244899358))) (node (node (node (lf 4764852231) (lf 107215269396544) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 136347495825504) (lf 62125695688749) (lf 62125695688749)) (node (lf 139652943757470) (lf 130849266237482) (lf 139652943757470) (lf 139652943757470)) (lf 3211535)) (node (node (lf 7822230220957885309074) (lf 1144052856904466556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639541) (lf 98418102403120) (lf 8120639541) (lf 8120639541)) (lf 13429788193594314407980) (lf 3342663)) (node (node (lf 6509813785) (lf 810743600907714606) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808194401697964) (lf 4698177544) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16712114389) (lf 3473791)) (node (node (lf 828759099802173604) (lf 864777997390446622) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731143) (lf 9530032142) (lf 7449731143) (lf 7449731143)) (lf 115457138711704186634747966) (lf 1026913083346157608))) (node (node (node (lf 147335430619140) (lf 1026937272601968724) (lf 147335430619140) (lf 147335430619140)) (node (lf 106114751766697) (lf 974856) (lf 106114751766697) (lf 106114751766697)) (node (lf 1876069) (lf 130853695766576) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 3825410057) (lf 6420241640352802766872) (lf 3825410057) (lf 3825410057)) (node (lf 16711622809) (lf 557107) (lf 16711622809) (lf 16711622809)) (lf 69826438324271) (lf 3277149)) (node (node (lf 29140078370853) (lf 954865386053599290) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 1153051255569743880) (lf 17114325179) (lf 17114325179)) (lf 2039929) (lf 1026904287253135384)) (node (node (lf 33538124898341) (lf 1116985074618597416) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 1153002877057810452) (lf 1761367) (lf 1761367)) (lf 70927023841377) (lf 107213927219244)))) (node (node (node (node (lf 1597573) (lf 878307492533633076) (lf 1597573) (lf 1597573)) (node (lf 129754184655012) (lf 94565516967980) (lf 129754184655012) (lf 129754184655012)) (node (lf 1007707) (lf 846766893926006820) (lf 1007707) (lf 1007707)) (lf 141304359002361)) (node (node (lf 1812127763) (lf 136348770959456) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 792714901700608020) (lf 101716973625493) (lf 101716973625493)) (node (lf 13208400242012121219110) (lf 1071986461069115460) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424565)) (node (node (lf 103364630364308) (lf 86871888363550) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570860077) (lf 98312) (lf 68723570860077) (lf 68723570860077)) (lf 1007715) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 1144031963566293078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 130849266024460) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17114816699) (lf 13087506528))) (node (node (node (lf 2483134469) (lf 107214866743354) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 1135006070466281524) (lf 131403519221903) (lf 131403519221903)) (node (lf 1826911) (lf 140748495257636) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 99516339626131) (lf 1117019164512288870) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466519) (lf 16577232932) (lf 1466519) (lf 1466519)) (lf 15906726115) (lf 3473729)) (node (node (lf 87421577519247) (lf 1144006674798854184) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 4563746824) (lf 139100906021021) (lf 139100906021021)) (lf 8389599349) (lf 3506553)) (node (node (lf 1384489) (lf 1144050655263965304) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 1153051255569743884) (lf 647179) (lf 647179)) (lf 141304224719037) (lf 1144021518340046878))) (node (node (node (lf 9740061028098481635332) (lf 105562445316160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 1144050653250650208) (lf 35737416605737) (lf 35737416605737)) (node (lf 8657838175) (lf 14898937898) (lf 8657838175) (lf 8657838175)) (lf 3391763)) (node (node (lf 1677910035) (lf 85772108300312) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 11812134960) (lf 3825541145) (lf 3825541145)) (lf 139104127639725) (lf 3260747)) (node (node (lf 158336117096472) (lf 963865988238589998) (lf 158336117096472) (lf 158336117096472)) (node (lf 8523358271) (lf 140746078846984) (lf 8523358271) (lf 8523358271)) (lf 16980549813) (lf 125353654517827)) (node (node (lf 101166882300068) (lf 7084324435803647606824) (lf 101166882300068) (lf 101166882300068)) (node (lf 7449731087) (lf 140747018862606) (lf 7449731087) (lf 7449731087)) (lf 141304358985951) (lf 107213658914856))) (node (node (node (lf 25840603750407) (lf 116561319690324) (lf 25840603750407) (lf 25840603750407)) (node (lf 434227) (lf 140749501890568) (lf 434227) (lf 434227)) (node (lf 59930162274341) (lf 12617039932) (lf 59930162274341) (lf 59930162274341)) (lf 3375401)) (node (node (lf 101165338640532) (lf 783709905562746904) (lf 101165338640532) (lf 101165338640532)) (node (lf 67624059232299) (lf 129754385449028) (lf 67624059232299) (lf 67624059232299)) (lf 110620845065368920025317422) (lf 3277151)) (node (node (lf 88253503491431971867082756) (lf 1116994972639232058) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 792714901499052044) (lf 1581121) (lf 1581121)) (lf 1693423836756623416) (lf 1134990678310223896)) (node (node (lf 59927477723179) (lf 9372062974519473537064) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 140747421515796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023808577) (lf 94567329038380))))) (node (node (node (node (node (lf 286725) (lf 878300895061114926) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 783720900679024684) (lf 59927477755949) (lf 59927477755949)) (node (lf 2040023) (lf 9445579727140221845530) (lf 2040023) (lf 2040023)) (lf 70926889590881)) (node (node (lf 9961593105864873598986) (lf 117660831187030) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1532083) (lf 1466380) (lf 1532083) (lf 1532083)) (node (lf 13134604257418382180388) (lf 9445795918614033694780) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3195179)) (node (node (lf 10404369013426299748362) (lf 864774697781821464) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 855787295844221082) (lf 974918) (lf 855787295844221082) (lf 855787295844221082)) (lf 139654017630382) (lf 3391845)) (node (node (lf 125906229436579) (lf 1116998271174115392) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 90162772344844) (lf 8657575997) (lf 8657575997)) (lf 2056315) (lf 92369446854696))) (node (node (node (lf 1335435) (lf 1026927929504596020) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 9372062976718496792620) (lf 26941189349415) (lf 26941189349415)) (node (lf 14967070931) (lf 8707655926492527198244) (lf 14967070931) (lf 14967070931)) (lf 1157564759124410560)) (node (node (lf 14161191059) (lf 139651063988320) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1062930883906732052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135255904018598) (lf 1071986461069115462) (lf 135255904018598) (lf 135255904018598)) (lf 3506487)) (node (node (lf 1302559) (lf 1144001177240715294) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767532) (lf 9932275720) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 2007251) (lf 3391859)) (node (node (lf 6912548903) (lf 139648446742624) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 12616957964) (lf 1859779) (lf 1859779)) (lf 8658067579) (lf 13087506544))) (node (node (node (lf 11074183301) (lf 1135014320964337722) (lf 11074183301) (lf 11074183301)) (node (lf 1071953480082833550) (lf 1144019866924875840) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 105785658228184424664121374) (lf 103358656905258) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178765)) (node (node (lf 99516071190661) (lf 138547794247792) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023591) (lf 122052099334186) (lf 2023591) (lf 2023591)) (lf 62129722712165) (lf 3227973)) (node (node (lf 855771350710796430) (lf 954857689472204844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472877) (lf 140746078633992) (lf 139101174472877) (lf 139101174472877)) (lf 8389566549) (lf 3416479)) (node (node (lf 89462576903014139050622984) (lf 756691606333358110) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794243) (lf 9529802766) (lf 1794243) (lf 1794243)) (lf 1153060609606975676) (lf 864783496760524840))) (node (node (node (lf 1138699) (lf 1135014321366990912) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678124) (lf 9372081032898448162936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6778806307) (lf 103365904662576) (lf 6778806307) (lf 6778806307)) (lf 3277079)) (node (node (lf 10671562903) (lf 9150296712871999160344) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 999902477677985843) (lf 12416622745) (lf 12416622745)) (lf 1135037413930598572) (lf 3408215)) (node (node (lf 2886000675) (lf 1135002774078980142) (lf 2886000675) (lf 2886000675)) (node (lf 8523341871) (lf 14898937864) (lf 8523341871) (lf 8523341871)) (lf 1040503) (lf 878300893584719896)) (node (node (lf 90068884532267570048622602) (lf 783718700582027304) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 1062930883167993876) (lf 1744981) (lf 1744981)) (lf 9445881521099734106302) (lf 1144021519011135528)))) (node (node (node (node (lf 548883) (lf 1026927929101942830) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 810742498443296812) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745049) (lf 10335338522) (lf 1745049) (lf 1745049)) (lf 70926889394241)) (node (node (lf 11745353871) (lf 1135024766928781398) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 9529876494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 129757741858980) (lf 130849266253892) (lf 129757741858980) (lf 129757741858980)) (lf 3457327)) (node (node (lf 120409073901723) (lf 756691609286148126) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 15838576691) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 70926084202545) (lf 3424615)) (node (node (lf 99517413499013) (lf 1035944472997576788) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421873) (lf 11006148620) (lf 106115691421873) (lf 106115691421873)) (lf 8523833403) (lf 107214061928494))) (node (node (node (lf 1597603) (lf 1116999922052169780) (lf 1597603) (lf 1597603)) (node (lf 61026184060943) (lf 95665028595758) (lf 61026184060943) (lf 61026184060943)) (node (lf 16846119067) (lf 11006410788) (lf 16846119067) (lf 16846119067)) (lf 3162371)) (node (node (lf 46732801155093) (lf 1117018061242564708) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515699) (lf 846761396367941658) (lf 1515699) (lf 1515699)) (node (lf 7315742763) (lf 130857722298476) (lf 7315742763) (lf 7315742763)) (lf 3277117)) (node (node (lf 6375596059) (lf 864783497901375528) (lf 6375596059) (lf 6375596059)) (node (lf 106115557187757) (lf 1062934181702746120) (lf 106115557187757) (lf 106115557187757)) (lf 2056419) (lf 3539315)) (node (node (lf 11342766215) (lf 1117019161895043174) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504854511682) (lf 140746078846988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8658067517) (lf 139651064234110))) (node (node (node (lf 2617319431) (lf 963875882702389312) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 9298276011418640646208) (lf 1450033) (lf 1450033)) (node (lf 139652943790294) (lf 4698177578) (lf 139652943790294) (lf 139652943790294)) (lf 3293453)) (node (node (lf 117110136348821) (lf 1135043458626453624) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 140746078707754) (lf 4362543157) (lf 4362543157)) (lf 68727060930605) (lf 3162439)) (node (node (lf 999903581552427150) (lf 1116987276057837612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971869) (lf 1062946276330831880) (lf 139100905971869) (lf 139100905971869)) (lf 7852433461) (lf 3383707)) (node (node (lf 97318121824421) (lf 7084333437505344225310) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925259) (lf 9530015758) (lf 1925259) (lf 1925259)) (lf 2089087) (lf 92365419511819))) (node (node (node (lf 352267) (lf 963886881576763476) (lf 352267) (lf 352267)) (node (lf 106114751783081) (lf 122052099334152) (lf 106114751783081) (lf 106114751783081)) (node (lf 15772475619) (lf 122057602613296) (lf 15772475619) (lf 15772475619)) (lf 3293467)) (node (node (lf 1253401) (lf 756688307798474776) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 1071960072789655603) (lf 16711688377) (lf 16711688377)) (lf 69826572574823) (lf 3539287)) (node (node (lf 15235080355) (lf 98966516400180) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 15972810760) (lf 17114341567) (lf 17114341567)) (lf 2089207) (lf 963877532842246168)) (node (node (lf 33538393350187) (lf 1116985074618466344) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916693) (lf 1062930883168206868) (lf 14295916693) (lf 14295916693)) (lf 2105473) (lf 878307491996762156)))) (node (node (node (node (lf 1138821) (lf 1144021519413788718) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 9371810775139363586092) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794139) (lf 130852219371546) (lf 1794139) (lf 1794139)) (lf 70926084087873)) (node (node (lf 1204243) (lf 126456924258400) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1152999578523328526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1892455) (lf 15838576708) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 8043618171440365453450) (lf 864778000343236638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 17181892736) (lf 68723839311931) (lf 68723839311931)) (lf 1657395039200706608) (lf 3309933)) (node (node (lf 8412526040113757855906) (lf 1144030864054665300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 103358119886860) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16980598971) (lf 116558702665812))) (node (node (node (lf 2483101701) (lf 878307492936286266) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 8486529190285791756334) (lf 61026049777679) (lf 61026049777679)) (node (lf 191321466421332) (lf 122056797306916) (lf 191321466421332) (lf 191321466421332)) (lf 3514795)) (node (node (lf 10182981059645284720644) (lf 1144039659006836836) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 2023609) (lf 11006271524) (lf 2023609) (lf 2023609)) (lf 7181459499) (lf 3375425)) (node (node (lf 6375596047) (lf 92369446633512) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021045) (lf 1062939679260966920) (lf 139100906021045) (lf 139100906021045)) (lf 1859763) (lf 3424633)) (node (node (lf 15503581351) (lf 138548935098480) (lf 15503581351) (lf 15503581351)) (node (lf 647235) (lf 15838576652) (lf 647235) (lf 647235)) (lf 141304224768189) (lf 86870747512862))) (node (node (node (lf 10134610055) (lf 1026926277485690944) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 138546787516512) (lf 35737416622121) (lf 35737416622121)) (node (lf 1144036915530088606) (lf 573482) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244303)) (node (node (lf 7822230218758660702340) (lf 711654513232298008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 135801497747504) (lf 4362543145) (lf 4362543145)) (lf 13429788191944845590572) (lf 3162443)) (node (node (lf 6510092319) (lf 837765198671986734) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401632412) (lf 122052099473416) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16712114357) (lf 3506559)) (node (node (lf 96768366002340) (lf 86868935573534) (lf 96768366002340) (lf 96768366002340)) (node (lf 5302181903) (lf 122055320911886) (lf 5302181903) (lf 5302181903)) (lf 115457138711704186634616894) (lf 1026927928699289640))) (node (node (node (lf 1206988890263601156) (lf 1026937276360065108) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879686313) (lf 2023432) (lf 11879686313) (lf 11879686313)) (node (lf 59930162520133) (lf 140749300564016) (lf 59930162520133) (lf 59930162520133)) (lf 3277089)) (node (node (lf 10330428896601853558792) (lf 7084324427007554584600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1466436) (lf 1531963) (lf 1531963)) (lf 69826438291503) (lf 3293533)) (node (node (lf 55528357437477) (lf 102265051152442) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 1153052355081388040) (lf 12819226783) (lf 12819226783)) (lf 1693423836756623476) (lf 1026927927625547800)) (node (node (lf 24741897609229) (lf 1134999473396514856) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 122055723565076) (lf 52232641470535) (lf 52232641470535)) (lf 70927023841345) (lf 1026915282369413164)))) (node (node (node (node (lf 1204359) (lf 954870335466537012) (lf 1204359) (lf 1204359)) (node (lf 129754989985965) (lf 1144008871808598060) (lf 129754989985965) (lf 129754989985965)) (node (lf 745499) (lf 11006197796) (lf 745499) (lf 745499)) (lf 141304359002305)) (node (node (lf 5570256915) (lf 136352529055840) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 9932529684) (lf 103915996881045) (lf 103915996881045)) (node (lf 13208400238163494748198) (lf 14898937926) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473717)) (node (node (lf 10537353364) (lf 1026907586928869406) (lf 10537353364) (lf 10537353364)) (node (lf 35738221977645) (lf 130849265778696) (lf 35738221977645) (lf 35738221977645)) (lf 111830139851395718072385586) (lf 3441009)) (node (node (lf 8412526040113757855876) (lf 125354795368544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1597507) (lf 140746078633996) (lf 1597507) (lf 1597507)) (lf 16846250171) (lf 125354795688036))) (node (node (node (lf 4630618117) (lf 1026922978950807610) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 9372062981116543303732) (lf 131403384938639) (lf 131403384938639)) (node (lf 69825498701911) (lf 9445795905419894161444) (lf 69825498701911) (lf 69825498701911)) (lf 3211529)) (node (node (lf 117108525670547) (lf 1135033563021803622) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564839) (lf 1071946878650048548) (lf 1564839) (lf 1564839)) (lf 16846266603) (lf 3522881)) (node (node (lf 105014032031887) (lf 783720903631814700) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 4697964552) (lf 106115557138605) (lf 106115557138605)) (lf 8121131109) (lf 3187075)) (node (node (lf 22542605918217) (lf 1144052854287220860) (lf 22542605918217) (lf 22542605918217)) (node (lf 745539) (lf 81373390077966) (lf 745539) (lf 745539)) (lf 141304224653501) (lf 878296496611885096))) (node (node (node (lf 1188963496369373188) (lf 107215269527616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446957) (lf 1144052852273938528) (lf 62126769446957) (lf 62126769446957)) (node (lf 1056865) (lf 15838576682) (lf 1056865) (lf 1056865)) (lf 3490067)) (node (node (lf 2080579607) (lf 85772108431384) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1071953475719815216) (lf 8120639529) (lf 8120639529)) (lf 139104127590573) (lf 3293515)) (node (node (lf 158336117375006) (lf 95667981385774) (lf 158336117375006) (lf 158336117375006)) (node (lf 4228341807) (lf 122052099489800) (lf 4228341807) (lf 4228341807)) (lf 16443547861) (lf 138551552344075)) (node (node (lf 32438747504683) (lf 774711501327269928) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 84672327663636) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 141304358887647) (lf 1116985075893731368))) (node (node (node (lf 43433863667727) (lf 1117009268907638868) (lf 43433863667727) (lf 43433863667727)) (node (lf 483379) (lf 140746079264776) (lf 483379) (lf 483379)) (node (lf 13134604257418382426180) (lf 122058407919676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408169)) (node (node (lf 1269787) (lf 9150368770466037219352) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 130853897093188) (lf 34638576050203) (lf 34638576050203)) (lf 140203773485231) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 1135009371148746810) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592305) (lf 846758097832804364) (lf 4362592305) (lf 4362592305)) (lf 17249018101) (lf 1135014318682636312)) (node (node (lf 59926403964941) (lf 9372080988917983051816) (lf 59926403964941) (lf 59926403964941)) (node (lf 14967038163) (lf 90170288537626) (lf 14967038163) (lf 14967038163)) (lf 70927023743073) (lf 107213927350316))))) (node (node (node (node (node (lf 155655) (lf 878307492130979886) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 9150368781461153497132) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761433) (lf 10335322138) (lf 1761433) (lf 1761433)) (lf 70926889590849)) (node (node (lf 81605370723245044522893318) (lf 1035945575126450262) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466531) (lf 974860) (lf 1466531) (lf 1466531)) (node (lf 130307497681061) (lf 122052099489860) (lf 130307497681061) (lf 130307497681061)) (lf 3309867)) (node (node (lf 102815008792731) (lf 83570400690200) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261234) (lf 2023494) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1144045712696983726) (lf 3457381)) (node (node (lf 99517413531813) (lf 1135012669683630144) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543153) (lf 792723697592205324) (lf 4362543153) (lf 4362543153)) (lf 8523849851) (lf 107213659275304))) (node (node (node (lf 1597579) (lf 1035935128759353396) (lf 1597579) (lf 1597579)) (node (lf 34637904994347) (lf 810743596881182766) (lf 34637904994347) (lf 34637904994347)) (node (lf 16846151899) (lf 103365099356196) (lf 16846151899) (lf 16846151899)) (lf 141304291885248)) (node (node (lf 14161240211) (lf 1035953271707844708) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 738675004706947098) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925227) (lf 129757271130206) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 2080595991) (lf 774711505353801768) (lf 2080595991) (lf 2080595991)) (node (lf 11658900734477227950124) (lf 1153002877057400840) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 2007219) (lf 3424627)) (node (node (lf 6912598055) (lf 1117018062383415396) (lf 6912598055) (lf 6912598055)) (node (lf 1459212463387459588) (lf 1153024867290284044) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389615725) (lf 136349911965816))) (node (node (node (lf 1105927) (lf 1144021520219095098) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410574) (lf 1116998268758130752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 140202699612375) (lf 12616957994) (lf 140202699612375) (lf 140202699612375)) (lf 3195149)) (node (node (lf 117110136316053) (lf 138551552344176) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023575) (lf 417834) (lf 2023575) (lf 2023575)) (lf 68726792478821) (lf 3260741)) (node (node (lf 999886538786652302) (lf 94568469757996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472861) (lf 96761721257992) (lf 139101174472861) (lf 139101174472861)) (lf 8389566517) (lf 3441021)) (node (node (lf 10920724719606218145828) (lf 7895981169550786134046) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 96766553096206) (lf 1925315) (lf 1925315)) (lf 1153060609606910140) (lf 878307491728326696))) (node (node (node (lf 106507) (lf 1144019867797536832) (lf 106507) (lf 106507)) (node (lf 11216124835161333661736) (lf 84665818103816) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7181492323) (lf 8707709976285125509168) (lf 7181492323) (lf 7181492323)) (lf 3490073)) (node (node (lf 10671546515) (lf 6346436649659320827928) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 12616958003) (lf 16711622837) (lf 16711622837)) (lf 138554371768492) (lf 3424599)) (node (node (lf 6644129827) (lf 1144009973333737518) (lf 6644129827) (lf 6644129827)) (node (lf 12953575611) (lf 1071978764487606280) (lf 12953575611) (lf 12953575611)) (lf 974951) (lf 864774700667502616)) (node (node (lf 90068884532266470469812234) (lf 783718701655769128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5704933445) (lf 96766955749396) (lf 5704933445) (lf 5704933445)) (lf 9445881521099733975230) (lf 878297596391964716)))) (node (node (node (node (lf 548899) (lf 1035935128356700206) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 864785693971841068) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711852185) (lf 1062934181703106586) (lf 16711852185) (lf 16711852185)) (lf 70926621089889)) (node (node (lf 783713206178758790) (lf 1144031966183538774) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 12013649934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155788370084) (lf 140746078863428) (lf 134155788370084) (lf 134155788370084)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 774706007795662878) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 15838666860) (lf 1548349) (lf 1548349)) (lf 70926084186161) (lf 3457383)) (node (node (lf 125906229502117) (lf 116558702444628) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728433) (lf 1062939679260966924) (lf 141300197728433) (lf 141300197728433)) (lf 17114833147) (lf 107214464581684))) (node (node (node (lf 7158066364012550996100) (lf 1135006071473012788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 1116988373153349678) (lf 25841409253391) (lf 25841409253391)) (node (lf 8389353557) (lf 1062939679261229092) (lf 8389353557) (lf 8389353557)) (lf 3227907)) (node (node (lf 10182836929063844724740) (lf 1117018065000661092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564857) (lf 1062934181702950938) (lf 1564857) (lf 1564857)) (node (lf 7449960547) (lf 140753327095916) (lf 7449960547) (lf 7449960547)) (lf 3309885)) (node (node (lf 2080563215) (lf 954855490448949288) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187741) (lf 90162772344840) (lf 106115557187741) (lf 106115557187741)) (lf 2056403) (lf 3252619)) (node (node (lf 15503532199) (lf 1135033560404557926) (lf 15503532199) (lf 15503532199)) (node (lf 12027664488512300269574) (lf 573452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8389500989) (lf 878294296917508126))) (node (node (node (lf 4764803079) (lf 963877535526600768) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 9372062987713613070400) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610177982622) (lf 557098) (lf 122610177982622) (lf 122610177982622)) (lf 3326221)) (node (node (lf 6641530511650192507012) (lf 1144050654123114616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 140746079264810) (lf 3825639465) (lf 3825639465)) (lf 68726792429613) (lf 3211591)) (node (node (lf 8191210140077751713934) (lf 1135001674567352364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905906333) (lf 12616957960) (lf 139100905906333) (lf 139100905906333)) (lf 16980582645) (lf 3408255)) (node (node (lf 101716705222821) (lf 783713204097630238) (lf 101716705222821) (lf 101716705222821)) (node (lf 128657491771530) (lf 1071934784022282254) (lf 128657491771530) (lf 128657491771530)) (lf 69826438225983) (lf 92368305651752))) (node (node (node (lf 1171595) (lf 116557561462868) (lf 1171595) (lf 1171595)) (node (lf 11879702697) (lf 417800) (lf 11879702697) (lf 11879702697)) (node (lf 15504007331) (lf 8707863098672456384560) (lf 15504007331) (lf 15504007331)) (lf 3326235)) (node (node (lf 1677910025) (lf 9150341748868272947224) (lf 1677910025) (lf 1677910025)) (node (lf 12416524441) (lf 122057803939908) (lf 12416524441) (lf 12416524441)) (lf 62129856897071) (lf 3178845)) (node (node (lf 1351717) (lf 1135006072613863476) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 17180917768) (lf 12819325103) (lf 12819325103)) (lf 2023655) (lf 83572212629528)) (node (node (lf 26941055131661) (lf 1134999473396383784) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416725) (lf 9932685332) (lf 16443416725) (lf 16443416725)) (lf 70927023841401) (lf 954870334929666092)))) (node (node (node (node (lf 1204357) (lf 878304193998700596) (lf 1204357) (lf 1204357)) (node (lf 103365905588388) (lf 963864884700430380) (lf 103365905588388) (lf 103365905588388)) (node (lf 778331) (lf 140747824168986) (lf 778331) (lf 778331)) (lf 116061638510497148659564608)) (node (node (lf 1543675923) (lf 9329049696) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 693635709898276884) (lf 103916265447589) (lf 103916265447589)) (node (lf 61029808365639) (lf 15972810820) (lf 61029808365639) (lf 61029808365639)) (lf 3375413)) (node (node (lf 8043618172539877081226) (lf 954849992890810398) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 1153057310265835630) (lf 33539064504365) (lf 33539064504365)) (lf 1007733) (lf 3342701)) (node (node (lf 8412490009117514285188) (lf 117658213941334) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151792) (lf 4563746828) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17114816747) (lf 116561320050772))) (node (node (node (lf 4630585349) (lf 954870335869190202) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 1116988373153480750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 191323345518682) (lf 129753378816036) (lf 191323345518682) (lf 191323345518682)) (lf 3547567)) (node (node (lf 86321931657363) (lf 1144039662764933220) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 12013830180) (lf 1564851) (lf 1564851)) (lf 8255266859) (lf 3408193)) (node (node (lf 6375858207) (lf 1116985077034582056) (lf 6375858207) (lf 6375858207)) (node (lf 103916399599773) (lf 1153011673150554120) (lf 103916399599773) (lf 103916399599773)) (lf 9224480056518695862450) (lf 3449251)) (node (node (lf 15503515783) (lf 139648446742640) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 15972810764) (lf 745551) (lf 745551)) (lf 139105067180221) (lf 107212987695134))) (node (node (node (lf 11208351879) (lf 1026927930309902400) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 139646433362016) (lf 62125695688745) (lf 62125695688745)) (node (lf 8657838175) (lf 129749620408362) (lf 8657838175) (lf 8657838175)) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 756690509506084888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543129) (lf 11811577904) (lf 4362543129) (lf 4362543129)) (lf 139104127639781) (lf 3195211)) (node (node (lf 6510092313) (lf 864786796436258862) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 557064) (lf 1564735) (lf 1564735)) (lf 16980549861) (lf 3211649)) (node (node (lf 101166412513444) (lf 1116979577060327454) (lf 101166412513444) (lf 101166412513444)) (node (lf 7449862223) (lf 129751902421006) (lf 7449862223) (lf 7449862223)) (lf 115457138711701987074490430) (lf 1035935127954047016))) (node (node (node (lf 147337511018506) (lf 1035944475614822484) (lf 147337511018506) (lf 147337511018506)) (node (lf 12953460909) (lf 129750358917128) (lf 12953460909) (lf 12953460909)) (node (lf 55531981545509) (lf 12617023548) (lf 55531981545509) (lf 55531981545509)) (lf 3227941)) (node (node (lf 10268893333) (lf 774702706307989528) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 974916) (lf 34638710399003) (lf 34638710399003)) (lf 110621361578709332567834702) (lf 3342685)) (node (node (lf 55528894308389) (lf 1026922980091658298) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 9529573388) (lf 17114325167) (lf 17114325167)) (lf 13872528070710259515448) (lf 1035935126880305176)) (node (node (lf 59926403964965) (lf 1144006672785473576) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 129752305074196) (lf 47834326425623) (lf 47834326425623)) (lf 70927023808625) (lf 1026927928967725100)))) (node (node (node (node (lf 1335431) (lf 98965375418420) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 1116987273641852972) (lf 129754989961380) (lf 129754989961380)) (node (lf 8255168603) (lf 1062939679261016100) (lf 8255168603) (lf 8255168603)) (lf 141304358969537)) (node (node (lf 82814444134824463330082835) (lf 138547794247776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 12013699092) (lf 134702859460773) (lf 134702859460773)) (node (lf 131407143526567) (lf 15838576710) (lf 131407143526567) (lf 131407143526567)) (lf 3359031)) (node (node (lf 12617752730) (lf 86871888494622) (lf 12617752730) (lf 12617752730)) (node (lf 68723839311925) (lf 140746078388232) (lf 68723839311925) (lf 68723839311925)) (lf 2023669) (lf 3457393)) (node (node (lf 1368103) (lf 10469900384) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 11811553292) (lf 565315) (lf 565315)) (lf 16846119099) (lf 125357413072996))) (node (node (node (lf 2483200005) (lf 1035935129162006586) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 105560633245760) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332690001951) (lf 846773490995822634) (lf 53332690001951) (lf 53332690001951)) (lf 3227913)) (node (node (lf 117110136283283) (lf 1144040762276560998) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564823) (lf 1153057305299779620) (lf 1564823) (lf 1564823)) (lf 16040943843) (lf 3547567)) (node (node (lf 122606218076303) (lf 810742501396086828) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 122052099260424) (lf 106115557138589) (lf 106115557138589)) (lf 8121131093) (lf 3219847)) (node (node (lf 26940786663433) (lf 6420223629252828135454) (lf 26940786663433) (lf 26940786663433)) (node (lf 876611) (lf 9445426598155821203470) (lf 876611) (lf 876611)) (lf 139104664527037) (lf 878297596123529256))) (node (node (node (lf 1188972292462395396) (lf 1116998270033264704) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 1135043453861691504) (lf 62126769446953) (lf 62126769446953)) (node (lf 1859683) (lf 15972810794) (lf 1859683) (lf 1859683)) (lf 3522835)) (node (node (lf 5838675991) (lf 6198817661073102192664) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1153018270220443696) (lf 8120639513) (lf 8120639513)) (lf 138554371817700) (lf 3342667)) (node (node (lf 158336117375000) (lf 1026916383021891630) (lf 158336117375000) (lf 158336117375000)) (node (lf 4228341791) (lf 573448) (lf 4228341791) (lf 4228341791)) (lf 16443547829) (lf 107212853936152)) (node (node (lf 58827026554915) (lf 774711502401011752) (lf 58827026554915) (lf 58827026554915)) (node (lf 5839167571) (lf 90169885884436) (lf 5839167571) (lf 5839167571)) (lf 141304358887615) (lf 1116999921246863400))) (node (node (node (lf 9961448981879698046982) (lf 1135023663659057236) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417827) (lf 140754065293320) (lf 417827) (lf 417827)) (node (lf 13134604257418382426148) (lf 129754989428796) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424553)) (node (node (lf 10404224882845061103626) (lf 9371729699350954491928) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 67623924883483) (lf 135805658841156) (lf 67623924883483) (lf 67623924883483)) (lf 139654017663206) (lf 3342687)) (node (node (lf 88255274414894044026257412) (lf 1144016570403504186) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575999) (lf 9932275724) (lf 8657575999) (lf 8657575999)) (lf 16712114361) (lf 1143997877564981272)) (node (node (lf 26941055082509) (lf 6641611587432091074604) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 1062934181702877210) (lf 14967038103) (lf 14967038103)) (lf 70927023743041) (lf 1116999921515298860))))))
set_option maxRecDepth 524288 in
private def p21310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c1a28015068200940cd82e90e7609e40e948398ad6341a39dc3cd057a0b140d581af0a022cbc39d8d071182233c2fe889a905f0af41cc47c584f615043e2482986d60e623e2c56305a61f12179c02305e61fee2b582f11a0d1f661bb85008ccf199c44b88391181199e33387fb0c1e2142179c02310520bcc44d85fd0fb2233a179c0230e761fec30782f310a120a601188971182184c39d82f310b520661b683948ff7184430988968fe30af415781d88fb3230417986668b0715ac17885828f9f15ac2c142f385d20db413c839280470bcc01188490f9d008e17987cf0bf2183c437802305d61f64464836d072a0c3c1a2834110521fea3e7c86f00460bcc3e7881911060bac1b68395061e0d141a0882f0fe1206640c82f290ff071c1558ccd0cf521be44f82f28c730dcc31c4867849a024a148c27b052118d62b6858f0bc503d631a80f4909b0a0c1a082e10ab60a9a40fc56f10991dfe3a687308d3f21e40e546818e421a0231cc071050a166c186412185561a7c31c87310af1008e179877f0046227c3f888830b1e048440cc8510c22225a090c3450b8e17142ad827710dd008e179860f0bf22324179889f118a0bcc307877f00e21fec1a2802302421e8a3bfc2f3111621fc3bf88670c26228a3bfc2f311161dfc2c788c50f9e214440c881f0ab617141a687988e6b1cdc39a4819863a2062462c84905e5222e179888b113f227c44b86051189227e301860f113d222e179888b061e0d0466a88299032207c307882899ab0bcc44583470f09222e0f4888b0c1e18142fc8cd49a07308c61382031719008e01180150b1e17142ac855b01a933561e688c9118a171c2c784e11727155c2e2488b80e2047c3cc473b8e76220e45185f7112d1cee30785f9119118d631a873a90ff17e42fd8850860b01c4142830490f31a04390873890df009400a886b842e13740cc486385060b8415348498c1e20e6309885a905f207c40cc2dd0ac609ec2a081730f8b15e414787b58d321cca3bfc77f113e181c428477f8c0a184c431477b81ca0de40a2414b86d605120a3c147057e052a179c2f308ba226a3b7c15b0ed7191c339c73f0ce51d9e29685c08d7b156c2e246378c6e1af2182c36706090bce1798553103e15ac3b3858305da206430a88288ecf153c417860910511c3e37487210e1d1b8e2b58551109a0ac42c145538ad61554173858285e7009414580150ad60bcc2c185510332154c2a787c50dc61d9c43f860910f11d9e3e2876b0ad60bcc2c185390aa2153c2a98025051600540cc86e30ece22c430488a88ecf10440bb82cf0ef609ec2b480df015a0a4c34b84570c72220a371c0150516008c437889102ee104406a876f015a2f7a179c7c505161dac1f9856b079601c40378023002a0abc15982ed0afe0bcc20580d50dc621244288767015a1dfc433886b1092214421888628eff0fcc1e585cd087a11345fa46e387e6009c01183cb07c6005414580d505660abc15685690efe037c0ab886f07be1534056888b0a5a1b8c41c85951a02227c2fa88a28dc71534167827b0ad201c4037831105222ef45ee86970c721b8c65e843b0272053c3da488b859e09ec038830d0a6e20e422f831105222f8c5ee869705fe1c8e31c87230a39220e3718cbc8eff0f2c038806f17261dbc300877f10d7163c68185e6909b11a425146b78d6e1a663a286988fbb18e434f82aa8ed715ac3ee858305e60bb4202876a8cff1cdc33f47098e9a1c223eec4050fb91dee218877a8fbb154c2a7886b111610c4441476b909a1dac0ab88828f8b1f143ee47e187be335465e47c58fb21f3c2b586150c121f143f082ed1a0f153c2c1471f8e421c7a298c531059134162c785369a070514227485f8b1e170410985c48ccf217c30a889a8c6b18d43334c19850a3062680c2850ada166c29b42a585060a925c9c76f0ef618343b34b87970e3404621820b172534060fa81f7174130fe1068c3e996f162c180c27d060130662cd8cb6970f30945c381fd183133fe384874d0cf52cd60fe84ad09a52cbe2c785e4848f2cbc0fe8b34848b091415e824699fb05a40dc46638e32198a2e5c285060e14a416442a385060a8a2e3c5cb0a42171a2e4c2850b2a0c2a249c285060912362ac85c8873712342918492872f0e6c157839699f7291452b861114b533e65238a5f0bea298267bc55d091533d617781d88e271c4c362c72f0d891a2e15e8392847308e4155868b0e6e1a8a346c7210d19076e2ee8503079211320eac1d50562076a679c6470e7e1a3a0f1c06d03c51a0e39e86828c6301d432486310d8a0ea2678c64b19df1c643794ced873e11ec1d44ceb873e11ec02183a88d0f155c29b46338c661a1a674c4b9079d339e36486798dfa19e2672c4250a6d338e25c84e08d0b1cfc3424ce1845a020a66fc429079d01d6033807499bb010c0e0804f00bd336e259822b03c5020e034808299b30bac1cc4cd787f6335628e86e519a71d1439246cd8e7a1b32668c50b09a1333e25684d0999b1d3434f4ccb882e1112664c6830e7a1912663c0530105331632286518e7a1942661c73d0cd1330638a86fd0c9932fe32486778e5e19da65ec3df07f532ee05b80c1005d32e62b781af059132de1b9830c996b118423f4cb3859a0c441c54cb188c2126a51bc25d04a228da2bac5630ae9) (ReplayFast.packedGroup 6 0x14da6cdc193032e12241534d998762088c24a850099b712cc0b18cda9b2f019c0f784b31a2e193c36f4d9589661a8a6aac0a507c521466aa82a681b30ec44288cc681a7036400b80d29b2707fc0e08d919a2e351c6884d8f885614da6c6c36f0d7d362e6a380729b1312e410884e09b0f07fc66e8d471a2d36161f587289b07192431f805c9b030fac058472d8c9a191431986510e5935fe01d816300ea35f666487069af70fac1d34d798c5a35d26bbc5990bd535d632280748dab11fc38286d49ae71cfc1dc81e29ae3186c2e24d6f87b608cc39f4ce187b633826b6c41d020935ae20b84349ad3193c0394d678c8a01ca6b2c6cd0d81358e2ac85c48cd319a46af4d618bba11326afc09902010c262cf83089abb19440404d5b8cd6195c04046698cd221fa6acc16303c5354e2d4850f09a5349e6ab83a899c301246704d078dfa1c2a66dc23303c532f620b86de996710740814cb1807201d244fc3c1086d21fe1f583aa90df028c0884759806201ca3a2c04901011d0e1038d168e7f0124041473d88a21cde2cd8373060d1c961168cc6827304e4392872f800e0202396c0830012078a395c03110fd1ca6033886e8c6300f43184727873e354a392c06b113d1c862b38d0683c301b40f041e780da079a38cc567196112762b3849c8937159c24d43a7873e0e9a0f2c06d03c91c1e0368cda87570e7c1d543a9873e0ea21fdc56907f51c062b48cbc8aef158c2bb45798ac615e22eac5650ba9175e2b285d68ba315942e845d38aca174a07fc06b01fd04160358104820701ac08143ad87420eb21d9c3a107650ec61d083b0820301ac080408580d2021214ac27b05290a3613d828c851f09ec147429384f60a4a03fc06900fd021e0348086810301a404043af87420eba36bc359196501ce033807280ef019c03b46bf850a349a32dc6bf0cb51ace39b86d68cbf1cdc32f46b18d661ac2344c6b30d1119be359866e8cb31acc32c46a38e7e1a8a04fc701013d1bae38086ea8e0b1c8438346fd8e8a1c92317c7450c5d1be63a287428dc31d1438246ab8e8a1aaa36ec6fd0eb11abe37e86ae81c71c6407140118e5e0042368c72f0da1199639e86648c5b1cf431646db8e7a1be228ec72d0a391b66395851c8daf1c9c28e46d58e5214721eec6e107b90f0e36d83c28d4b1b641e146a38dae0f0a350c6dd0785199636a83c285571a94155465f8d460aaa32ec6a10555038e33280e2813f197404f465b8cbe027a317c65b013d004631780108c5b18b40084cc787aa01a466348c986ca23223d1c56f0f452cbe2b68b2e822701c4089410f80e2043a08ac0710229045e0388116811f01bc04745e38ada178a186c28506190c2e142830a8bd715b42f545e58ada1792088c07102210f8e1d183e28bd315b42f440a9851202a2153c283054d128e2b784a2894315bc25044a58ade1292238c3a508e110062b88400804717b401146fb8e321bea6abc6c30c791c6e37e871a847708ec2804d55808a065a6a9c03d041611ec318487f9a22017416d887e99ff33fc0e34d518e261342321c6b30c85306e10581fd1835353e2d7843699a7013c688419d8556147466986a0832b067400c81949a9b0b8417580ce827704ec1644d4b8c6619b2353c2ab0d7e1a9a6a4c02901a91bc639a85748ce710dc0af86730de1350e1038d429a8f18f4323c73f0c8d35161c48c829a8707c45ca4d1980e23462379c6f30e321b1a689c5990bcd27f62d784d293f300c468949ef93f227bc2fc89fc9a8333cc13245df8bbe08fc2814d3785d634dc07d4309850a0dc41844d3f876e16b469ec45d086d34ee14283088e1b1cdc38646958d661a52031c01300c51c96392851c9a7303941ba81448777007c0cb4063803e064a030c3bb00ed0006031800100c134de15f83909a6b192c33a815e816702cc330c72f0cc119a6334873d0d811b9e39b86e6860f0a1418346718cd21cf43384d338bba1142698c4c1097e14da697c38102b934b617083909a57066414d82c89a5317742814d278b2a0c1a692c3a50a6d348e17c83249a430bac1c8445788ae10da68fc29b01a91ab638c86ac8c9f1acc32746758e3219d268ec68f04c9346e39f86f09a33028c21481109a2f00c403a44558ae215b422a4d158ae215b42264d1380e61914323873d0e7e19a431e8101000e017a688c03100bd343e068833f01a919ae38c866a8b6b16d42dd85369983330403a4d0d8e2a1bd2660ccc109a5342e0e0817a8d271bf4349486f807a21ba684c067007201ca683c1a519611c5637e871499ab0f2422745e78ada179a666c0a3005d233e17881d89193161c2b285f109e2174a462c28301860b9415346df8dbe0f0a3bfc36d072518fe397863e848309040da84fe8e971dfc3a542f38bda0bca35bc6b705212306038806f06d603a40a2414b879601c40378451089a0ffc0a548a380de024a181c27d06051d363a6874a913f108409c810091370afc1cc489790b601d2445c6530d871cfc361488399861912437c073074e216e32786b30d952146368872f0ca91a6e39b869a909302b414846a98e9a1aa22bdc5630af511f6230847c8ff701c419a85c88f4706bc2514799815a2faa39dc7b50521199e1a7811e85e7008c17987fb0ccd0bce17983470f46008c174873b0aae1f3c17983470f32183c3d3473b85e6)) (q (ReplayFast.packedGroup 6 0x3afa768c53b0aed3b3e0d181c69d9b0d3c765c0711d93047c3ce4ec7907a18e445a4ec58a820a3a761c2e11d83156c1524ebf863e20f40ef88b08237030c08d4d3980e201bc69c4b9d973a2eec0fb8b909abb162c18145878b0e17521b7c36f061932fe1b7850290bf153c42f407b895a07f403a864d0c8a1c5466184d50b16151c1818291083a357c04c807a8d0735743ac41df80e20ce42e4417f8d06330c0f281e10782002c082407d80ea32fc0bf407b80f601f431681df0cc923061bb8cfe87971074080888300ed051e038806f028e0f2c460861d0899092e161824a9d7b16342ea4dd9806201246ec805e9d77163422085d49d730dac1ca4d738c8a194432686331ae50b9e17382a69d6f08cc2884eb585ce1554152466b87aa19aa356c6ad0c953ace10884e290c70f341718187043e0a942af855b09bd03362b080cd10c53ac60fe80748eff0bb430f877e8dff196437f4d4b883a0be47558d4b1c393abe1a183969c77058c3834da78076369a026c09b01ba0402025c04b0099141e1e38506877b0e0c1de4e1d896638ea097c2ef03a10146028812f010131e670e805c8cdb31445d581f918f10eee00983ba877f0f4c74f43bd8b5a0c92006c3bd001a0efc75582f90cda3ab631981e69d570be40824ea9853a064a753c1191a313a9624484870a6d3a8e16982929c9b09f41af86a6893b0694230849c8e8b0d142e3413382661d12723c3d51c9936660f78074896312a425886d48cd7014c32886cd1b32020a1e1c06b095a07ec17c83c30d4219ac31981050016391a750c459082e353a72cc03d074d341e23084ab1a0e1c62726c6cd0ca2014c726808107e63962713ce270e313a7e02783b09ad3081c03a4433874e1bcc21946f7886e0f8e6b486f6814f029c1f14e9d8b7a139a729ce5300ed038607087009d370b0c0ec4e998092362a74bc04f00b9013602687dc9d2b09d410e4e9387a60eba748c029003203526a4c0451a92066a747c1c70af321e42bc4e8d85261a643998e38824306fc0904e8b85d60e526e3c0131b8d3a263da82929d0f09dc1cb4e85808a0354741c02903313a061ea8e4c9cff082403a4e7d8a7e15da73dc941127e0c444a14e75841a39d273cce7918ba08346234e7983fa07e463f4e7783f2080c61f8c429ceb07e41048c1e987f07f461f4e73807a01d209cccc30ca20f6409c4e718092014c58c4db1807a36c2737cb8d08f62ed2043c05307aa021a736c3c909bd37c62a08df09cd71cd438e4e69807a225c1d34e67879239962b7856d09fd398e024805e9cc301140674631873e18c2706c04501a603441418e0c9abb01246ae86449cbf0c9c19282cd052539760488bc09cb7081c28584d29cb304942274e57883a040272acd091ca733c421a4df980da37e2728c0530761393e10380769c9b014c1d74d5f883a357a358c6b10ded392e01880490e7e0204688805d06c6037412781a30e55392614c80ce9c8f12b40f34e45809e0eba721c03d00e539062a981928b2714f42ba41138852044a2c8c5910b260f3a71fc3650ba538f6009801f033538ee11581e49c7315042bc4e378b1a0c0a71ac33f072938ce2ad88c49c6312e42714cff8b1e179a22bc41708ad33b632486470d8a33b467f83a88cfb1aac33e4e2f86f217aa716c3e31b3938ae25385a309c538a61f18d9e9c4f05940d381e299ff013c31e86cf00ba017c1d882db19fd389625c84de9c47341c3904dfd809e105c6fe4e218d021a72370c1c70dc211fa70fc3c909c11b86370867c9b5f00cc6d74e1d9aba18ea6cec4e709c216446ce4d7980ce07d40b18d78802300443244e1b8c5e197270cc5dd08a5385e0278d8b8062362a70ac16302f9384e20e86a29c2319446ff4e0f88520532445c03707aa1d1444583a89a3304fc68c4dfb8abe37ea706c0a10591382e004805e9a4f00dc6934dd58446375269dc5951a75382607680d499cf339c0be4e07805e02ec0cd4d9587a63652702c64300bd35966b283a89a4f337423d8d269c07001c02d4e01895a19926ffc05307aa02026fec41b083200dc1d7805d01be37f26e9c7231ba537f61d383a9075e0ec41f4846119ad37ee0c782a49bf312b43514df78972177427f4df5895a078a6f9c3a70de635aa6f8c2d30aed37be1198cc68b371b1c36586630c86166c0584d578082013c6ab459b800e01721b9c59b06e617926f6c0490082355e6d78d571af701046bd46f98df216c26e1c13508b2370a6f5c1290e8933462548cd09bd3191c6844de787ae19926f2c2e5054d378e1fc819c9bc308f411f82c89bbf00243834ddd8282050c1644d6b88b235aa6edc3cf022a16741834dd98c7a375e32387589bab04940474dd38e8216c20c2c185005d374615781489b9f04b421081009b17362c6d74d1f81f2347a6e6c3b107660f441fd4dcb8966078a09ec05500ae0b2209dc13d027537266cf83ce99ff069467f87209ab710740948d5b0201371e00f81989b8b03e407b82c89b8736fc0ad86750cad36fe1ec8dbe9b8302640584dbf826a02026dec3fd07c536ee02983d51b7304a46dbc081198a01ca6dac4b919bf01c466f4db3809201726d8cda300e536be078805c9b5b0bf417f819c9b57216c43f4da98cc6192a6d3c1ff00e936866d08cc69b4b01d46d1c85b07513686329864700e9367e25e8d9d8976) (q (ReplayFast.packedGroup 6 0x191431680470c9a1abc319806f04fa09ec54b8aa9064e168c2d680911536085c56084f315be01143e981e115ba088c28184df0bbe17640c1818f060e205c6668aaa955302445684a0994122b0a553c5cd08892a6609f826b011d2a5e059821315ad02ce059879c941300f461f493f80ea1ab4191475b8e8e2a9a059c03d01662b9c61544f3894e13ca059c0b3066b11cc6d840b3985609f413d8ce7066a1d1c0598aa7152e0a7455481ef0f7224fc50484a70676139219acc2b1c86192c67780b318c609f413d85bd066a0cec08c834d0eb6282219ac5a3066a07bc5668a9908ae34645624d0b81460464022829d01ad339e615827d04f607fc631833506760d34504433584fa09ec49f83351281318e27284a718c532162168d8e95531d1c5544c2b98562b5a573cc3f15cd318e3dc8ac689e713cc5604a9b81662a6a555c74715551ee613e827f007a07bc3dc8d98987f080c2b086ad00e930ae048879c9843006c0168192852f0a5c0ca4c1b8146045a602c55f05492f26290852d091d2f0e2de8cfe977f155c247479d8f3a2a325ddc29d032908de0218236974f00ec6bc4669808219a25c8c1ed1a952a560368d94916b07bc6bf468d80661a3233fc0350cfd18e61068638834f0b4c0d348b1883a3aaa456c6031da10036007800c91530c3c73b48a3840e30fa448c20d1835220e1708e3490ff0e7c6c2409f8502027a32dc2810cb518be140862e90e7010443f486387aa394242ac3611d7921462a08ea2907b0b4c71c4823884a36f2405cd510751050e0a18377011d033619f80cc8ff70d0476147f58aa2160a3ecc85103291f4e25984f28f7333240f347b58c9a12cc75644f384fa09fc0fc81e6810b0f6c1cf8069082e390c22c81350c8a194436d8665010a13cc222479d873e01a4580805300211dee07c8e488ac3080c2b047738abe122a3adc1ef15311d1e72188830e830a0413e8d6c80230a0413f803d0022390a378c7d909fd02ce01e828104f634241f580b28d77011475446b9807a36ac68440b38166192235ac39f0e511a36140827b01e202ba33fc27f04f6342a31cc27d04f616bc19345c984fe09ec01d817a8ac309f413d838106450f3622c84171ca90d9642d8cb08667351c0004331817200ba184c0491b7d0b6620b843684970e8c69242458e461d020bec00902f909061d0841707a21992086c10d061108de67383a8843f0f6404041df9c0a1b2a0e5c4171bcd071619c8d8c834f3b143da8df0829f028c087414b89fa0f3a0a3c43f01c101f62b080c71bc901ee0d384ef0e31012e29e802385ba15da00ac071002a17b401188b100960c3c2e4883d00fa1fd4189831710aa208c3ce862100f6033471988ad0ea221cc3b9873505be39f209cc2dd0af501ee03880231162012c18785c900f620f203ec02311623b343ce404b804622c400a85ed00fa21547658139116a18e430d883d115a012c16c86b90e6a15ea09cc02311623b2c09c883d06761e7209cc07d10aa0d6c00a8ecb0bda01c4037804b0b1a1ad4354874d1c6e3af42e9843b09d204e4405812d0f720dd4125814e8273163400a85ed00fa21541ad8ecb00961ad43a685d309e222a203ec02311620054037861d112222d403e883d06c204e403d814702961d3c3dc86ab088238dc0948bc8827300541c788a280fb01c419885c88097224403e80231162012c3ce880b069e09443fa407d804622c400a85ed0dae208c1a6879c80f7008c45880150bda18740a38891116a1ee4032c3611d75008e00a85ed0046019442a861f115a14ec03e807b0de21d1a03ec30f1d9501ee011801500ca215430f88ad0a7622a431c883d0b1617b403885b1099a1e743fa8343023d0196448807b1122008c038806f02aa1dec3dc404b82ae05543b98d390f71008e01185a30c4e0052011c04b0046202a025c36904e20f3403782410489008e45a85a3079a088c1b288a90a06137c27888c90ea61a3401188a3002a09cc1c787f5060a133441e81dd18c5008e00a87d304ae068c4518237071e0c1441e81dd00c9005600a82f31162008c45a85f31121008e00a802300960ba41b68399002a008c13c804b802a0bcc45888550c1622a200ac8a3002a1fd4038804b041e3b2203dc1570ee5012e12680150fea012c187821f00f6215475f88231d6a22b403e826b101501f618780150fea218c3e982dd098631841e6807100de22a426f81df0af620f439c82f90e3e3adc5df407b802a019613b87f4809700543fa804b04ee2152025c04b06b20d6c763404b98c200543fa804b10461e741a48ba7185600ec0b1807c8097093400a87f500e20b341c586b50d52012c602879d066e0d3c41e8d5d1161012e12682cd07161ae434d80150fea01c40258ba70f3a0d3c4588547052202ac08e404b849a0b341c586bb0e3e1ad43a686a90d7219fc34d827b18c200543fa875b00de09d413587d3101622a40d1807b00ca2f0c54a865f013635e402581ca80f700c401d81c480cb08cc3ad806500ea191409c85d7116a18e441e807b0a2100963548696802b31840f483cd09c207a4012801518422e440cd81970ff62eec0f781f918ea32143ce826f0666202c0ee883c8ff7009400a81e90336065c0f88c751da622c43fd883d03ba09bc4054ed3899a22a2610c1f503ee2eea5c8cc3d184207f45c84ebf8622) (ReplayFast.packedGroup 6 0x18fc5e281f509e62f02568c05116d62f5c56881bb1bb12b460288dd91b6205d42398d79186d2b3e61481f518912a3670f8e2c90c736c40398dd90c8e05d46c2472d8b6614da387cb3303ea2d022d5c1351bfd14261b6850285130a2467e4303823221ba012c02506050bee01e872c80ff04946ff4051812201fc17d8b2300fe39a401e80750c62191436686510c9a18cc5a084ad00a22d7a27bcd0b165636ec5af405187aa014c4318e811bde01446df870e85f707f403f8b40803f0114555801f00aa34aa03fc09100fd08d66fa8c5480ff00f46d780750c9218fc32286510e4e093403f82fb009235fc6c580ef15422a745f7823519d90bee5de8e1717a508d602483db0266352c041407f9bca00f46d780750c9218fc32286510c9a18cc73483e50c6211cc1268dcb09ee17b411a850905f601246768dbf165231ec5838c551606327415084ad104617746988503044601fc0f28d3d024a0bd427d8c0c85f702ac01e80750c9a1abc318847508f239a439382fa846b1c9c01e80750c921b1431f86450ca20934033839f0b5601246bf8d6f07b603bc0998083046a0044564872a8b572a346d58bd289ef00f403a86490c7e39a41f2863108e6372c32686af049a13dc567804919da2ca463d8ca3051616aa567cbcb17b62f4c02785ab05162ca2284cca119da2f6217dc03d151a2a445e582fb178913de274803d00ea192431f8e6907ca18c42398dcb0c9a1c54126850909ee35fa284cbd917962b445ed44f781de0124324863f0c8a1944393803d00ce0e7c2548d6f07b604cc041823500221cac27b8509159d379601e8daf00ea1c9c72e8727156a2ae4126803d010233b46184cd78506335a6d7c4c3007a0e7c0f481fd1b5e39e40398db10e52192423983e50c7e19846e58ae717c513de326871b01020f6c27b4dcb841e13ca573c0f115cd36f60dd81949b67011414e8d790d7600a40b58cf701ad2b9e0008ae7015d36be0fe8727183936ae36683bf0ace019c2548da787a630fa6d2c76b00e516ae2d58385065135d613d8d7495a316ac5684d9585ba3a3a42dccb110b621ca297c52f0b81363e1b28b24998302040394a7194ea29c416442fb87ce16bc2568cc10a261c7434d8e5f05f61aca6c6c4c31cf131e60248c789b0b18f43298e4a99db00f46764ad18a122b42676c3d519d935fe68b8d471b6535e61078bba9adb11cc6d24d518ad615b4314408187b6012432286490ca218fc04080831aa20172396c3db04661cb403a4d59990a045a217c42f0cc9354606e83631a9708d43954d3d85f205fc6ba445b825a116a69cc5a91a792af66e7812d157913de2b2856709ed299e14e8a6695af11cc56b433383820ccc6d342d988b20b62697c1ab119d1d6e214875a95cf06ec1458194833b0d640ce40a181422b9a68fc0451a3d34961c4815e9a330e940b5802e99fb0a0c06a4ce78aae124254bca971681335e17082c8999f07bc62e41ff83fe07bc60f4669883a19a2666c2f91c3932d61f782a101a9318e20e83eb08690a6e14d80d2973715c42b6845295cb01b47004ac5895a2e6a54dcdf9173112c606f8ae4895f12bc258471386d20e4a338c3a90e2613520f0c1e10ce22a6a534c50b158904ee09d805714d130fe1cf86cd1bfa1992615c4a907a6199211bc03719d611ec10081c10d9608dc3218e0a81c31bac0704c1b87d20f9c66b459b806e03c46bd83eb0b3517a61b685e89653017402f80ed03763a12411c3ed10451ac635883288c33143c22e86188e1f1c043878e2695db16741854421825a108422241e185f20782573c0a30291208e05288228c330e242d4861895cb1c04387872095bf05ac238427b80da09ea56ec1bb03312b5e1f28e8487fb0ff46b04ad18952134a566c5af169d2b1e0cc802901ad2b1611581ed04c92b0e14e8e84958332d438c87090e052af60ad80951c11202e254850b10152ace23d8a96955b0d240cc480b808611ec100880a95570a0c1438198955317743144aa785fe1bf229ac283050e149c29a848b0331089615e814882170894113865c81cf039c0854a9b825a34ba1e1c41d0785099e2598266952f080438a84ad152e2a6a4fec20513f92a6e0f88cce952f18cc33c8e1504ae356222dc38908b60572536c2410dde3a82534c13b011a33f2533c0a302323982504c3eb1ad513ee2148c1a84cf08ac27d410b86e2042c0a441918712099a0c2c19103091f4e141828703351ee60918c1b023d1ed601e879d19e201d23cec41d086d1d6e09f808f003a045a3a3c3c909c5112e01e82f90f6a01d21ffc41d082e2ca21b2c3651af50506225841281d701540a083ff014203dc075467f82c6372a2e4c3d31c8915865a081f9169d13ce14e8d49032a03b40dd800084f7105c2598de6815f03c46d78007015d0786210812d0205060e3ce8183007a0e7c033827f050202cc0f480750c8a18b402386db0c9a1abc319827d04f61d1c50487b90e0e07841dc83c1094e088c04781250ac22ab409f8aed09e62b9213dc183007a0e7c033827f050202cc0f480750c8a18b4023864b0cea1b6c32686330cf209f410a8747158e1ee438381e107720f042538223011e049413d813f0eb619fc533427b844609ec33f8abd156613ce22c8aa70a0509ee5348a6d0b92116412a815c830700f41cf806704fe0a0405981e900ea)))) (q (q (ReplayFast.packedGroup 6 0x1cbc44f8bfd0e5a1924362845f187212e40578bc1171a1c2c1d4847309c2137c0f485a30b7a30ec22e87b4815f227c5fe872d0c8a330c3288121015d117e44f8bfd02422ad455c845f1719243e72c8b8c913f227c55b8bc1183a243c214872d0c8a194455d8c390972337c01582390222045c19b8122957735bc5994ab7983a243c44f8bdf08521cb432586750c9a18cc0488b8d1666308c07881ef0d1230ec22885dd1b16377c61c49fd8f72044a487c72d0c8a1944092813f13fa2f0244fc4290e5a1914328889f1d4e0c0c5e0812513f9227e39686450ca2227c5e089fd024a243a4fecdff1861243e214873d09f5227e214862f027e1cf2396c72d171a00f4616472f807a2e32396c07317191ca611581ef0cde0e246a0445f883a1cba1e0c4a90a1627f21dac13f08a1089e10380770c9a192c38a8cef1aa60f0469c412182422f041ea8c30824330c45c683d318720f4461a83b5186e0ee455a8ab901222ccc6118e17009e00c43ac820717be193432487150c6618fc3628d5300ba334c61d80ef01e606fc6168c1d04360e9c31883e907ce11d422f81e50446089c12b81db0242101450f445f956a2ae417a8dad0c5e2ff21dacc31171a02445998c230062013c1e98c3909720f4461a84c3076e0ed455d8ab70eb21914324864b0d9a18fc6778e1700ba334c6168bdf01da03bc0df87291b62208c1f283e907ce11cc56084df076637342d183f30dd210dc209870508ba153c23f8c3b08be1cb236ac463098e162436a470b960e2e3407e811f0122308c681889f0c9218fc59981d5128e00c4493894b04ae24f4618808d009e1c2c4874b078122085a44fcd17166511be0d9846f0945135603b864d0c961c54677889f09a91cbe033839f1c861ca43978db085270b44056829295d7159c2308e2295cf39ec5738969062625aa573c31d062e25c252dcae715d629042ff8a5a95d717f430a8a4e95cf184430785f714892b46022829d033511c625d847086031634180468988ba349210fc049043d19be0f78076820b19bc3448104800b00143834acf8422123a143c287050601140cc40db83de036a564c5bd042d1a6e34d8750952717ac3114a9187021fb246cc8d902a62602547ccc51c8522c670886448daf0ae415b82ad057629c235bc2cd06221adc36b4891930e0c644b8444b807a07e403a844b0c8a002c66188b090c707e46ba472f8c8a15241f384af0cc91cae6b28e448e1f07f459d470b82a60172372c13f011d113e214813f089d19fe214813f022118be09f84fa8ac3107469c453185ba071a1b2c03b1cfd0d8e5d4820b18590aae3f481770fed08e61d283c709c62efc27041f583ea30740fc8c26846315c420941e7980a3b0427340e581ca05220e7ccc90cfd06862948530820722440d040ff81fe040c00583c103cd04567078114839b0d2406a41a19cea2b3a070c1cf039a0b22057c1290e5e395a040c081046202bc0d08365007a01d432486c5075211cc0708d8e834302bc118808103410826197811683eb07d41048c46834321fc5928aa103d2060c3ac8db10342191423983d50ca21582057c081177a08c401e8b2301e234246d8864908e618fc3308001015e05dc5e0821115cd08c6040805117ae01445b580511d322fda0d0c03d10c505c61f384ae816705c40d04081810200f46b6823901660204055803d01c201d41558645097219ac5af40e1830600f41cf8d7f1a2e012432286491cd21944366863f01c2398c16d85610422084c1b18c55160a30c41f380fd01de08c22b0cce30ac108c60de8163174e08c46b94363807a01d4324863f0c8a1b3466186510c9a18cc7348d7f01c2315463d83631819158662a8d6f19410d8e6f582f907c10aae5a080db16d9038601e8e6305b601241ea8e811d3e37fc663856901be06941b182ab1b7e0382118c2311c3513de6ce80a515190f861db83b9020b041400581e6847302cc040803d073e01d432286490c961b1467783a908e62f1411c8bd505b209ec2d18e2517b108e60408e69016600f403a86451986192436283a908e62f141f3863f0d9a2a445498a8f1646060c055839f00ce093421d882317a6013c669805d05b603bc17d8bcb07c2084411c8bc087c32a442708ce3094e369c5ec42fb8426139c2df8d9c8473058c5d381bd047218bc38586e505f508e601e844b1a7a0be411c812b19650bee6e68701034a172438c422f8b5a115a099c4a709bd036e25982fa81670204028803d073e019c12680b302de2c345878bd716d635fc68b80490c8a1924734863f0d8a317473183a905b615240d0862d1ae6036c11781328343068423286e0826708c439540b3810202ac028803d073e019c5868b0f17ae30dc5b58d7f1a2e012432286491cd2194431f86c51cc60ea416d81bd02e218b41f080db01660f5464f40b39bd604cc70d40818e1e07a427b80b3010208240fc830f007a09345688561159233046d88c5f08e63622568c08103f22f12387c081041207e460e44f781020c3c73c44f38b5a10e2040c08109e62f2c5a78aeb03d202cc01e824d1b623764239817519c6330464044f38102014463f408183d200f41cf824d15a202cc27987291b6201cc1f284730c92338c31f80811b9613da040c70f007a37640ba8ab9010230e2279c1e9007a0e7c59187291b6201cc1f284730c92) (ReplayFast.packedGroup 6 0x1e9e18d824f12551e564aa8965063624f23c2c53f0a8a26e23aac24f15951d2e4dd8963136624dc12b8bd48dd715d439887390e9a1a0442a8967127627240d185308b27244c4bf897b088217543a887350b2604e44bb818b12551ab630285f313750c164d18923088226f20a7c305029d13ee2ba874b10a9053e07084ab06d60b940a782a70aaa213419880590c460e5a255c2e500b20e42183c05905ca0da41c841f583f234f20f3c36b0291040e2f789a480b30b9402c83070ff6301461a80e1095607a40f381e903ea040c3568e6f021912ae02c87fb060e01f413b814c830b2e5c30185ef136d051630289b4821f180c4f84059973602e418380e1183a09c403e824d060e05bc0c28b9b00b209e40a284070ae61e14062818102d21d5419884fb1232114c5d981f918b5016613c805904ee0eea02cc10f057a024402c410f860e0b946fd80e1173602e461a810f08e612ac6d886ac89572e942558057118905163c387970dd614fc0a28d95034a1e823aac927128a15e449e46eb8f1a1e1c2bc8796830b2e6c18380e100fa0b942038411134226644c8897b0f2a0cc44dd843d030a14642a489a71bf6062c4a689370dd63a2c66b85ed0ade21544d989ad0ea213b40d2870d09351bae4d08999137610f44bd836b06d2114c4b181dd18b5061618384111342101c4cc8795066226ec21e80e112f601f44c8818506d624840a386eb08ba1d5442a418581c20c1c208897b0f2a0cc44dd858d1342101c4cc843d04fa01f44c883df0ad21ea43d380b905ca3a2c66b85ed0ade21544d6874f0ea21bf43738461028e269c4908185021f0224087479581c20c1c208897b0f521e9c03e8991080e26644d080b9057a05a474580c50bda015c0878921028e10fc375875510aa26ec30e878b886226e23c2c7950f4e1e142bc878a860f0b941834c3581c22e6c05c80c318692e6e17280fa9597068c6ca4579834614c416e853f0af123165bb8b83118a2e62255c33119ae15c45cd8acb16162a240fc84aa986f25144b9831b132530d60a78c1d8122043a5d1ce6f175121e65d1831b12f6255443c892a9747249c49e894d10f3068c43c4b97936a26e42fb89bc93e326e430789a2933707e41068c50932f117461148c585f204a448946ad98ee313c5d48bd903f225022e5c4e30e8e38a2087c36b021d13ee229891918f90cc62b6836d19ad05161b4856f036a335a087c10f02890c1e06180fa860b030c09142a5974607ec5cb41a18bde27c208ac97512f617e44bf410f822a043a086c9a912ee0c6c4a440e185ca0d9c07085cb0549039e0408bcc81c30d9c18282e51d161ab427d810d0d7e1cdc18381a101c2008419880e690f314c429d88788663188c204844c81c323141728367060e06841c882830a5203842ce852d0e6e0cc40dc8503094121e643c8574918b0b941b383070a420a0c1c8852901c2167429686bf066209a43ec886f89c6122a356c5cb118913ee356836709f621bc24944fb878a13ea492c367060d246648c8925132e110c4d24925888210fc4cd49199236246421e89248d5b0b941b382a70b971484183432386461ab403b414d928e253c218894481cf0d9c198814d01ce015c017804501f50cc60b485ca830b061460240c5818a0cc20d6c1ad183930c62c686a90e9a0c041158e3e89cb129c2724c2d8cb20c22615c3d51d022ae41f983c91ac113ae2758e9e985302045d24c27806e368c68b40d980a60f5406c4c239a6a1d6250cc187143130760d4802e97fb165c2f14bdf80de33a237cc6f90e652f6662782f9180d2f5e290852d0921287650e857697a713b45e94bd589e22f4e2e985130ea71c7c3a9471d89de144c38e870d0e6a126c28c8576974f320c60b82f918c11cf60bb80ae89f7124c18380a3085a2e9a181c42909f60c0c39e4bcb8a0613fc5cac1b509451dbe096876f1c850f361f583cc971308fc0474a5d8e1a1c7250ece6b0a2528661718ec0942f0dac0a649cb8bfe29724e4c96704ae26da4e3c5410e7637c2255c4ab142e27242218a1c895712ac4e3843d139512ae21f8441143107de3858cf90956292a081cc7f02062e240fb8b94978b070405748a988f602ba451c8a911451c2e2e6870a9783011465a4a9587422a525dfc1eb1c750a4e2a6829286030d8418048ad85ba22b25dec4791a0d2e9e0388dda971b09f46d649f980d627e2599c0451c0d2ca62cb83ce960f0fa45604abb885204fc6994ab980a6177406cc50309fe088c24a80d8956f0e8461548a3914631240f78c66956b00d40e0805e8de70ea43798436955b13fc3788d1294cb12a472d490f8b5216bc64141ff840e07fa44fcc9518d2143c64c47b5955a065a397c4ab19f21cb6255872c8e171cbc67c84ab0e151cbe2fb85ff0be22932396c60b14c912ae30885fb09551c2e2fb85ef149112ae3038a62886b17dc2ff8a10815f02bc5c6421f826a087c090cde90ca502be616839f166600c403380af186a048472186450c92192c3628cef082e19940578c35082e2ad455c84ab086a10dc2a283e70daa0ea2255c0af08b230d222fc401082502be0578c231cba01e40578c23171a020461640af971a2ccc0578c37040e345c32286490c7e1b1461686cd006202bc61b80670876048455a8ab9121e0ea423a8c31009e391402e80df187e12ac60d40af985a)) (q (ReplayFast.packedGroup 6 0x1acc15487188a8f163c2a7861b0b850ed621483b484db0da4136424f8a8e05cc1478e21049d13ee310853e84db09b41cc4107820e0dc427d487986962862426c2e904e60e4241ec173034d1e9e170833d07211e7e0788e8c8a270da41a28269072101ee277807b14ba144a127c24f1d9d04f609e808e8f2b1e1c3c781770f3d1cee06e8e4c8dff1cec41e41b589fe06d4281451988de128c1d2802e888b1bfc22244f397062e945338b7e890b11742794481890214642424103845208b462940e181c2040c5da478b88a210023c2c03d1ad11d560b08adc8ea7294c52a8607147d1d2e03c80808e6b135c1e741cd839a0342397c2e105d20662379c6d509c51bae10a8ad08dcf0b4c4e346d78b6616e412546d58b6e16fc12546ad89c613842d184730de5071e0d18255038d1aae2a1858908c6147234fcd1b0d4638ac21b45cb885204422c9c3430729161e21283ce8ac7150c36a400583de00146cc453f85da1f3a29ac36d1a25144614e8045158d0b9e2aa82e689f70cec69d44ab81a2035414e811e88f70e3457a4409959e137a1d5c06d09660f4c36f438d95b22a14191c09101010b9613b862a8433102c315414785720ab40ec8534828b1c2c3978a50817302e40574131806201d408dcd4719a5043e55b864481f705bc10c40c78712276a05cc47b15e9019669380ae80b32f1436b402385ca0a0c0118341067a01642af841101f6031c05c829d00ca0c8c160856d0261019617280fb018e008c19f834106f603b41c78271021e05141c6856f0ada29fc2828c23162e046c0a384ed00ca259a0a2c02308220cfc1a08252821f008c1c782e501f6031c208833f06820e3454581450236043c4d0438d8046016417280fb01720a74063855f067a0d0414183238736101c2e54307874a123a182c03d112e0eaa180c3a307e1094e0a289a1021e267a0a2c145137218244d941458c1e0512123c5a104950806271849083ff17c44dd414f86d209c41cc414d915a0b7434f4147931a10c44d7413986da187c1cc411b931e267c21889b4821b1664672405980b2031c5cd4103970e080408140b584f2075203ec03900f90166208811b004609e41c6838f049a008c1a0833f00b20cf40a6810d02ea0b9407d829d016a0dec076813919ae051c0a7845d1879053e0cf81750996133c52f853d1b29051e0a38c23048d051e5ce8b8f0b52132c52a4139957e29ac4cb8a80823702d4011833d067e0d04172811b01f60a7402c814d03fe2e8a098c6230731046e0118341016a0cf419f811b170e053208dc02305ca0a7407d411588f631c2086c939126210c4497410383e22e12070c1ff170d02d60118341067a139a03ecd091b5202d202cc9a9131610c44ce402385ca016401182bd0721019627884ef136100563cf8015005d008e0a7811b09560dac1ab830706620164070807d05ca008c76081150206145c098810d0bda01944d3818b0e95019603e81470a2e164c098853f122e26544c5806503161d4449787350271051e4c4853f13410456310839682070164011814f023612ac1b58357060e0cc40708103021a17b408a8407123104561728ec102de15d4398874d03b21bac4aa897f12f213c42eb410d80b20e5a081c14f023601644d081030bda0e5a081c4ab06d6053c08d8331137603844bd858d060e258c011835700b2040c5ea89b2820725ec4dd8963124201943a786ab020604344a681ed04062e62086c9bb0b1a28643a5410398ca0c040ee89b3129a095c50c89368047053c08d84ab06d60cc4070807d05ca04346fd8411004625dc48e89ab1316269c4ce84410f0a13ea011c411029e046c255836b0662038403e81310046045412986ad02062682011c07d029e046c2088023026314f42a48990804701f40708059066212ac1ab836b029e046c086830705ca37ec0a384110646102403e8131060a008c2888920804701f42b189730046264a2b1c78b0a2315d427d873112fa1d342c34305932a10c44de4131860a14440d186e7088226ec4bf85630aea0b7413e873102621f72373c07d0862245a288c93b08822432191c2e5131225d44d18549064610260c381d280472644011892e8647246c4d0893100462692129c9bd060a268c27d89b8828f2564488895512ce25944af895d0a9211042f9858709f61d444b186e7028e10244ad402384fa158c0d182dd00461cc43a687dd0262161a086c14f02360c1c198805901c2043423987550f2a094c1cb84e70bda0c8c4be894f136a07742658c4286470c8c26788a317410c8e4a8894b09e2232426487530a21094e0708307029e046c02c810d0eaa1e5419182530f4d13ee2fc84fa8f4f26d418d89788647053c08d8059060e0c8a3aacc6508e60c8c6a184e718fd0c8e172893d109a0764493410d829e046c183833100b203840868c6506463ad43d3818b0eaa231449e47a792ee257c4a481dd188d0c8e632807d05ca0c8c4af8949049e07644994323980a062c1918755974a07bc6234323929e25144a88941127a253449385450bde30c43988022821b053c08d80e1021a0b94602818b029e046c255836b066201641bd828b0eaa102422989191766304462d8c6d04060be4191475580b20e5c0b7807d01c2053c08d8c37060e1e143ca87a7137224e43aa894e8f4f17b443c87a7118b249c426c2571295) (q (ReplayFast.packedGroup 6 0x10261e38e65074a154c293867905620bc42bf84a304961aa427f858f08111aa61d283a31842123c6ce4679878e20e43e7855109bd149e15685270f9d185e2c78b928c0f2be457a84d88a231cdc182885289e7019435e8eb508ab163c0bd427383d20194455827310ba115446185fb1196163c39b86bd060a20aa22aceb50a9e20ac1258595060909ce13987fb06931f6c0bb882a8217042c46388c30c0e217219bc333113a2284301889886670ccc463860f11990cce304860511850c1603283110fd621042ff8611108e217c421426d8b4601943f48329105617fc308883310be20b20e6c58f02f6232c2fd88c2833f200c3fe85f70ffd05ee0bd85ff0c2223420bdc8690bee2182085c10b10ca180c430410b8c22182c466409b8c222272032cc9917720c8c032809b078e2c4458a8caf0de6042a032c0651772014464c415b826a36da032cbb9193231d4103809b0986328c31884730ffa185c651809b005a2dbc0328e1715a22fea0acc1ef007a08a46d0411185f203fa085c89718ea026c6418397152103de174826c81372ee408584f30d8e026c28881e9193239cc3258cef16d235ac27986c7013614440858b69022204940f48c991ce6192c33a801b00560f941f58459164e03dc0ad410b89e60ccc0f48c991ce6192431f803d003600ac70b8e971cd203b41f281cd17f5026e04d8c1681ef03b40e6409b813632640f48e730c921b141f28e588137326404d811d0f2e0fac5fd409b86661b1c0f48c991ce6192c33a86490c7e193c01e84f3061e0e7400d802b015607340768e9702b20c143cb834f06920d0c19b8881103a212c41b8a7f14fa29e42a182cd05220d6435b841d08aa03dc07c86970d32055436486a90796202465b809b0215056600d802b09e6073464c803d03d239cc324863f066603b474b86c70c9619d432783e707d211542188c9903d239cc327864b0cea1b1c199803d0c9218fc0768e9708aa0f1422c8b691a2a10743228cc30e8202ac32686330cf21c54279830f073a008453e8a7b01ee03e4364808f012204946ee8c7519660f2c0ac819f070e002c04d837d0cba1a645a28291171a12d40f1825504b205ec59a8b37042a2dca364ca7b0d91115620e80ed078a0e74010815b0ede04940478b6908aa29ec07b80f90d9337845a283ab16e9198e6318dc102a6357a288c13f02210cce3318c75193200f40f48e730c921b141d484731cd20f9431f84f3005a006c0158d7b17e607340768b6300020ccc0dd8c330f6a1442363cca317b607a464c8e730c8a194401e84f31b7637fc0928c1702230f1408844f3977213cc1918c988d5b0e5415884a289e72ee42798ca303d2185e1cb8c751906024c30b81bb02622dba30bc3810f8e095c403808d0f62185c3568b5b0062013c6c18d168d5b00f473986490c7e3a5c5b744f3994607a42798c7501223a1c42e86ad0d8e2de458f83d5006e22640aa815718f11b1e0408c748d5b2eb45e88b5b1a2e19143288dff02aa2262331c0910cc519a63d187c68cc7323c0408bb080cb31d45b78ca300ca32ba321c81b063220d2189c3130fda0c5c40d431386260c443f4461782a6054442945778aee1fac19088448aef0c5c18c88008a071d840ab87d089e7093464183970702217226cc3c704261bca244c86510620c44422418d8aae122a0c0c181031a00ba07ac0df05be03d42bb41eb8566226a04cc89106220c7c4be4043821202bc5d4804308e60fac43986c70cc633bc0f58b830132318c3348153016107ae2398ba910e61b1c67781eb11922ddc2148ba910e6244436041eb88e62ea443986c90c660fac0848bc909122ecc214813f09b202445cf8b99021202bc5448a85177e07ac5db8db5049615743f744d980e213641e781118056044419b8116891321cc3638cef1411121625c8eb287db12e4281410982122dfc5d4859b163504265d48b1b090e12242398baf021201bc279410997522c6c01b8a89150a1224239848517720ea43608cc30212190c04a80a3014a1ab448e8b82821311cc244848717522c6c5d78a85151204245bb83ed08163a942d986231732176430b8bb68c872c6c5d7804f175200dc2398489090e0ea4365864302122ddc02e80ed01222e7c36486af008a035468f828b053a37ec5d283811732185c0f68bb70652168c71846ad805602946e44485975e2c6c5d48487091211cc24284f396ee042601b8a89150a0ea444586c1024a04a409a8b831766028c6ac85cb0212391a242c45d16362ea401b8473090a13cc5db8b990c2f2ebc1e9806d09662ebc5d48b1b006e0e7c1d4872b0d820fcc1208665176610742278b8289e7135c26e8a8917522a1424488c50b1e092c5ef84150d59121622e8b1b01562ea401b847307521b2c32186c719de1b2436e86af0d8a17b45d7804f073e024402f805d173e070c0768389090a2edc1e98919061e085427984e300d6107425386a4890b2ea40b784b9118a38c42e681e9042a2e942d684850652185c1f4879e9243047c069491d9b9e3a942138bb292332ee45d283970b5a290a489c7f51c8124467238bae919328245d948c5836a207c27f48a3884e3a92081c103179d225e641820318e91cae5d78b1b0e562ea2073c0e7178d1c6615e84a30de11c3654f8a8510fe2bd2359c0d5039a3ad22e1c48f0422122a154c4610e1a) (ReplayFast.packedGroup 6 0xe6c0e6816f10560c840d3443f887e223a2e1c4ef117d164e276880e8b0f0c7c18a881687170d6418a838a82f70e940bd436786da0d9a2bfc0371d2d149e0f68ccc8a230e8c2c341c785aa071a168c2d110910eae1d083aa821b15b408645098bfe1cb2283c03d075104e6176813889f7153c27d44f3871a2b4a0b1c5a302c513661ea8ab8881312a45de43338a1a1ca200fc057003d00461cf801082eb058c182886504e201940b188a1060a219419983c7005a006c28086e311660b3c3f182771002065c0ba80ae859f0e943d1416380ca058c19b417382e61f543e081790f79058e208840b00ca058c2a988210c1220aa0b1c28b0a120bb4032848109e604e42b5836d072a040c126838d09b2006c01580d5059e21c43b880ad0b521e6c2c9850702c610245f0817911250b3e304843110f5093e167824e8a130c1403288530c122172283c7f30c121ff2279c8cb0c12229218dc78906361e42267c18907350d9e1e383c505820d9c123448180ca12042f885f31131120646385fd114111560ab877c8727066439e4305860a01921c1c10b10d217f442e434d8a4e0772182c305118e185445043058c16183444c41cd874a1dca0cfc3a50901042e08586150bfe22920b1c02d0036067c0cd409b82c6026c44c41638c2a184c461410b9196180444c41038706058c0818065005a006c085839310ca171c1a6834f039a064c0cd85570fea170422a885c839b058c1c988650206171c1a782690fd9042e1c9838302c6040c032802d00360c1408585c7069a0d3c267819b0aae07342e044cf8206171c1a7806504d21ffc30887fc82170c140328163021512462af8490860b0c14032845d114110261d284088903154424544098aa21242182c383020601942e383050bfe0d341a7802d0036153c22b819b04d21ff2182c3830206171c1a6834f005a006c2a78457033617042c788031066102445b84cb0609115e1d2848a8813153c08185c10b1e232a1c1c163020601943c983830f521e6c30686010f561eb41f8c54f0b1e17021c9c10300ca16a464a438382c61e4c03286110f490d962fc88c286c71fcc30787fe864b0da4284430582f230ba175c4c90fed0a9608c83951d720d9c3dc426986c632520b1c1631d0e058c08182eb04e2024415287e704760f1c1d282690d5a1402152c66d054a07f44cd8c4485d7058c1cb42ab9156133c463429f874a00b400d839b09160a7c0c94163820632540b182ab04ee227c3d242ab97521e240fe8c4e82c70d0c1a38c4f020632540328ba903fa16a4400410382c6040c032839715ea2be436a8239066d09ce1b4824305620e620e9c55907e1040e081806515f22bd436a82390215040e0e9827302061fb41928c768207058c10b810305d60f1c0c784de82070bac13981d30206130c03283a509ba215c42e82570a1a0aac403816f09021c0c3848721172a2162175c1030376058c016801b10d6074c03288650b5a31da155c0651d6a13cc085427382c631a20b9c2ab02e605d44124239878e0e9427184df042a05ea081c065020609cc11c837b05da0ba41b283050fc508e6032810b04721f6c3e3860b0fc509ce081827302c631a457a8af900ca0f1c00d802b0daa31dc1c183650a1a325c27f858f0d7a358c17587c71036212c17783930ed10bae00d802b05d20bac3e087c90ec20e4e06a879886cb1f6c174885c83a7058c634838900c9040e13981d302050c960f68c4e83a701940b18c6915ea2be436a8c77070620e40e9831790ba2184307885283a731dc0b18c6900ca0f1c1e2802b0e260e4c280836b06ce325c08b850d17b22102081c27302c631a403283c70cf2138c26f810b062e0af40e98102862f058c1cc41038fae00841b4836d06d61efc3f28507011e13d40814273874a1e8c25182b104e61f8c03287db0cf20c1630187de84e712540b18c6915ea2be403286d5060a31dc1c18272860b0e942b784a30daa0ac43454273874a19a442c4269878e0e9438c41d38312074a11cc2f10cf107762b6858f0495073e218879a82f7154424741638c0e058c57a83c702f6138426f821103ba07a457c8af518ee325c62780af175209cc27781cf06c907761e3860702c62bd40bd84e1042207a41d284a1073a008463b8c97189e02bc5d4803b10c60d943d08c910c9a18cc08f8cdb15322f320bdc3c700ca09a4271823915f2181c1d18ea50c2e0194134823902f600b400d8912833f1fd40c9417b878e01940b1826909c616541d284a10c0e0f14015819f03ba05ec182826d108e31dc64b831717b213bc3d68833022e20541ba8882860b22ec2fb88be84db13b464b41dd80ca058c134819f078e138c2ca83a50942230c45c88cb108217ec42e81dd04e220420eec1dd09ea314a134c3a50b8613742a88277021508ee64b8c4f04662f320b1c60700ca0f1c20481630476231430b8819021508ee0b1840915ea32243038c77078e399403283c5074a008401584e11b12137c0f48ec1015e168c5d4827306ca1934322864b0d5e1944677826d08ae324411d84a3057a1afc182832517b22a6408b807f179908ee0f48065078e1bc428084ff0d7e09a428883050c1e21820b1c4090c0e31dc1e38065074a0ac42518501047613fc1118bcd189e15fc30b84e11b1207a40578ba902c60d946b98b568aff0f1c27182690215))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c3d4875f01d21e3a123c39b0f2a02ba0bccc210736110a0b9c30f008601640b985ed0c3e0e3c0bc8343065e0cfc123866d0e2621f443d87ef103a20dc2668df10b161be2123c02311022334400883107d620f42c387e3039f05bc0ea4179804605d63d581cf0f2d05ce1b6802300ca0cdc09c853f02ea185a021c0230086035e1e3827709c5010e02c836d0046010c1e382e903aa138c10a8390808701641b68023078e006c01584df09c61e9c02180d501ae0a7c690404388e636c45bf83eb0086048c3cb4147803600ac06a81471a59026e2b583c7078a0a0c2aa824b0b420cac04d82e680b3008c1e28481078e188c2b580590afa08e422b817305060cac1234173804612041c7856b078e0f14016801b02e6233c0ea82b90336092c19685a082e700b400d8199015e05cc1a18794828f006c0158d0e80b3008c24086230822008c240862300b2048c04dc2ed005a006c015828901aa15542f58eb508ae0d9c1c8827904ee1f6202cc0230902188c17683c7005a006c01580d105ce01641b5839104f209dc271819f033605cc19182eb171d01663c1875f02a61e6a011c02d00360b1c02c810b02f20a0c2ad81dd08820b841a087fb028e065c13b809b07220f141d182bf06d6008c3c58412813701640bc855b0506077422087fb058e026c085801b005a051c0cb827706820b8427a85ed019a12342c283910a260d5c3c387a50f422f4c3d6414782f201642ad828303ba110404d82c7028d05e604d82c7021600b400d8179028e0664057817304ee0d320a3c3a500360e8c13c82e903aa1fc40ec8147058a16d41c8417980b211041b0817903ba0ab415c838d049a07620bcc36103760b1c04d810b005a006c29c85bb06c607540cd81e906ca05e463d8b4f02622e920bcc2c70136042c02c85ed070221843c981790156048a1b2c1e9169631ac0988b9e86c70164220809104ea30a439b831286c30b1c085802d003606641b0809106462c6c5d78b771746224c42b815511150d86085802d003606640578173069b1d043ca42a9821600b400d8199015e05cc12687410e5103a6056858680f7096403d409b80b201941b2856d0b1e0e0c04d82c7005a006c085874506c6066c070827901d1042e1d2818c81d31da4057405989f60d3402c810b00c90166154856b058e0e941d185b5071a093415c82ad078a006c202841109ea190c0ec844d028e15dc02c87db0fca03a438c42a98b2a153c16385470a0617b422b840b080a104415488a510d2055c3c042a98c8613d42b286f30dba20ec4388893110a22541b0858d07be152427682a90ea2174a36ec3c5089a1c6421e86dd02ae1db238ccca909da21640ab87768de7159444c8841115621ec3bc8889117209f42c6854908c2037c21e87e08dab142c64045779132214c12f87d08a07171c163c2c7069a140c03282c70ada026c2bb86f30daa1c82281c2c70b1e15b41c183a5074618742dc85bd0d8e1b5c680838d0036093415681d915d20c4c26e8aab00b21f0c3e383110f810b1e00d87910b661b1c16386210ede0ab41c6824d0816104446782890ee62aac02c85030f8d0b1e3c884410b7a1c643c68441078a15c41638d15161610fc2fb8091142d1e6613c81d88f2301941b2879100c9165614285950edd1e363c486d68ed305bc3b487fb02e51e1e3d2878704ae1e323c8c4fb02151e26156838d049a0e423b9c557074a00b400d848b091e16f426e8d9a8edf15ac2a7824a863b0d147434313862620d418e881686c70d8c3fe4769874a339a3a0c34f04390d261a488aa869b153c30d834c8e5b0f142ed844c8e57231c432825f0fc51ca63c3879304be1e9238cc2c1056e1b5a0c9c1cd005a006c0c945c38e3223322bbc2ad056e15da221c173015d0d961b288d10b86232a220c09b0c52019221fc441114a10fc3dd444188821edc21e87b288831104221888487070e941d183828e430f1c74384e10b8d1c6646184cd0ffd064e0c9839a8abf157c1d2818f091d0c062ae83008e2710c41f5889d0dce2082379c55703b915de1c6824d07310e0e141855b0a6d0c7618e87ea846315ac11843178b1e153c6b8409b81360c5a085c3830216214a0bcc857103615dc0b7817904421fb236ec84f087a21a2074c0e90fc91b2e00d802b1a9917de15a82c107210d961b285fd0bee22721b2c36511311b262ac81dc8b8717dc30788a489eb0e9432184a089e313c42e188ca89e313c427a88b881d303a422087ae8d8f0b1415c86d681d310ec21e80e90f951afe5668b6a8d6f2204264887a8923063c24846ad802a1eaa2f5c3c709be37ec27145158a2a287426184e917ae17aa298c1a50a61161e2a08576853f0d0c1e384e3053d0c7e463882b063e2172244c58709111aa6345817710561324418468b8fc613243ed4643878e006c0138021005606d428c84fe82c7058c2f68643099a20ac0d388c28c871fa40d387fe802b00b400d80210056005426487a489230e9424846258fda0c7c3f445878b0e190a183c56b0ada18920c5c18b0abe0c1a33cc2b31d3515de1698e891be110062bb87e881d30e8c07484008cdb0e9429c853b0a86122c4574305860a058c432448182c612044694669878e0e940bd8551031221ba175c2ab10020bac3fe42ab8556132e26684cb1165185e29085e48c0f231c1e384e30ffa) (ReplayFast.packedGroup 6 0x1b5c0c7804b002a325457a810315f21b5c1e380cf09bd012e24a84c3009602b4461817b0ffa1244267882b002a040c2f68df10e661a6439c8681074a042c1cd8cf702de21ec0d380f510a20a4c187831f049a02ac69b8778815b012c261817b015a042c1cd81cd02de062440085af02c502b602584c3021605ec00a81030bda02b4126862b04e209dc3ff87bd0fce0b740d2871c815b012c05684c309220054081862b028e0d0c067818f881a05d20a3c0150206188c315836d098612441d28d21019e33dc07dc1470299033e00d802b019e0c040ba404b802a040c016801b031e012c175820101f6188c315824d06da08143d38198840b0934261822084030bac00a81030c4618ac1b6884c81f70bac00a810305ca31a2025c0150402012c57a8af9049a05ec46187fd04d609dc13a881108821f6c2c786c9070621ec1a48578809708040c784c302f6005408185ed118622ac3fe84610a7a03ec3ed8af500961ce4382848302de0d243fd855b03ba110207dc53d002a040c2f68879105637c439c870501f6120a100c4c3002a081428584ed09de31a4016801b048e09ac13b8275101a205410087bf0b1e0e0c1c98804848f05ec40187e70ada163c137838302f108162618495002a040c1e3820d019a325c32185d90a021774364861d07060814137826b02f108160f983a3035619e467a845e83e700541548c68834709ac634418f802a040c1d283a3031e068c0f98205041b00541e38e6515fd07ce00a8103074a0e8c28581f3071e0804102caf50b69080600a8d51020507ce00a8103074a0e8c56a84f30b69068e0bd87fd069e1e920c7c01502060bac31583430d5905ee0f4817b031e068c15581ca839f005413441cb802a32520d1c17b03d2063c0cdc01502060e941d18af915ea32542da8c77041a2ea20c7c3c709c1062e1e384e282f705ec08581e9002a040c2f6818f031632541cd85c302de18ac3038279099a31a44188205034d063e0bd81e9032505ee0f4801502060f1c2718af502ef2be436b4173802a040c2de8ae115c61b5a0b8c57d0495043e1758c94819b005457a407b89e2204427885931029019600a8c9080b300546444043802a040c2ec8642804701643be40158086008c00a8305059e18ac2058405019a03a4087843100ca008c00a83050bda219446388b3117a01ec409410f80ca008c00a83050bda21d443d884b10ee01ec40440e984de34ba066c3a5002a008c1828627074618ac2be8d0100ca17b4449889910a6228444a8871110a20ec2a184c90ace11841ef827d0b160c546e94051874a0e8c1ad83591196340442040438086008c00a83050c5615f43138219060e033402885d904960e3454f83eb02e503360118015060a08643f187d108621f22028c043002a008c1828219078e019426f802d003601440668bf716fe1c9c0ba87b5015d033643f83c700ca008c26f8bb507d603a2028c01500460c14313862b0afa0c1c021870d0496176c1d283a31a020b9c066810e80870e9400a8023060a189c1d1862b0afa34042088219078e019426f8307005a006c01580d10512092c2c285db0bb2010c0b787b502ee043c0288bb3176a2ebc5db85af09521d745364051807a36c4039864d0c8a1abc2a4806700460f1c03284df073a01445878cad194e2c340b881ca80a30e9425080230d1601442a48067002a0e741f385af0c721cac46388bd15d631b426281ca821f008c1e3806509be31fc63e8c7b174a320420b8067007a043c03941778046005418282191102212c41b86b5062a2e92021c023002a0c14015801b01aa18ac1e3806509be3ad4359830f02ee093402188750d6a39ba021c06500460bac00a85850086008c00a83050bda15142d887490c6e10c4429877110760b5c1c54177878e019401184df01c21fbc40084310fe505ce43d825f109503d63ed85311171033600a8023091101960118015060a01940bd862a80cb01940118015016b18ac18240ad878e138c0c940658822008c00a83050afa115c0328473078e006c0158eb309c619a411c818f01aa048c015801b01aa00543cb80ad0e5236c45bd40658046005410c83048087219422a88a0802b010c01183c7002a033403284df01ea006c016819b016a05e2032c04307ca1ad41d2855d00ca0424247406580860e9467b40158086103401183a5003600ac00a855d0602033c36580650bd633da032c3c7074a0cf414e8200802b0f1c01184df002a010c1f286b51769005600a806481eb09dc1a1821c80cb010c011806508162332032c5730086008c19b840d0efa0b7c2bd802300861ce40328831019a1eaa032c71f004615cc0218403111a10343be82df066e0194311836d0ada231c14585410f5605dc3f181a3029a0d0c05583ef0f12161c07a8173049605bc0e088b30bb614520d1c023078e138c0bc4177804615cc19b80650c460db413c82e907220c3c0e787c482e705dc2c340ad8ebe02b43c7414d8686048a074c6b710e901663bc84c90ee9010e02c8173048e010c011802d003603a4126827904e209dc39b819305d6065c5868b0f18fe3174057817903e60b8440087fd0f7a1ffc3f387eb05460c6c16e88ad03460d740618731029a1f740778762848f0db4176861f072903a60b9804300b20db43bf83971a420e442f6814705c20ba4091824702de)) (q (ReplayFast.packedGroup 6 0x6761d086650d9a13aa0cdc0a301a9065e25c8d2883270e040f68d22831f0a6c706418b884e033a0c0c215177505ee21384c1019d05c60b88c75070a31920bcc5670ad20eb20bbce671a2905d625b86a282e710641fd4171870235120b1c257140105367328ce5019d052e35882d8828f01ac7094015802a0602087c0150e69042e00a81ac818b00540624105802a2f7a081c0151b6903ee00a814a81eb00542c840e9802a2cca06bc01519bd033e00a83ce819b005465d402f802a00ba05cc4290412172a05ac59f0615003600683c2815b12cc20e82f9020a0eaa04dc5dd118901ee6ee813c80cb09fc140862c80b30d2c7604051835e207a025c04b1382273412b89d28097012c4df82591389012e12a825f139d010e46c815502a2236a016c05307aa356c0018dba80570d1410e4027802a06cc0db802e804700546898b290bcd00860a4813c803711246894015803614e400a80230986115c01584f50c86008445588b704da229a010c02b004e012c00a81030c4200b432184f50046325c010807b0a16068a013c01b0a72012c01184c308ae102c013402b803614e402580230986115c00a81030c3e186c10c80278036009c45985491101009e00d85450085008e00d8539009615ac00a81030046009c2058411080a00ac396824b05062bec11c8058805700540118027078e00ac64940438a8621d2013c04b0ad6005408183c50c3610142268aef0dae324a011c04b002a040c01380230c36190a011c027003614e4025856b002a0f1c01184df15f6010c1254027809615ac00a8103078e009c64d8afd0dae00ae01184de804f009c025801502061884016861b074a128403d826b080a10fc1ba808d04921b1c64a4027804600541e380ac8047012c013801b0a72115c11c8023002a040c20585810bd60162013c04b002a040c31080268043006c0258549081621ea00dc04b002a040c010801b0c361884434885d09ea190c13688588037012c00a8103078e006c015802300a2187c205809b01aa05d40a6806480a30084432804b0816212c218885280471044025402186f6008416a82d7059a0144025802308221d82011c04b002a0f1c2088669004602b626f8c9480a3012c01684110ec221e43b24021802a2bd4010837b005a0054081804b0ad60e941d186d70b6a101474a804b002a040c30d83c5089a190c27a837b15ee32245798c95192e324403d826b18d207cc2858050805b009c0258015020615ac1e383a50746138405685b500960054081861b0c8613d4013802d003602d40cb80e900f6325a05ac04b002a165475a831318ed02b600a801b15f61f4c05c81cf0fed009e025854f0b2a15ac00a810308ae16cc0b984dd07060c4a010c02700410146141804b0ad615541258585117201444448499092e0fd46f140278506012c2b58555049616141bd801502060e941d1840b080a189c39680431a021284013856919122bcc64b8c9107ea0fe422c88951076126424b819c80cb138c0cf810e804f2214446843110d900861bd804b002a040c1d283a3015a102c208857d0042189c680805906a6012c00a81030afa08e422b80270822102c0f4802b00360354016821b033202d40328022816b00540c58baa804f012c11c8015078e09d41358091004e140411d880c80cb00540788bea80b305d4015801b01aa048a013c015005a006c0cc8c950d5202ba010c04b0ad6005408183a50036009c010802b09ea146425082b90bb205c2025c04b00ca02d2025c06500b2012c0b980cd10b2033c1418285104e0c4441f40cf8096033444a8059002a040c2dc83c50dae07742b88d15117e221c21e8af0819b016400a80cf0205019602c80150206019406680cf8ade033a066c0150206019430e805901ae09c403d80cd041a1b5a06bc0150206019402c85bd0bee033e06686d680cb01941e38059002a040c26f84e306da15b406b83a515ea03d416784a10bb2092c0678175053e348407d40f580b2019407a83c709c60db406b804b074a0e8c45e882702160c3c18c8d210f4220fc68080cf01f5042e02588bb002a040c2f6805901ea209c6f887330d320b4c45e853b112a0f1c26f8431052221dc055830081eb0b841e384e3067a17aa032c0150c46040a02cc059002a040c1d280f50326072c0328af902f20bac25084f50bb20e0a07ac04b074a1e8c44a8065021633dc45e843110ed019602580590ff222e40e5819b0995016602c80151751016602c81e900ca02b600a8b5680cb012c00a8103078a013c68b86450d9a3a7c1df83b307a20fcc0328d61192d012e00a804b192a03d41e384e3015a0f1c07a855f09bd03d60568283002a040c0bb80f4815b03d40568495002a040c1e385b90b7a033436b81dd1cca2bfc6a8807b04e217da056c0ad02c603d40a3817b002a2ea46448af915ea0f1c26f810300360e8c0158b571a2e18ac31186490c96035c1a1836d0c7e33bc6348d2119a603545e283e508063a946b5872d1921062e00a8c8b037604c45ac4163828e02ac025817b002a040c2f687ff0fd220042a0818b1be21b9c39c8733061e189420087050d3221440b7816308fa1fda0b1cbd71249051e07a80ad002a040c1e3814709c605343154147815a03d400a81030b7a048a07ac04b0395033e1e385590aba137a056c04b002a040c64a8af515f2) (q (ReplayFast.packedGroup 6 0x2145a981a7834e2a3c5ab41a782b616ac6f78b3e82b7069c16881fa807300e46c041218426073c090821302b619143288def189d04860298213191a2d4c62682330241084e03c80811a12191432882290426014c10f422984261d2c635421f8622331a109c21300a608a2109c2131a1219143288cc700a63282109cd090c8a194439280db19c22cf2090c3db02421cfa0fdc0531951073e0298c96834f014c5b641a3878234346a7417d8d4208ac28587150d2618cc66882630e0e11cc3aa400384562e4400181f4806b070401a863f0cee05f455a412983de00c41eb84171b2e36640078d7c81b303c41c48c2280d301a41ec8c2d0759014e0948053191101c613f8ce280a704a4038805306c619140ad405380e203640948053006212e43358d6680a72d5422c805282b71d645ab412980f204a4049405380a60f541d08069026a105c6df81a305ad03661c5807101b204a41ca815b0eb22d620adc7590e1e01da094c74b00e10366038874b01b20f54094807101b2324402980711b7e0cbc32981fd0c8e1d6459d41299926056c5ac40d9990e0b445a940d18d8201fe5728b9880e32ea403c809300fe01c40bb8103043e208c126838d01a209ac2ee85e101b22ee409483a3023e09dc106840b0822154c0694129806e09341c684b900f2084c17d8e3108e60bcc1d480cf0d8210541b3828481b301e418c40d1897212141c1823880ff01fc1c5400d83f6003203fc07101a22ebc1b1807f0dde0f0a068c07116362ed45d7821f0852028c01b804901b20d8c1c7807f0c761b04076805f19d60ea41d381bb177202bc23983e51d0a117402281cf1a3e03442a986bd054a092a038c07901262ecc58d83090cae1bec1ec807102520e941c2826b08b2069a1c2c1091b1108e625c8e651d4a3622038c07901260e9425c8071019e105458d8e65049a0e3411c826b0b9a2ecc1ec8135070a0c22135c4b907da13fc1358ce306b238c21e1cb83176a15845dc43ad873e32f21d2cbb316360f641848653082e2ed41cf8a9a8747338c5c98e30873b168c16c43938b52143c524438588b21112139c56305b108e61088272843f0e4c5f58239070a00cc1c9821f00e60e563228363191108e61c98ba8843f0e4c5f583930472324410f8384872701e41c9874b01250e4e5bf8ded07090e3e2bf83630c7508e65d9823907090e2e03c8092870b2d5c58d8159870a2d7c0ac8b40870b2c6c3a58b4a870714b42c78bca84032314100802286eb12e427f86f1178502d657680b5019d0d9e1ea83a100d21994253866a86cb149429743639c8e0f24335407f8bba01fa1b0c07104e6043a1aec11f06b712e4671834f09bd0d662ab8469091d010e02188d5122a055c48d434d8d1e098a1a4c28d0d36175a03fc4d918560f24369807f08a1036626080d8866f33c403b432f826a0b5a139c42b085a3a9470f427184e209ca196c3c91559029e21580a6817714ac05d432b89522b12020c3eb00810c8e07a85c0864322d45a04129826a04a45c041cf8232073a18fc42507f908b621480ce845308b41148c5e8637034c5be431981022c6a0fdc2f903f60f8218ac8a907510c4e5c18b7f018b0114062431198e608cc620422585860892183c5230ecd0c062ce830081332b9c26d8098860b051c367400d83f60032180c59f019d0bae21489fc85cf2b943228eb080ff196403f41a38346194a172c7c514750b7e1e483fd1a610b761fa851c85a70b4c54940878cb2021a16bc8b100ed0b561038cb085a718ac1b6862285a30f640adc03102b50b3e5028255141d0b1e20b84591ca5074608581d0858b00c437b4247848e272c52141f9845607bc0028d1c822307e408842bf807a1bda155cbfd0bc6166406742a9943e17ec50741f794b607dc15486130c022982154c1f714b6292c2fc8a4684d32bb4134417b883605ea0d6c06d03590a4e2a082928493182412442478c16091a11dc56d04750a8e1748798849f0c84127401180ce004214fc54d05a106ce24381b280830104331429b808a12aa14bc56918350a4e079879e8523159c20441858ae60612144c5230a5a1712142cbaf0102322205cc13f01710a0e51f8a1b04b627aa13fc4251145083e174820e84df1824137427d93de17cc30289fa841b09f410689b30c26260a106c615041909f64d0899f0c22260213cc5530b06065213aca5714aa17d451f426f8c1e1854526426d84da260c49a825512c109b6136825904ae24b2136c92904be255a134c737197e124a125c753049629643088a428497182c30486031481092630a85fd14a1091e2f886091489026604c896912de0c544b541a193de06844f6423b8ab234120fbca5b19f6294c2fd8a3e828b1c2c0a281f70a12180c527423981e201246e14221883a27e20adc04902b5083e10a8296841b183c4c2417b88ba169421b414d82f60532104c38908ba05720f0c389031f117451f40c580e2028c01740bf88b2078205dc16b008a01bc00f8d190332031405d80bf031d08161c4892c83bf00dc0ef83a884030af440f86f083e707f40eec2071671073e1078db2800b191c3428004839b080c0f78c4a839712e427f417580da107c0ba40d98bc203620dbc41d1a9d005e00b8e82831712f40c541b389762b7a013c0270a3106b620d8174834f173466541a383d21a7a0cfc3791711) (ReplayFast.packedGroup 6 0xa2408b809d008201dc0308d0b01fa084c099800f043604644a584c90c9a02bc01d8a9681930a2458d8067000a003c5a48b4d167231942568a6d168d02765a08b1b00820a24007809d043a03245a68b2d18fe0be40018b7104d2047c4a040c9813a2c6c020826b00ea1934322863319862d3c0068b2a813b03f4595830f000a0ffc58d8117008201bc144800f08b204b4093821b01b619bc16382010c9a191432583cb0b4615143198cc30cea02540058281013a03fc22d815d05ea0bfc1bd835306aa0a6406481d102c237d40f18a770b6212d4122416184b209544ef40db8512003c58d8067169a2cc425680db02c21912093cb2b1636045c0308289001e011414e8127169a0594322826b1d610596144800f169a12b458d806702c309045a3412788b219bc322864b198619d455e411796ae2c9458d8041000a32c43258cef14122d92080c005001e1afc14240fd800a2d92071c1f102f901861f28b1b0082001410f404d8a1e0642020c289001e01040ee8b4280830a2400781fd03de2d32002cb1b051204cc0f980048013045c00e8142800b2d5c1448b4b0012001404380eb03ea0e7c05584e90266019c21d87850c9a1914324864f0c66330c3628a6f14e629d47348ceb0c6215240578475044e0f9c5b785dd15762cac5a0841d095a003436f8b4f07c20a7417f80810dfa1a5c398874f052a15d42e88a3d080a16046f081da801300245ab8087000a2c9409987850c9633bc32486610c8a330c113804116de2aec595400985122d2a002c28916962db409980050e2e193c727400594e629bc099850b095210ec26984d10a8603f459580770c9a1914325871b0c66330c5a081f9000a22d470e870705fe0bf41c483870012002c0b381650392018433d87090e461f7424e842307ee049c02680e281fb04cc28584a909a6021c080830f01fa3a9c59282d50c9a18cc5a081f9000a22d470e8707070e0df46ae81650cfa0722080c133169e0e0403b864d0d262db45348b4080c307e41be8387045612cc0f7826709f20edc030864d0c8a18cc661817f0e0e215400587510202049c32f4133801e2daa049c4bd019d01462d682030459003e5a082a5050e084400781610125003e58d82a5050e08440288b57169607a4036866f001e19145b382130c622d842d1847302660902007c66f0c9a18cc3228707001e09ec5b24161963601bc0c582a5050e08440288b4b042a07a4337864d0d5e0ae4595830b023e05845ab8b511cd20be40c9843112e90ae609f83b50e6e0baa152c2a5050f0a1c05742a596360a245a582a5057205865ab81ef0cde1934319870702c2387417a8db110fe11cc0438b250c5e1bac595844b169d0a9614482a485730a240288b4b00da0ae458e8b6703de19bc10986450b462d5c5b08db1048211cc27242b996ae0a245a5839f16ca09ec322866f16350a960288b6c851302440434287810e2c6c048805116960c845b64283872e047c4c0422d88ba080619b843680a3014458d40a980de0802028cb4b010e2d5c037833519c607a4739864b19de12e426f85a300a20c74141822d01520b6422e8caa85070d745b781cb871211744c0405196ae021c037833519c607a473483e50972137c2d181f50bbe16f42dc82870bba05340e581b5042e014405d8282850f39cc3258cef050b0b645b2428390fe2c9213bc0f50d0d02a6721864b19de0b6415f80a9082a033e03780ce800b07bc1158005069909ae01e803116ad098e1cf86490d8a1914018806707a610bc1d3424d806e17241d98cd3074e0ea40d28b068473153c2e0423391d608cc476860f0c2a23bc27d88e8846723c430488ec8453128c28241df83be2b24671421f858e2d92109c07719e20b62104c06f059204f465c810b0a0a177405041f588f62a1457a81f50c92390a0fac2b9055a09340ec82b7057618fc362850708e629c45818cdd1c2e02bc1438a9e83bf39b408241ad86de0c341b8808e834f27dc4f985ef13e905665e2828313ba09744f4403f807e07040788e03006504d602781de824315641914051835e04843d180510a66338c10a8289054619e467a88cf1552117a090c4b91c62062426f411187c635aa073c8b5015d036e01d8eb0805b00b407340b1805a0f72054c02d1641021e0168b22810b07d46ea81108107149400b82a1015102061f383e90e45014e09f8302806700cc0294079805a2dda034cb4b18d2166c5f3405381e202c2024c4270b2e033a016c02d00a601e411983db005a012421d8e710106194c32a863f0da22ebc1ed802d16362a0c0348ba8809301240168bb280d31b0c1d0803707523a7c740857f035a0e9c23080ef052d012603c84b3010201a40244081826a105c03c802d010e2c6203cc02d1731014e0298bb680932ea4016c04902b200c401680730c8a19446b78c4e809302140908159009200b41ed80790102069c6004085810a036c1048158824305640168a8f19c1036e0908beb005a048406d8079024202045f3415982b22d5a104c02d07b60c0c0928682805b014c01641fb8eb2073e3b58208805b32845b68085039e1d64322802d181610a472341cf96da00c46dd80851c86191472384291829069e01e8db8810f08cc04383aa81b7036c5f1415b87123262042c08505a2316c042815b1ade375c3294085810a069c5ae408582b6)))) (q (q (ReplayFast.packedGroup 6 0x13c0b9850f03ea39cc6c38131184e073c7348c230c9a191432481c3037e095c00884730a9203741f386330d9a18fc3628ac1045e373474f819d18fe1bb41dc85690e761a9c0f283570256307c5f2801f02d22ffa144c059000909264ee89df0c12278a024c2490bda0124138836d06d6023c00280590bda14fc2a985511b8e2f1411589f713ea17cc4f5422b800a016428680af192e2edc6c38ca08093092400285ed0456012413581430816007400980590a1a104464b8bb70aa6035443f8bf88457092400285ed045609ac1bb8143081600740098059082210142a980d5047e047413642498bda0a1c01180938456012612480928047008c02485e4850f0bb40c841cf839e390a13ec4b9029a13fc2348ce2834309f40d04273808a03f2132c51f0a521702126c4350551036622e80d8848f0ad41608190845708ac049860d0c02298a115c093149617cc524421b868e064a104cbc5018d07f670b8c8883e3369422d41ef920a241c12f88ea83cf07ac13881e7011d078e5fd8bb91c2e328a038c0710209051e20e804f00d600dc1cf81470d4a18f436786c500be15fc7228e9f074e12c41d441dd837603b456b41ad855a0adc0c84173835a05cc66781ad040205ce10381fd02e506b65da8b9903e2049a020c041035906f60d58164837306240b041af835e0bc40b24169818a299c0b48dc481c723dc47a825f11cd01b6256806d07a6038a0dbc2b1055e07720d2c50b045607c4132419d9b0e09320c2c4dd06c1036e15e80da82b7056c0c241998daa091a0bcc61b07e100260048634827f015c0dc41138266044a08ac3d3033902ee0c288a9022a04fa059c199053a05fa04fc46b091501a620584110d65016610d812700b201a40b3804f030a019c01b839f0eb21914324864b00221ad46d886cd0db618fc67783e707d2334c2bf82db01de02ec1e8845904820b640bc8e9f08c6131c2c486ab034a2bac05986d90d4e173c3168421013d02ee0c287590c9218fc2bf8cd31b621ad41f281f301da06ec23987590c9633bc32486c50c9a1abc05d82011d0a0a2c14e82471b1a16bc193832905ea055c11681b703c5016602c8068836b1d643258cef0c8a019c139824080b3059c02c8091024d01660c281271b62013c0c281bd024e390c32286cd00b217241d783b307a212540f98df703dd01660de812708e611ec0c286b507ca390c324863f0afe03b411883f3082615f410b84df0b7a0c5c2d180cf09ee07a42c082db0c8a1b341f4804f0986019c01b839f016618b404a821300b207cc0f781b50411016623984c308f60efc24c849508c21b840b786b3003211c46428059124106f60de81bb050e049a0dec127037a0a1e0488166842f0f246aa8d9e837b059c12281270436061435a83e71c86192431f857f05b6192c67786751b6215242398645009e060c2618067006e0e7c0bd80ef08ba08bc1238181042e02cc057862d037a11dc37e851d0cba196c1bf812b02b908be3ac864b19de05ec32286cd009e08bc69f8e9f075e118414b408381062f0210dc1671c2e049a05dc185015e33ac100409b843634a404d85dd03a202ec5e5419b8246047c022819a841308a422940878e8633cc0264061810e0182020c041060100ae043802a801f08240074283810e0a0a067c0cf001d06b60d6800e815302a400742858572003a13bc04104ed062e020818a80a7014c007404980820122042c085001d01a60438068850319fc007427b80820c8a13ac087105102d602080b484df1b94007426b80820aaa05cc0b9001d067e0cf800e817702ec0074171810e05c20a6c0410299008e020802280f701ec0074115810e0452097c087025d0056020801484d30ed400741eb810e07aa087c041021d009e0208026827b04f40074267810e3362125c0410a2104e60438138821701040854105820a003a123c08718c909160438c748487021c44f423f889e003a11ecabb001d08b6317800e803f007c00742299bba003a09dc13b001d087e3ad800e81d703ac00741438286003a07dc04101f508760438eae81eb010407a40e9808203a210dc5df001d085e0438ada811f023c007408b8116003a02bc057001d015602a800e8423021c5d04201810e31c20ffc08718dd07ce0438c6c83df021c63941e3810e3002066c0410199077e0438be683bb021c12141d9810e300a0eac23f001d074611e800e8393021c1c84193810e0e5a0c8c087073106160438c6882ff021c10e417d810e085a0b9c0871881059e0438c6a82cb021c0ec4161810e075209fc087184900be020802e826704fc00740898112003a046c08d001d049e0438b9e82430104090411b810e2f1463840db86d20db406d8324822f021c158882e8223003c04381de8203338c25c834509bd03fe4ee89e30c0a278207ec087043503860c28b9703fe26ca06dc4bf04510086010800e81930acc6e84009801e10a409f837300122cba04ec24b04de02743068605148d02761378a490c26297a049c24704e9024608d8758810f02440074079801e10b40494077977236c464c406f9cae3032030c21b01c2249a020c06f001d00ee0188110805b1b3455b81731d25003e03c8867005900160438061000a0a240078b1b0082045c04e803b1692032422c8d0b0232086c4a3403b80762c6c02080770c9633bc080403b9636) (q (ReplayFast.packedGroup 6 0x142f6800100b2064c0f04001804600040f4801b000a004c01880750c9633bc33a801106720d3c1a5801d061e168c22e821302f61e7421c8041071207ec344896b12e20d7c012829e8083076408981fe80470014009822700b1004e0088001069e007400981270712143c4c140138022006c000834f003a072c1084001803600442f680010ab609ea000c00503ea004c0238195037638f400e85ed0022006c13280f5024208e40fb8023033e33fc020804301da0bbc00082290c821a4c02c83890099010e6a4804906a2010c0998c188093034c08e842901f501060ca8e3d035206ac568826f01a601041a840478036004404e818c803b006c04e85ed002209941b2801306820d140fa801d04ee38f40ca80f7011d00760fa8011068a0d0400d809d0bda09941b2801304ea0ba413b81948037004400d83410026085400e820f1c7a021a00ec01b0bda045c0d68247002600441a082150b6e135c752801d049606140f382a300c5007603880a88037006c0098215002217b40fa8047009200742b587f50aa620e40c2827f00c606dc064808e803b00740fb4049808e0f24009821509c1011e00982150036007400885bf0bda043c13c81f6803b07d400885ed0ada18d45978023006a0eec13f810e8037004c10a85ed020a12e467181f51cce09fc054401380220014009801d00360d3c0b080bd127624d42ff892c8037004c05c80e10035007605c8013003612e427f801106b2040200dc011051200140b08bc5016e006c1a7820480370044002816105122f1405b8173018d004e1448005002217b400980fd02c22f14030821b0035004e05c8289002617b400888c1011a075408181d10ada07d40028161017a007410d834f023a05646e282330712054c4e0401d926224d430a860f125a04e449b4013802607d405c80110bda02ec0828049003a015402b804717860abc07f834f0195011e25c85010b7e04142b681f5084a043422381d308d22a340808161008d034e19d821f023903064a1894d0c22252a05dc005002205845e280dd016f0d1c0304013802602dc00885a308ba02ec0578201024e082c26a40b7802217b4009836503ea027411d858f0b82156c069853902f202ac18780dd041a0d3c08c8173016e03040eb82cb0712282c37f8a10818300442f6836503ea027411d817900ae0b0c15e808f0282052205bc0c1025e02dc08540d3802217b41a3836d04ce034a06ec26d069e05cc06cc0d901ba0b3a009c1f50172001400885ed020a12e42808049003a004c02a805700b2046c1ac835a82371dec07fc56d0592075c1b6826c81c300442df81f504fa032a06ec25f02c503664ef89d904b2276a06ac24d142a28943088a228197338c1ac8374817302e400240bd978a016205cc16100b208ac5e2845d13d5021e2f68086813b00442f68306810f09d40a7808e808f0d3c136401b82e60822008c01100360ba42f680350321006e00d8047013a2ed2023c00500b20e241c9401b800a016400881bb010e1d64324863f19a6011c00d8ca50666315a00dc047002217b400d80bd0289011e00881bb019600143ac86490c7e1934349805903f604941c4804d008e3442026c0b9011d006e2f680110fea0bc42b580050eb21934349805903f604940dd838903ea006c27381e9042a09840eb82230099032e71281b91c61008e1358143004502f601a8022813b006c00885ed013a1fd4273821502c1021e10380868173088c0b982608037006c2f6811f02e226044c386091305024e0b2804d857a04f200dc285012600442f6801b013900d615e82af02c9006e178858302ca148415e85e68023006c008809c803700442f68193003600140268289006a09a422981a108062f140708343067e047435d84071d2100d62f6836d04ce07ac08b83310512013400d8005032600440118035011e007400980b90196335420180d50179032e280881f09be371c0b980fd178a092205ec11d04a500d602685ed06da008c133808b09fa03ec22380110bda104c05e80350e8d02f602680d70bda064c1448005035a00440b982530686047405e80cb04920fbc0178bc502d60532026c0d9051217b42f48005002201341158bc5034d013600d85ed01b2064c0268271011e17a4008821500c60cfc07040d98bda0134082853500220374718404d81fe01345d98227194d01360b980ff082e03645da80110a1e16a4026836d034e00142f68193061e07045108a5f067a0b92026c5a90a1e00142f68193061e07ac08b824719ae046c3478757009a18640e082e48237346c69c40d9800a00ec1f280ff01b200c40f882270bda064c0b4818f1a16046408d8060831f2a945518bed02562fc20b4cc0f15622abc604812b8eb21924362803b00620f9c6c381b5075103fe100812703e605cc2d4821281bb0874070401b800a004400d845d011a037451880ff14a9037604680dd145e294c07fc25700b1037630185ed04ea0b840468a39145a093c01a8a1a803717b41b580110342006c0678023097205cc07f8035843a094a008c011006a063c1c482888093067c00d808e806b01242f680db050d00460028059009200140fa856b0bda00447188e25020a12e40f484730dc60cb4280827f044602bc5e280350d220e241304011809215ac2f682430a1e327c28784e9176a00142cd845d0712) (ReplayFast.packedGroup 6 0x8c0ab8a2f0066289a011c8fd006623e2010c007000a0164008825f04ba0dec00785810c5603e41c08d51015600840118155004e009446b803901c5009617180330049009e04688e4804b023447040238042001c07c82af070202ac012890905c600cc4804021855e0e0400380ab02ae054401282e3011a275c01989d08023001c00780f9002200840ab8151005900864838155011a238a008c37b001e1604315800701f2001402c83810156006402082e302ae240c019890a801f001c002805906f635440fa800f004606f40138629035e00d40b2816100ae0b0c0d480c5004210ec017801104a2104401e81571436199c4cf403d91ba033408f834f11ed00465168157002100be0b7837d07020e1c055825d04b200bc0ab803d008600fc06688f2808709640b7837d07020e1c05588790312010c1468953019a23e2021c0010d2e1a743a687050bae175428584ed0a36145c23f8a34807b259c06688fe805f00045198a03145621e42768349144d009e0038023037a003c0028059070202ac30d802f007a010c12e8259004e28bc501803310f2289a013c0070156055c0138a0711e600cc06189fe8087001c055803d070201040ab80270086094451b88fb0066030c51440438156287c47b803301862832013c107004d01061c08a53145a00cc1288a3910f2286a01ec03d10f200fc4b08251129500fe12e8259127900f61c0803d04b2254c0198962807b26cc4b6803380021b9a017c37b004606f46a881f50125008e007800500b20dec6a880230c5200641bb8025011a0554019800703ea00bc04580cd0362371201cc1c5004d00ce046891f04be243200cc007000a01641c0837b0031009e1a780328047003c003800500b20e041bd8027003300640aa826d0096041c019834f01b2096c0114033823e08b422c8c7c804f001402c837b0066009c0a8841103dd00ce046800500b21044017c15702aa00ca007c00500b2003c0de837b0c4e0ddc3158d51000e07d4012815502ae022c046802f0067238c12f88de805f371420781b1019a245c2188922804b0094013c02704be00b604689d4804f02344e14025800e07d41bd815103de371402b81b1019a24c412f899e801f0dec313800500b2003c1bc80350096055400cc01904be09644f24019945a09544f5400f800a01641bd8d51000e07d409e800f04a2096c12e8023145a02240b28157035200464b080cd11f5003e00881f506f6354409e8125000a18ac2be8627000e00640b2816100ae0b0c0d48045018a00bc0078225014a176c22485370366001c0b080590702033c04f802515a203a463f8199129500960038161008a03140dd80ab030e00bc04a8059004a009c5d48baf176e2e64189839f083a01b2013c03100ea3644322804f198601ba012cc1304422ed200cc01106f618ac2be86271aa2001c0fa80191046176c03d853702da04fa00cc01106f618ac2be86271aa2001c0fa80190432101410b80cf0a0235da00cc37b000a016406c801103ea354409e8019027603f200cc1f506f6354409e80070142001402c808901b218ac072802500320dec10c829b00d100960038273005d00460fa837b1aa204f400280590c56001c0d7846f011200b40508011004e0b0c022881f094a2f147128023004a0362016c37b0c5615f43138d51000e07d441185db089214dc23680ce804b001c07e804501650046008837b1aa207d4164813d000a016431581af011211bc2be8627000e00840628bc50046036407e8079043238bc053849f0a6d008e128825d13cd00461bd84050c55001e0038c89000e00145d48e1717d5001e00280110046001c02c83810017166c6d88be917de11cc2de809109ce085405e4007800a008c72186490d8a18fc32286cd00ce00dc00381df15422a745fb838706fa00745f7857f009e024407781bf0d4e1c4437683a9074e1c04016847509360eca003c023000a385c0b383811c2e03c472186490cc218fc3268633006e00e41f586b90016001c03e803f08e631ec02d828b0a961cf46de81e9059a0c3c147869d0d02071c11a8c9e804700142cd8b7e803b0f345508a9d02562fba008c011003700045dc40118002056c122837d07020e1c01e8e430c9218fc33080050022004e0008bfa80230fac07880110066096c70140118002091472186490cc218fc01e868d07d6216c0788e17007e00cc03e8007012e152c02d828f037e1a5c58487dc80133264000c5ed000205c400980110bda00042e38005032603d435e800900b2007432686af003631f410183bd05ea07ec0288125082a033c3dc8098803700743258cef073a0042004c011000217b42e380f50b8a153c0c980050026168c02c801b0a1a11741628415020a033c0e684db01820354004811e803b004c3ac80048037000400d812300a6047a00dc0010bda064c4c140138026117400d40138026004400085ed0b8e03d45c9817d19c5006e00085ed02e2004400d80090505006e00880010bda03d42e2854f032607da009c0010bda05c422e8013050a0a0a009c00508ba00042f6801101ea358c35e81710b46004c63e84170ce603b4078819b0635004e0028059002614345db8005002217b400085c708ba05bc07a85c50a9e358c35e8b9302e2064c2d1810519c610540f484370ce61bd407686af03360ca414989848027))) (q (ReplayFast.packedGroup 6 0x400886cf075e0fd474f80370c7a017c22c8417150613a423c800f15d6169c2194011882e2a6c000400f87ca11cc00083d1082e0e7c0dd807f000201646ab8b7f1a4e02bc31d86ef0afe3a840768ac31749002e01b80590002019c3a182070c9a191432486af0c7e1b140058d871c2e02441d483a7015e06fc1f3800f17ea008c145829d002e31f2007c39f006e013c03286cd00020f4412082911d3d002e02c80010e86192c67786750986327400e84591d4200cc0208c7b01da04b46068a6702320e6c454899c8007001c000800f000632740088ca08007016400087430c921b1401b80030752002c654400f800e0e7c02c8001175e2edc40580af1766355c20b845916fe068c0228ba5053a01b45cc400780b2000400387430c921b140078037062a0002007c0590002001c3a186490d8a18fc3228cc30c9a18cc103843b006e003c274823d0b360ea4734847908ea0f9c00a80910afe06fc0e180ef003e2f8c5508bdd095a2e341f08146803f001c02c843b001e13a411e80010e8619243628037075211e423a82071cd20f9c00a8091037605dc31f80230542018c04d401580b200043a18645198619343198207006e0e7c5828b01181a315420e82e701622a9c1f0400f800e003c02c80010e861924362863f0c9a1abc10380150006008c145829d1902005e2d7803e802b016400a8000801f01640008007001e0056650850b00c23152007ce1700062fe2003c059000208dc2cd8b7f001e014c003400f80b200045e288a9026a2e2a003c001000e0fcc007832b073e2ebc5db8b8307a60c142e4400f800e011401b8001098617742038403080a05cc5cc829b1552188c256802901b6168c015867108e61cbc56881c8800f001c70c808d03b5001e02c839f00022ebc5db8b8309520f4c035841d0dbe1a540038b988017016400087430c8a081c033800e8007016400087430c9a1c54254826314c900060018025000201645d48a89175e00dc2cd804f16fe002c5d9882301d6014c5c1841d002a33742bf805f015e03b40dd81090302020c5cc8ba5008e07b4056809b176d00565d48baf0c7a19043618693075211cc5cc8a95176e12e46718111032e026c0f48223005d002e012800100062ea401b8baf00b2105c1e88459001618f431d86c30d9a0e9c1d48e9f08e6118400a816f038205843e689eb022a04445db401597520fa41cf8a87150611fc3818b9902ea0202005c43b004a00040018ba90b362dfc5d7804f006e2a2402c8cdd0afe017c05780ed037604240c08b99174a07b405f8df317060f9403c80a31d0a2f0414580570b46389426f82d3080a01c2001c02500b2019c01c81831c86191432486cd0c7e1b142838e590a920f9c001804f1b0e02440ce857f037e15a406f800b1b9a1c0456084af0481002e00b8001004a00e402c8e430c921b1472c83e50c7e000c2bf80ed009e1914366819d07e6104c2be823101be15a404881c3037e06ec6c380af0a0e15242398183073e00c403386e90dda1c14353847f06ae1194005801f0c5a008c02580950029005e000803900b2390c32486c51cb20f9431f80030afe03b402786450d9a06741f984130b0215f404881bb1b0e02bc283847319861934319887f00620c3c01d801d17c60a9c0918bf51b8e005c140808517b900ee012800100b2080c01c8e430c921b1472c83e50c7e000c2bf80ed009e1914366819d07e6104c2be82311b0e02bc28384730c9a1abc01180710516137c2d1803e80073154012800100b200e472186490d8a141c239803b18f6080c32686af0006328425c8e250b46084c02a8c9d01ae3032001c0250002016401c8e430c921b142838473007631ec43f8bef0252000c64e8053181900ee2de8e9d1c4a315410a80e7194100e60188025000201643ac864d0c9218cc31f8039192207f46448beb009e334c02e81bb017a03b457c8053180e03ac411818b0092020c0c0804718ee313c04d8527192d00e63ac864b19de19d422c803b05b20144020854501e603bc09b86490c7e1914366806700b232245798af7009e334c1e88241037e0ec41d785890d4e119c16e40018012006c0268025030600846c3803d00de02bc0488001025611cc0dd80690302014c0c980b500b6047c01c402f837600ba000c00103c5001e00381a480e307d410b406f800201da034c0011955018e0fa82de80c3001c0fc405b80022e9a02bc007029501560038d2280a3001c611404d80020912025c1f509ed01260fa8ea4808f07d46cf404383ea16d2020c00702b900fe0038328807b00045894039800e25c201ac007142500ce003815e805f001c130402d800230ca013c00118b100960038bb5193e016464a804f1b2600c40578b0f161a385c0488e4302562fdc35a81bf038619143248ca70d9a18fc36281730afe067401180ef07e61c04145829d047e1bb463f8c130d4e0bdc49f40199ce61924362863f006215fc09883a703ba309a007c213098e0902003c00f00360004003800f02e2006414e8005006201cc324863f0d8a008464c8023806202441d4857f03ba0e9a00cc001001e326405780010032001400782451b0e328a010c00119450066000800f1771004620b84a907ae019c01880730c8a193c55b83ad1911003e003800501560dec02c8381001e03e42c0862b00220964010801905c6) (q (ReplayFast.packedGroup 3 0x1934018800b000600340168ab3004d003600380590016361c057400b800e002c00180210006385c009400b8016003402c8001000e081c2618003121e171c0bf8034801b000c0c9800b853a01640008007040e000c01080190011001e00d8003800e000c5d4400780b200040018007192e142c0308c4e800f000c02c80011912013c0038af90e86192431f864519861934319823d0bba0c7c6038c4f1a22385c00681bb178a2fac63b809b097e018c021857d0c45001e02c80010e8619140018c8919220e8420b83d115ca313a001c0070006002c5d78001001600dc1cf8bb3082e0f4400780d10751003e1e8804f073e) (ReplayFast.packedGroup 0 0x280030012016400080070e86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21310 : (runProg 6 (evenMask 217) (s21310,get4 s21310 0) p21310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h46 h52 h70 h72 h80 h85 h100 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u104 (R u100 (R u72 Z2044 72) 100) 104)
  have u102 := (R u104 (R u100 (R u72 Z2050 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2055 72) 100) 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4364,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5420,Z1108,Z1108⟩,⟨(R Z2222 u99 99),(R (R Z7339 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3274⟩,⟨⟨(R Z322 u8 8),Z4616,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6048 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2564 u52 52),(R (R Z7728 u52 52) u116 116),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3512⟩,⟨⟨(R Z640 u14 14),(R Z4984 u112 112),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1469,(R (R (R Z6585 u52 52) u99 99) u116 116),Z1469,Z1469⟩,(R (R Z2855 u103 103) u120 120),Z3763⟩,⟨⟨Z914,(R (R Z5141 u14 14) u112 112),Z914,Z914⟩,⟨(R u16 Z1620 16),(R Z6927 u70 70),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u108 Z3097 108),Z4120⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4444 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u70 70),(R Z5504 u120 120),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z2291 37),(R Z7500 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3303⟩,⟨⟨(R u65 Z434 65),(R Z4668 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z6219 u52 52) u116 116),Z1353,Z1353⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R (R Z7792 u52 52) u99 99) u116 116),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3574⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5070 u14 14),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1518,(R Z6743 u68 68),Z1518,Z1518⟩,(R u121 Z2931 121),Z3830⟩,⟨⟨(R u27 Z938 27),(R (R Z5175 u14 14) u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6979 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3155,(R Z4172 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4500 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u85 85),(R Z5735 u112 112),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2392,(R (R (R Z7574 u52 52) u85 85) u116 116),Z2392,Z2392⟩,Z3357⟩,⟨⟨Z496,(R Z4710 u120 120),Z496,Z496⟩,⟨(R u91 Z1389 91),(R Z6401 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2740 101),Z3632⟩,⟨⟨Z768,(R Z5090 u14 14),Z768,Z768⟩,⟨Z1539,(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),Z1539,Z1539⟩,(R u57 Z2950 57),Z3873⟩,⟨⟨Z1001,Z5197,Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R (R Z7091 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3205 u110 110),Z4264⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4544,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z5870 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2490 57),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩,⟨⟨(R u27 Z531 27),Z4924,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z6494 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2802 u102 102) u120 120),Z3682⟩,⟨⟨Z830,(R (R Z5111 u14 14) u120 120),Z830,Z830⟩,⟨(R u27 Z1566 27),(R (R Z6854 u68 68) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2982 121),Z4060⟩,⟨⟨Z1063,Z5324,Z1063,Z1063⟩,⟨(R u57 Z2074 57),Z7212,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3251,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4388,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,Z5431,Z1112,Z1112⟩,⟨(R u108 Z2259 108),(R Z7359 u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3278⟩,⟨⟨(R u72 Z331 72),(R Z4636 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6088 u52 52) u70 70) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2585,(R (R (R (R Z7737 u52 52) u98 98) u99 99) u116 116),Z2585,Z2585⟩,Z3525⟩,⟨⟨Z654,(R Z5039 u112 112),Z654,Z654⟩,⟨Z1496,(R Z6599 u99 99),Z1496,Z1496⟩,Z2861,Z3784⟩,⟨⟨Z922,(R (R Z5158 u14 14) u112 112),Z922,Z922⟩,⟨(R u16 Z1626 16),(R Z6948 u70 70),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u57 Z3110 57),(R Z4132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4454 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,(R Z5517 u120 120),Z1151,Z1151⟩,⟨(R u101 Z2317 101),Z7519,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z455,(R Z4678 u120 120),Z455,Z455⟩,⟨(R u27 Z1368 27),(R Z6241 u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2703 37),(R (R Z7844 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3589⟩,⟨⟨(R u16 Z726 16),(R Z5074 u14 14),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1526 u14 14),(R Z6774 u68 68),(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R u121 Z2935 121),Z3839⟩,⟨⟨(R u91 Z964 91),(R Z5181 u14 14),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u46 Z3172 46),(R Z4180 u14 14)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4518,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1199,(R Z5748 u120 120),Z1199,Z1199⟩,⟨Z2424,(R Z7585 u85 85),Z2424,Z2424⟩,Z3375⟩,⟨⟨Z502,(R Z4718 u120 120),Z502,Z502⟩,⟨(R u91 Z1393 91),(R (R (R Z6435 u52 52) u85 85) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2764,Z3639⟩,⟨⟨(R Z773 u80 80),(R Z5096 u14 14),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1543,(R Z6824 u68 68),Z1543,Z1543⟩,(R u57 Z2954 57),Z3879⟩,⟨⟨(R Z1013 u52 52),(R Z5215 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z7123,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3209 u110 110),Z4280⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4552,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1229,(R Z5973 u68 68),Z1229,Z1229⟩,⟨(R u121 Z2516 121),(R (R (R Z7648 u52 52) u98 98) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R u91 Z557 91),Z4941,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2806,Z3721⟩,⟨⟨(R u65 Z859 65),(R Z5115 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R Z6877 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 (R u27 Z3015 27) 57),Z4080⟩,⟨⟨Z1095,(R Z5366 u112 112),Z1095,Z1095⟩,⟨(R u46 Z2134 46),(R (R Z7244 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3262,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z5461,Z1134,Z1134⟩,⟨(R u108 (R u100 Z2269 100) 108),(R (R Z7388 u52 52) u116 116),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,Z3282⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4650 u112 112),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1330,(R (R Z6155 u52 52) u116 116),Z1330,Z1330⟩,⟨(R Z2592 u98 98),(R (R (R Z7759 u52 52) u98 98) u116 116),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3547⟩,⟨⟨Z666,(R Z5059 u14 14),Z666,Z666⟩,⟨Z1501,(R (R Z6698 u52 52) u116 116),Z1501,Z1501⟩,(R Z2881 u52 52),Z3792⟩,⟨⟨Z929,(R Z5162 u14 14),Z929,Z929⟩,⟨(R Z1653 u80 80),(R Z6958 u70 70),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z3136 121),(R Z4144 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1162,(R Z5570 u112 112),Z1162,Z1162⟩,⟨(R u46 Z2341 46),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3322⟩,⟨⟨(R Z481 u14 14),Z4686,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1380 91),Z6283,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2714 37),Z3604⟩,⟨⟨(R u16 Z731 16),(R (R Z5081 u14 14) u112 112),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1530,(R Z6794 u68 68),Z1530,Z1530⟩,(R u121 Z2941 121),Z3858⟩,⟨⟨(R u91 Z973 91),(R Z5186 u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1788 u36 36),(R (R Z7008 u70 70) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3180,Z4212⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4526 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z5752,Z1203,Z1203⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7594 u85 85) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3382⟩,⟨⟨Z507,Z4728,Z507,Z507⟩,⟨(R u27 Z1397 27),Z6449,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2776 u38 38),Z3645⟩,⟨⟨(R u16 Z783 16),(R Z5101 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1547,(R Z6837 u68 68),Z1547,Z1547⟩,(R u121 Z2974 121),Z3883⟩,⟨⟨(R Z1036 u68 68),(R Z5240 u112 112),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1969 37),(R Z7136 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3232,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4596 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1235 72),(R (R (R Z6014 u52 52) u68 68) u116 116),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2537,(R (R Z7682 u52 52) u116 116),Z2537,Z2537⟩,Z3469⟩,⟨⟨(R u16 Z576 16),Z4950,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1429 91),(R Z6552 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2815,Z3743⟩,⟨⟨Z887,(R Z5127 u14 14),Z887,Z887⟩,⟨(R u91 Z1591 91),(R Z6881 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4096 u112 112)⟩,⟨⟨Z1099,(R Z5402 u112 112),Z1099,Z1099⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z7262 u99 99),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,Z3266,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4426,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u85 85),Z5487,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z7489 u85 85),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3290⟩,⟨⟨(R u1 Z411 1),(R (R Z4660 u112 112) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1345,(R Z6181 u85 85),Z1345,Z1345⟩,⟨Z2613,(R (R (R Z7765 u52 52) u98 98) u116 116),Z2613,Z2613⟩,Z3564⟩,⟨⟨Z703,(R Z5065 u14 14),Z703,Z703⟩,⟨Z1507,(R (R (R Z6722 u68 68) u70 70) u99 99),Z1507,Z1507⟩,(R u57 Z2916 57),Z3823⟩,⟨⟨Z933,(R Z5169 u14 14),Z933,Z933⟩,⟨(R Z1657 u80 80),(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z3143 121),(R (R Z4162 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4486 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,(R (R Z5634 u112 112) u120 120),Z1173,Z1173⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R (R Z7562 u52 52) u116 116),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,Z3341⟩,⟨⟨Z488,(R Z4696 u120 120),Z488,Z488⟩,⟨(R u91 Z1384 91),(R (R Z6387 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2729 101),Z3616⟩,⟨⟨Z739,(R Z5086 u14 14),Z739,Z739⟩,⟨Z1535,(R (R Z6806 u68 68) u85 85),Z1535,Z1535⟩,Z2946,Z3862⟩,⟨⟨Z985,(R Z5190 u14 14),Z985,Z985⟩,⟨(R u37 Z1880 37),(R (R (R Z7033 u52 52) u70 70) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3195,Z4230⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4536,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1210,(R Z5850 u112 112),Z1210,Z1210⟩,⟨(R u46 (R u16 Z2439 16) 46),(R (R Z7604 u85 85) u99 99),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3390⟩,⟨⟨Z511,(R Z4910 u14 14),Z511,Z511⟩,⟨(R u27 Z1401 27),(R (R Z6478 u52 52) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2786,Z3665⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5106 u14 14),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u27 Z1554 27),(R (R Z6845 u68 68) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2978 121),Z3891⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5313,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u37 Z1973 37),(R (R Z7168 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3239,(R Z4298 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z4606 u120 120),Z300,Z300⟩,⟨(R u72 Z1244 72),(R Z6025 u68 68),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2558,(R Z7694 u98 98),Z2558,Z2558⟩,Z3495⟩,⟨⟨(R u108 Z607 108),Z4966,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1455,(R (R (R Z6556 u52 52) u98 98) u116 116),Z1455,Z1455⟩,Z2828,Z3750⟩,⟨⟨Z901,(R (R Z5134 u14 14) u120 120),Z901,Z901⟩,⟨(R u91 Z1598 91),(R Z6900 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z3076 u44 44) u52 52),(R Z4108 u120 120)⟩,⟨⟨Z1103,Z5415,Z1103,Z1103⟩,⟨Z2188,(R (R Z7288 u52 52) u116 116),Z2188,Z2188⟩,Z3270,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4368,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,(R Z5424 u112 112),Z1109,Z1109⟩,⟨(R u108 (R u100 Z2251 100) 108),Z7340,(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,Z3275⟩,⟨⟨(R Z323 u8 8),(R Z4622 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6085 u52 52) u70 70) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2565 u52 52),(R (R Z7729 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3517⟩,⟨⟨(R Z642 u14 14),(R Z4987 u120 120),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1470,(R (R (R Z6586 u52 52) u99 99) u116 116),Z1470,Z1470⟩,(R (R Z2856 u103 103) u120 120),Z3775⟩,⟨⟨Z916,(R (R Z5144 u14 14) u120 120),Z916,Z916⟩,⟨Z1621,(R (R (R Z6928 u52 52) u70 70) u116 116),Z1621,Z1621⟩,(R Z3100 u116 116),(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z5505 u120 120),Z1148,Z1148⟩,⟨(R u37 Z2294 37),(R (R Z7508 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u65 Z437 65),(R Z4670 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z6221,Z1354,Z1354⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R Z7793 u52 52) u99 99) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3575⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z5071 u14 14),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R Z1521 u14 14),(R (R (R Z6744 u52 52) u68 68) u116 116),(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u121 Z2932 121),Z3833⟩,⟨⟨(R u27 Z941 27),(R (R Z5176 u14 14) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6982 u70 70) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3158,(R (R Z4174 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4504,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u85 85),(R Z5736 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2401,(R Z7575 u85 85),Z2401,Z2401⟩,Z3359⟩,⟨⟨Z497,(R Z4712 u120 120),Z497,Z497⟩,⟨(R u91 Z1390 91),(R Z6405 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2753,Z3633⟩,⟨⟨Z770,(R Z5091 u14 14),Z770,Z770⟩,⟨Z1540,(R (R Z6815 u68 68) u85 85),Z1540,Z1540⟩,(R u57 Z2951 57),Z3874⟩,⟨⟨Z1006,(R Z5201 u112 112),Z1006,Z1006⟩,⟨(R (R u37 Z1888 37) u38 38),Z7094,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3206,Z4268⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4546,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1224 u8 8),(R Z5871 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u57 Z2493 57),(R Z7630 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3417⟩,⟨⟨Z534,(R Z4933 u120 120),Z534,Z534⟩,⟨(R u91 Z1422 91),(R Z6496 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2803 u102 102) u120 120),Z3716⟩,⟨⟨(R u1 Z836 1),(R Z5112 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1570 27),(R (R Z6855 u68 68) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 (R u27 Z3003 27) 57),Z4064⟩,⟨⟨Z1065,Z5325,Z1065,Z1065⟩,⟨Z2112,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2112,Z2112⟩,Z3258,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4398,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z7360 u98 98),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,Z3279⟩,⟨⟨(R u72 Z332 72),Z4642,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1307,(R Z6100 u70 70),Z1307,Z1307⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7738 u98 98) u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3539⟩,⟨⟨Z656,(R Z5051 u120 120),Z656,Z656⟩,⟨(R Z1498 u85 85),(R (R Z6676 u52 52) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2863,Z3786⟩,⟨⟨Z924,(R Z5159 u14 14),Z924,Z924⟩,⟨Z1628,(R (R Z6950 u70 70) u99 99),Z1628,Z1628⟩,(R u57 Z3112 57),(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4456 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,(R Z5567 u112 112),Z1152,Z1152⟩,⟨(R u101 Z2320 101),Z7521,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z459,(R Z4680 u120 120),Z459,Z459⟩,⟨(R u27 Z1377 27),Z6245,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2708 37),(R (R Z7845 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3591⟩,⟨⟨(R u16 Z727 16),(R Z5076 u14 14),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1527,(R (R (R Z6775 u52 52) u68 68) u116 116),Z1527,Z1527⟩,(R u121 Z2936 121),Z3840⟩,⟨⟨(R u91 Z967 91),(R Z5182 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),(R (R Z6998 u70 70) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3173,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4520,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1200 u85 85),(R Z5749 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2427,(R Z7586 u85 85),Z2427,Z2427⟩,Z3376⟩,⟨⟨Z503,(R Z4720 u120 120),Z503,Z503⟩,⟨Z1394,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1394,Z1394⟩,Z2766,Z3641⟩,⟨⟨(R Z774 u80 80),(R (R Z5098 u14 14) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1544,(R (R (R Z6825 u52 52) u68 68) u116 116),Z1544,Z1544⟩,(R u57 Z2955 57),Z3880⟩,⟨⟨(R Z1014 u52 52),Z5221,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1902 101),(R (R Z7124 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z3210 u110 110),Z4284⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4590,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1230 72),(R Z5976 u68 68),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2519 121),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3446⟩,⟨⟨Z560,(R Z4945 u112 112),Z560,Z560⟩,⟨(R u91 Z1426 91),(R (R Z6519 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2807,Z3722⟩,⟨⟨(R u65 Z866 65),(R Z5116 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 (R u91 Z3029 91) 121),Z4090⟩,⟨⟨Z1096,(R (R Z5399 u112 112) u120 120),Z1096,Z1096⟩,⟨(R u46 Z2135 46),(R (R (R Z7253 u52 52) u98 98) u116 116),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3263,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,Z5462,Z1136,Z1136⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7392 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3283⟩,⟨⟨(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80),(R Z4652 u112 112),(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80),(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80)⟩,⟨Z1331,(R (R Z6156 u52 52) u116 116),Z1331,Z1331⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7760 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3550⟩,⟨⟨Z668,(R Z5061 u14 14),Z668,Z668⟩,⟨Z1502,(R (R Z6699 u52 52) u116 116),Z1502,Z1502⟩,(R (R Z2884 u40 40) u52 52),Z3813⟩,⟨⟨Z930,(R Z5163 u14 14),Z930,Z930⟩,⟨Z1654,(R (R Z6959 u70 70) u85 85),Z1654,Z1654⟩,(R u121 Z3137 121),(R Z4148 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,(R Z5571 u112 112),Z1164,Z1164⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7538 u99 99),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3326⟩,⟨⟨(R Z484 u14 14),Z4688,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1381 91),Z6381,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 Z2716 37),Z3613⟩,⟨⟨(R u16 Z732 16),(R Z5082 u14 14),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1532,(R (R (R Z6802 u52 52) u68 68) u116 116),Z1532,Z1532⟩,(R u121 Z2942 121),Z3859⟩,⟨⟨(R u91 Z977 91),(R (R Z5187 u14 14) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1789 u36 36),(R (R (R Z7027 u52 52) u70 70) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3186,Z4224⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4528 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R (R Z5847 u112 112) u120 120),Z1205,Z1205⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7595 u85 85) u98 98),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3384⟩,⟨⟨Z508,Z4732,Z508,Z508⟩,⟨(R u27 Z1398 27),(R Z6454 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2777 u38 38),Z3651⟩,⟨⟨(R u16 Z784 16),(R Z5102 u14 14),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1548,(R (R (R Z6839 u68 68) u98 98) u99 99),Z1548,Z1548⟩,(R u121 Z2975 121),Z3884⟩,⟨⟨(R Z1037 u116 116),(R Z5264 u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1970 37),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3233,Z4290⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4598,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1238,(R (R (R Z6015 u52 52) u68 68) u116 116),Z1238,Z1238⟩,⟨Z2541,(R (R Z7683 u52 52) u116 116),Z2541,Z2541⟩,Z3470⟩,⟨⟨(R u16 Z582 16),Z4952,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1430 91),(R (R (R Z6553 u52 52) u98 98) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2821,Z3746⟩,⟨⟨Z894,(R Z5129 u14 14),Z894,Z894⟩,⟨(R u91 Z1592 91),(R Z6882 u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3052,Z4098⟩,⟨⟨Z1100,(R Z5412 u120 120),Z1100,Z1100⟩,⟨Z2170,(R Z7264 u99 99),Z2170,Z2170⟩,Z3267,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z5490 u112 112) u120 120),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z7490 u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3291⟩,⟨⟨(R u1 Z417 1),(R Z4662 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1347,Z6185,Z1347,Z1347⟩,⟨(R Z2616 u52 52),(R Z7766 u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3566⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z5066 u14 14) u112 112),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1509,(R (R (R (R Z6727 u52 52) u68 68) u70 70) u116 116),Z1509,Z1509⟩,(R u57 Z2923 57),Z3824⟩,⟨⟨Z934,(R Z5171 u14 14),Z934,Z934⟩,⟨(R Z1658 u80 80),(R (R Z6969 u70 70) u85 85),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z3144 121),(R (R Z4164 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4488 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R Z5648 u120 120),Z1184,Z1184⟩,⟨Z2382,(R (R Z7563 u52 52) u116 116),Z2382,Z2382⟩,Z3351⟩,⟨⟨Z491,Z4700,Z491,Z491⟩,⟨(R u91 Z1385 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2732 101),Z3617⟩,⟨⟨Z761,(R Z5087 u14 14),Z761,Z761⟩,⟨Z1536,(R (R (R Z6808 u68 68) u85 85) u98 98),Z1536,Z1536⟩,(R u57 Z2947 57),Z3863⟩,⟨⟨Z989,(R Z5191 u14 14),Z989,Z989⟩,⟨(R u37 Z1881 37),(R Z7035 u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3197,Z4252⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4538 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1212,(R Z5851 u112 112),Z1212,Z1212⟩,⟨(R u16 Z2445 16),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3403⟩,⟨⟨(R u27 Z515 27),(R (R Z4914 u14 14) u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1402 27),(R (R Z6479 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2788,Z3666⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z5107 u14 14),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u27 Z1560 27),(R (R Z6847 u68 68) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2979 121),Z3951⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5316,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u37 Z1974 37),(R (R Z7169 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3240,(R Z4300 u120 120)⟩⟩,⟨⟨⟨Z317,(R Z4608 u120 120),Z317,Z317⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6026 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2560,(R (R (R Z7701 u52 52) u99 99) u116 116),Z2560,Z2560⟩,Z3508⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4975 u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1456,(R Z6558 u98 98),Z1456,Z1456⟩,Z2829,Z3754⟩,⟨⟨Z904,(R Z5135 u14 14),Z904,Z904⟩,⟨Z1606,(R Z6905 u70 70),Z1606,Z1606⟩,(R (R Z3077 u44 44) u52 52),Z4114⟩,⟨⟨Z1104,Z5416,Z1104,Z1104⟩,⟨(R Z2193 u44 44),(R (R Z7289 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3271,(R Z4354 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,(R Z5427 u120 120),Z1110,Z1110⟩,⟨(R u108 (R u100 Z2257 100) 108),Z7352,(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,Z3276⟩,⟨⟨(R Z324 u8 8),(R Z4624 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6086 u52 52) u70 70) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2567 u52 52),Z7731,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3519⟩,⟨⟨(R Z643 u14 14),(R Z5005 u112 112),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R Z1494 u85 85),(R (R (R Z6587 u52 52) u99 99) u116 116),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2857 u103 103) u120 120),Z3776⟩,⟨⟨Z918,(R Z5145 u14 14),Z918,Z918⟩,⟨(R u16 Z1622 16),(R (R Z6946 u70 70) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z3105,(R Z4126 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4448,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1149,Z5507,Z1149,Z1149⟩,⟨(R u101 Z2313 101),Z7509,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u65 Z441 65),(R Z4672 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z6223,Z1355,Z1355⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7794 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3578⟩,⟨⟨Z724,(R Z5072 u14 14),Z724,Z724⟩,⟨(R Z1524 u14 14),(R (R (R Z6760 u52 52) u68 68) u116 116),(R Z1524 u14 14),(R Z1524 u14 14)⟩,(R u121 Z2933 121),Z3835⟩,⟨⟨(R u27 Z945 27),(R (R Z5177 u14 14) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6988 u52 52) u70 70) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u46 Z3161 46),(R (R Z4176 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u85 85),(R Z5737 u112 112),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2406,(R (R Z7578 u85 85) u98 98),Z2406,Z2406⟩,Z3372⟩,⟨⟨Z499,(R Z4714 u120 120),Z499,Z499⟩,⟨(R u91 Z1391 91),(R Z6429 u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2754,Z3635⟩,⟨⟨(R Z771 u80 80),(R Z5093 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1541,(R (R Z6817 u68 68) u85 85),Z1541,Z1541⟩,(R u57 Z2952 57),Z3875⟩,⟨⟨Z1010,(R Z5204 u120 120),Z1010,Z1010⟩,⟨(R u101 Z1898 101),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z3207 u110 110),Z4270⟩⟩,⟨⟨⟨Z194,Z4548,Z194,Z194⟩,⟨(R Z1225 u8 8),Z5872,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u57 Z2497 57),(R (R Z7639 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3427⟩,⟨⟨(R u91 Z544 91),Z4934,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z6513,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2804 u102 102),Z3718⟩,⟨⟨(R u1 Z842 1),(R Z5113 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1571 27),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 (R u27 Z3012 27) 57),Z4072⟩,⟨⟨Z1066,(R Z5333 u112 112),Z1066,Z1066⟩,⟨Z2117,(R Z7224 u85 85),Z2117,Z2117⟩,Z3259,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4400,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5439 u120 120),Z1115,Z1115⟩,⟨(R u108 (R u100 Z2264 100) 108),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3280⟩,⟨⟨(R u72 Z334 72),Z4644,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1328,(R (R Z6153 u52 52) u116 116),Z1328,Z1328⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7739 u98 98) u99 99),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3540⟩,⟨⟨Z660,(R Z5057 u14 14),Z660,Z660⟩,⟨(R Z1499 u85 85),(R (R Z6689 u52 52) u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2868,Z3787⟩,⟨⟨Z926,(R Z5160 u14 14),Z926,Z926⟩,⟨Z1634,(R (R (R Z6955 u52 52) u70 70) u116 116),Z1634,Z1634⟩,(R u57 Z3118 57),(R Z4136 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,(R (R Z5568 u112 112) u120 120),Z1158,Z1158⟩,⟨(R u101 Z2322 101),(R (R (R Z7527 u52 52) u98 98) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3317⟩,⟨⟨Z475,Z4682,Z475,Z475⟩,⟨(R u91 Z1378 91),Z6249,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2710 37),(R (R Z7849 u52 52) u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3602⟩,⟨⟨(R u16 Z728 16),(R Z5077 u14 14),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1528,(R Z6776 u68 68),Z1528,Z1528⟩,(R u121 Z2939 121),Z3841⟩,⟨⟨(R u91 Z970 91),(R Z5184 u14 14),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1786 u36 36),(R (R Z7000 u70 70) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u46 Z3174 46),(R Z4188 u14 14)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5750,Z1201,Z1201⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R (R Z7588 u85 85) u98 98) u99 99),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3378⟩,⟨⟨Z504,Z4724,Z504,Z504⟩,⟨(R u27 Z1395 27),(R Z6445 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2768,Z3642⟩,⟨⟨(R Z775 u80 80),(R Z5099 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1545,(R Z6826 u68 68),Z1545,Z1545⟩,(R u57 Z2956 57),Z3881⟩,⟨⟨Z1016,Z5224,Z1016,Z1016⟩,⟨(R u101 Z1903 101),(R (R (R Z7133 u52 52) u98 98) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3211,(R Z4285 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4592,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1232,(R Z6009 u68 68),Z1232,Z1232⟩,⟨(R u121 Z2525 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3447⟩,⟨⟨Z565,(R Z4948 u120 120),Z565,Z565⟩,⟨(R u91 Z1427 91),Z6525,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2811,Z3724⟩,⟨⟨(R u65 Z872 65),(R (R Z5123 u14 14) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4092⟩,⟨⟨Z1097,(R Z5400 u112 112),Z1097,Z1097⟩,⟨(R u108 Z2147 108),(R Z7254 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3264,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4420,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z5463,Z1139,Z1139⟩,⟨Z2276,(R (R Z7393 u52 52) u116 116),Z2276,Z2276⟩,Z3284⟩,⟨⟨Z406,(R Z4656 u112 112),Z406,Z406⟩,⟨Z1332,Z6167,Z1332,Z1332⟩,⟨Z2594,(R (R (R Z7763 u52 52) u98 98) u116 116),Z2594,Z2594⟩,Z3551⟩,⟨⟨Z669,(R Z5062 u14 14),Z669,Z669⟩,⟨Z1504,(R (R Z6700 u52 52) u116 116),Z1504,Z1504⟩,(R (R Z2885 u40 40) u52 52),Z3816⟩,⟨⟨Z931,(R Z5164 u14 14),Z931,Z931⟩,⟨(R Z1655 u80 80),(R (R Z6960 u70 70) u85 85),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z3138 121),(R Z4154 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5572,Z1167,Z1167⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),(R (R Z7557 u52 52) u116 116),(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,Z3337⟩,⟨⟨(R Z485 u14 14),Z4690,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1382 91),(R (R Z6385 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 Z2719 37),Z3614⟩,⟨⟨(R u16 Z733 16),(R (R Z5084 u14 14) u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1533,(R Z6803 u68 68),Z1533,Z1533⟩,(R u121 Z2943 121),Z3860⟩,⟨⟨(R u91 Z980 91),(R (R Z5188 u14 14) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1878 37),(R (R (R Z7031 u52 52) u70 70) u116 116),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3188,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4530,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,(R (R Z5848 u112 112) u120 120),Z1206,Z1206⟩,⟨(R Z2434 u103 103),(R (R (R (R Z7601 u52 52) u85 85) u99 99) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3385⟩,⟨⟨Z509,(R Z4904 u14 14),Z509,Z509⟩,⟨(R u27 Z1399 27),(R Z6456 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2778 u38 38),Z3661⟩,⟨⟨(R u16 Z787 16),(R Z5103 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1550,(R (R Z6843 u68 68) u98 98),Z1550,Z1550⟩,(R u121 Z2976 121),Z3885⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R (R Z5294 u112 112) u120 120),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u37 Z1971 37),(R (R Z7163 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3234,Z4292⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4600,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1239 72),(R (R (R Z6016 u52 52) u68 68) u116 116),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2547,(R (R Z7684 u52 52) u116 116),Z2547,Z2547⟩,Z3472⟩,⟨⟨(R Z589 u44 44),Z4955,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R (R (R Z6554 u52 52) u98 98) u116 116),Z1447,Z1447⟩,Z2824,Z3747⟩,⟨⟨Z896,(R (R Z5131 u14 14) u112 112),Z896,Z896⟩,⟨(R u91 Z1596 91),(R Z6883 u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z3073 u44 44) u52 52),Z4100⟩,⟨⟨Z1101,(R Z5413 u120 120),Z1101,Z1101⟩,⟨Z2181,(R (R Z7283 u52 52) u116 116),Z2181,Z2181⟩,Z3268,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z5493 u112 112),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3294⟩,⟨⟨(R u1 Z424 1),(R Z4664 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,(R (R Z6217 u52 52) u116 116),Z1350,Z1350⟩,⟨(R Z2618 u52 52),(R (R (R Z7787 u52 52) u99 99) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3568⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z5067 u14 14),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1511,(R (R Z6729 u68 68) u70 70),Z1511,Z1511⟩,(R u57 Z2929 57),Z3828⟩,⟨⟨Z935,(R (R Z5172 u14 14) u112 112),Z935,Z935⟩,⟨Z1659,(R (R Z6970 u70 70) u85 85),Z1659,Z1659⟩,(R u121 Z3149 121),(R Z4166 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5651,Z1193,Z1193⟩,⟨Z2388,Z7565,Z2388,Z2388⟩,Z3352⟩,⟨⟨Z492,Z4704,Z492,Z492⟩,⟨(R u91 Z1387 91),Z6393,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2734 101),Z3619⟩,⟨⟨Z764,(R Z5088 u14 14),Z764,Z764⟩,⟨Z1537,(R (R (R Z6809 u68 68) u85 85) u99 99),Z1537,Z1537⟩,(R u57 Z2948 57),Z3866⟩,⟨⟨Z992,(R Z5192 u14 14),Z992,Z992⟩,⟨(R u37 Z1882 37),(R (R Z7049 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z3199,Z4256⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4540 u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1216,(R Z5852 u112 112),Z1216,Z1216⟩,⟨(R u46 (R u16 Z2451 16) 46),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3408⟩,⟨⟨(R u27 Z518 27),(R (R Z4917 u14 14) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z6485,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2797,Z3668⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z5108 u14 14) u112 112),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u27 Z1564 27),(R (R Z6851 u68 68) u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2980 121),Z3966⟩,⟨⟨Z1044,(R Z5320 u112 112),Z1044,Z1044⟩,⟨(R Z1983 u40 40),(R (R Z7184 u52 52) u116 116),(R Z1983 u40 40),(R Z1983 u40 40)⟩,Z3245,Z4302⟩⟩,⟨⟨⟨Z320,Z4612,Z320,Z320⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6027 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2562 u52 52),(R (R Z7723 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3509⟩,⟨⟨Z618,Z4976,Z618,Z618⟩,⟨Z1461,(R Z6562 u98 98),Z1461,Z1461⟩,Z2847,Z3756⟩,⟨⟨Z906,(R Z5136 u14 14),Z906,Z906⟩,⟨(R u16 Z1614 16),(R Z6906 u70 70),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u108 Z3090 108),Z4116⟩,⟨⟨Z1105,Z5417,Z1105,Z1105⟩,⟨(R u108 Z2197 108),(R (R Z7316 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3272,(R Z4356 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z5428,Z1111,Z1111⟩,⟨(R u108 (R u100 Z2258 100) 108),(R (R (R Z7358 u52 52) u98 98) u116 116),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3277⟩,⟨⟨Z326,Z4632,Z326,Z326⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6087 u52 52) u70 70) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2574,(R (R Z7736 u98 98) u99 99),Z2574,Z2574⟩,Z3524⟩,⟨⟨Z647,(R (R Z5038 u112 112) u120 120),Z647,Z647⟩,⟨(R Z1495 u85 85),(R (R (R Z6588 u52 52) u99 99) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2858 u103 103),Z3780⟩,⟨⟨Z920,(R Z5146 u14 14),Z920,Z920⟩,⟨(R u16 Z1623 16),(R Z6947 u70 70),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u57 Z3106 57),(R Z4128 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1150,(R Z5514 u112 112),Z1150,Z1150⟩,⟨(R u101 Z2316 101),(R (R Z7518 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z6237,Z1356,Z1356⟩,⟨Z2700,(R (R Z7843 u52 52) u116 116),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R u16 Z725 16),(R Z5073 u14 14),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1525 u14 14),(R Z6763 u68 68),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u121 Z2934 121),Z3837⟩,⟨⟨(R u27 Z954 27),(R Z5180 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6991 u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u46 Z3166 46),(R Z4178 u14 14)⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨(R Z1198 u85 85),(R Z5747 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2420,(R (R (R Z7584 u52 52) u85 85) u116 116),Z2420,Z2420⟩,Z3373⟩,⟨⟨Z501,(R Z4716 u120 120),Z501,Z501⟩,⟨(R u91 Z1392 91),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2758,Z3637⟩,⟨⟨(R Z772 u80 80),(R (R Z5095 u14 14) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1542,(R (R Z6820 u68 68) u99 99),Z1542,Z1542⟩,(R u57 Z2953 57),Z3876⟩,⟨⟨(R Z1011 u52 52),Z5214,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),(R (R Z7114 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3208 u110 110),Z4272⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4550,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1227 u8 8),(R Z5965 u68 68),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2499 57),Z7640,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3437⟩,⟨⟨(R u91 Z550 91),Z4937,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z6517 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2805 u102 102) u120 120),Z3719⟩,⟨⟨(R u1 Z849 1),(R Z5114 u14 14),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1580 91),(R Z6876 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 (R u27 Z3014 27) 57),Z4078⟩,⟨⟨Z1067,(R Z5336 u120 120),Z1067,Z1067⟩,⟨(R u46 Z2122 46),(R (R Z7234 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3260,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4404,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1132,(R Z5460 u120 120),Z1132,Z1132⟩,⟨(R u108 Z2265 108),(R Z7367 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3281⟩,⟨⟨(R Z352 u103 103),Z4648,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1329,(R (R Z6154 u52 52) u116 116),Z1329,Z1329⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7740 u98 98) u99 99),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3546⟩,⟨⟨Z665,(R Z5058 u14 14),Z665,Z665⟩,⟨Z1500,(R (R Z6691 u52 52) u116 116),Z1500,Z1500⟩,Z2874,Z3789⟩,⟨⟨Z927,(R (R Z5161 u14 14) u120 120),Z927,Z927⟩,⟨Z1647,(R Z6956 u70 70),Z1647,Z1647⟩,(R u121 Z3132 121),(R Z4140 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5569 u112 112),Z1160,Z1160⟩,⟨(R u46 Z2335 46),(R Z7528 u98 98),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3321⟩,⟨⟨(R Z480 u14 14),Z4684,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1379 91),Z6281,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2712 37),(R (R Z7850 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3603⟩,⟨⟨(R u16 Z729 16),(R Z5079 u14 14),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1529,(R (R Z6793 u68 68) u85 85),Z1529,Z1529⟩,(R u121 Z2940 121),Z3854⟩,⟨⟨(R u91 Z971 91),(R Z5185 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z7005 u52 52) u70 70) u99 99) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u46 Z3178 46),Z4192⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,Z5751,Z1202,Z1202⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R (R (R Z7593 u52 52) u85 85) u98 98) u116 116),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3380⟩,⟨⟨Z506,Z4726,Z506,Z506⟩,⟨(R u27 Z1396 27),(R Z6447 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2771,Z3644⟩,⟨⟨Z776,(R Z5100 u14 14),Z776,Z776⟩,⟨Z1546,(R (R (R Z6835 u52 52) u68 68) u116 116),Z1546,Z1546⟩,(R u121 Z2973 121),Z3882⟩,⟨⟨Z1026,(R Z5231 u120 120),Z1026,Z1026⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z7135 u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,Z3231,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4594 u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1233 72),(R (R (R Z6013 u52 52) u68 68) u116 116),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2529 121),Z7679,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3449⟩,⟨⟨(R u16 Z570 16),Z4949,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1428 91),(R Z6550 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2813,Z3742⟩,⟨⟨Z883,(R Z5125 u14 14),Z883,Z883⟩,⟨(R u91 Z1590 91),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4094 u112 112)⟩,⟨⟨Z1098,(R Z5401 u112 112),Z1098,Z1098⟩,⟨(R u108 Z2159 108),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3265,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z5481 u112 112),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7394 u52 52) u116 116),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3287⟩,⟨⟨(R u1 Z408 1),(R (R Z4658 u112 112) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,Z6169,Z1344,Z1344⟩,⟨Z2606,(R (R (R Z7764 u52 52) u98 98) u116 116),Z2606,Z2606⟩,Z3563⟩,⟨⟨Z670,(R Z5064 u14 14),Z670,Z670⟩,⟨Z1505,Z6712,Z1505,Z1505⟩,(R u57 Z2915 57),Z3817⟩,⟨⟨Z932,(R (R Z5165 u14 14) u112 112),Z932,Z932⟩,⟨(R Z1656 u80 80),(R (R (R Z6961 u70 70) u85 85) u98 98),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z3142 121),(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4480,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,(R Z5581 u120 120),Z1170,Z1170⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),(R (R Z7561 u52 52) u116 116),(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,Z3339⟩,⟨⟨Z486,Z4692,Z486,Z486⟩,⟨(R u91 Z1383 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 Z2720 37),Z3615⟩,⟨⟨(R u16 Z734 16),(R Z5085 u14 14),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1534,(R Z6805 u68 68),Z1534,Z1534⟩,(R u121 Z2945 121),Z3861⟩,⟨⟨(R u91 Z982 91),(R (R Z5189 u14 14) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3193,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4532,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1208,(R (R Z5849 u112 112) u120 120),Z1208,Z1208⟩,⟨(R u46 Z2438 46),(R (R Z7602 u85 85) u99 99),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3386⟩,⟨⟨Z510,(R Z4905 u14 14),Z510,Z510⟩,⟨(R u27 Z1400 27),(R (R Z6477 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2784,Z3663⟩,⟨⟨(R u16 Z796 16),(R Z5104 u14 14),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,(R (R (R (R Z6844 u52 52) u68 68) u98 98) u116 116),Z1553,Z1553⟩,(R u121 Z2977 121),Z3888⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R Z5295 u112 112),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1972 37),(R (R Z7167 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3236,Z4296⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4604,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u72 Z1241 72),(R Z6019 u68 68),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2551,(R (R (R Z7693 u52 52) u98 98) u116 116),Z2551,Z2551⟩,Z3491⟩,⟨⟨(R u108 Z595 108),(R Z4962 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1450,(R (R (R Z6555 u52 52) u98 98) u116 116),Z1450,Z1450⟩,Z2827,Z3749⟩,⟨⟨Z898,(R Z5132 u14 14),Z898,Z898⟩,⟨(R u91 Z1597 91),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z3074 u52 52),Z4104⟩,⟨⟨Z1102,(R Z5414 u120 120),Z1102,Z1102⟩,⟨Z2185,(R (R Z7287 u52 52) u116 116),Z2185,Z2185⟩,Z3269,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4442 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5503 u120 120),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z2290 37),(R Z7498 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3297⟩,⟨⟨Z429,(R Z4666 u112 112),Z429,Z429⟩,⟨Z1351,(R (R Z6218 u52 52) u116 116),Z1351,Z1351⟩,⟨Z2633,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2633,Z2633⟩,Z3572⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R (R Z5069 u14 14) u120 120),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1513,(R (R Z6730 u68 68) u70 70),Z1513,Z1513⟩,(R u121 Z2930 121),Z3829⟩,⟨⟨Z936,(R (R (R Z5174 u14 14) u112 112) u120 120),Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6978 u52 52) u70 70) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z3150 121),(R Z4168 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,(R (R Z5734 u112 112) u120 120),Z1194,Z1194⟩,⟨Z2389,(R Z7567 u85 85),Z2389,Z2389⟩,Z3353⟩,⟨⟨Z495,Z4708,Z495,Z495⟩,⟨(R u91 Z1388 91),Z6400,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2738 101),Z3620⟩,⟨⟨Z765,(R Z5089 u14 14),Z765,Z765⟩,⟨Z1538,(R (R Z6813 u68 68) u85 85),Z1538,Z1538⟩,(R u57 Z2949 57),Z3868⟩,⟨⟨Z995,Z5194,Z995,Z995⟩,⟨(R u37 Z1883 37),Z7067,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3202,Z4260⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4542,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1219,(R Z5869 u120 120),Z1219,Z1219⟩,⟨Z2488,(R (R (R Z7628 u52 52) u85 85) u116 116),Z2488,Z2488⟩,Z3410⟩,⟨⟨(R u27 Z522 27),Z4921,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z6489,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2800 u102 102) u120 120),Z3670⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z5109 u14 14),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6852 u52 52) u68 68) u99 99) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2981 121),(R Z4052 u14 14)⟩,⟨⟨Z1055,(R Z5323 u120 120),Z1055,Z1055⟩,⟨(R u57 Z2067 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3246,Z4304⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4614,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6028 u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2563 u52 52),(R (R Z7727 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3510⟩,⟨⟨(R Z639 u14 14),Z4978,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1467,(R Z6564 u98 98),Z1467,Z1467⟩,(R (R Z2853 u103 103) u120 120),Z3757⟩,⟨⟨Z908,(R Z5137 u14 14),Z908,Z908⟩,⟨(R u16 Z1616 16),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R u108 Z3094 108),Z4118⟩,⟨⟨Z1107,Z5418,Z1107,Z1107⟩,⟨(R u108 Z2203 108),(R Z7329 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3273,Z4360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21310 ok21310)
