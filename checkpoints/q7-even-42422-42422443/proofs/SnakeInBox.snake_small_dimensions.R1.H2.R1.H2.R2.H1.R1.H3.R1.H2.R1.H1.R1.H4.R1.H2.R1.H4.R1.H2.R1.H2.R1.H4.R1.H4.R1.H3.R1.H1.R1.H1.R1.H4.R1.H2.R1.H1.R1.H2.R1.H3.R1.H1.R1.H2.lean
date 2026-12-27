import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724944) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 1080987066072563736) (lf 12416524425) (lf 12416524425)) (node (lf 14967038163) (lf 2023504) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 129754184122416) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 16107724844) (lf 221195) (lf 221195)) (node (lf 2023609) (lf 9298185920734395400222) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344028) (lf 120955406614536) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841401)) (node (node (lf 10805780617) (lf 1026943873429831776) (lf 10805780617) (lf 10805780617)) (node (lf 4362592287) (lf 1080973873811882036) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 8191345237617185357836) (lf 16443547845) (lf 16443547845)) (lf 3424537)) (node (node (lf 53328528793629) (lf 136349106503724) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436416009) (lf 806229004821676040) (lf 5436416009) (lf 5436416009)) (node (lf 132507191861423) (lf 8707655920994969059354) (lf 132507191861423) (lf 132507191861423)) (lf 3178845))) (node (node (node (lf 106662426886276) (lf 131954482806808) (lf 106662426886276) (lf 106662426886276)) (node (lf 16040468655) (lf 131951864676380) (lf 16040468655) (lf 16040468655)) (node (lf 16711950549) (lf 1112511168515915868) (lf 16711950549) (lf 16711950549)) (node (lf 17114816731) (lf 140750642741316) (lf 17114816731) (lf 17114816731))) (node (node (lf 97316510998665) (lf 131954483036212) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543129) (lf 9150485872852442087464) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194702) (lf 9445804897225986129928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537)) (node (node (lf 981886983952621714) (lf 1144040762276560998) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 1117024661869101120) (lf 17114325167) (lf 17114325167)) (node (lf 8121000009) (lf 882793492458504206) (lf 8121000009) (lf 8121000009)) (lf 3359011)) (node (node (lf 123705863954577) (lf 1135009370343440442) (lf 123705863954577) (lf 123705863954577)) (node (lf 1925315) (lf 12013633548) (lf 1925315) (lf 1925315)) (node (lf 140753663541424) (lf 999883785980477466) (lf 140753663541424) (lf 140753663541424)) (lf 3342701))) (node (node (node (lf 1543577607) (lf 131954482839580) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783057) (lf 8486403079600620503068) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376104027) (lf 9126920200) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 15972810832) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3557007385) (lf 1008913531800387648) (lf 3557007385) (lf 3557007385)) (node (lf 1531963) (lf 131953878057004) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 9445426597056309575692) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171569856)) (node (node (lf 10537361549) (lf 1026906486611935260) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 1080990367828721736) (lf 12953526449) (lf 12953526449)) (node (lf 2056427) (lf 999906875724562446) (lf 2056427) (lf 2056427)) (lf 3359035)) (node (node (lf 8265006124671490523280) (lf 131955623592020) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040845519) (lf 129754385448974) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8781442900588476366880) (lf 1859795) (lf 1859795)) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 1144021518340046878) (lf 92919001325703) (lf 92919001325703)) (node (lf 417811) (lf 9150620974244193681436) (lf 417811) (lf 417811)) (node (lf 68725987057755) (lf 8117288043145546956808) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138711704186634747998) (lf 1062971565098647632) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14429659287) (lf 1144024269602144328) (lf 14429659287) (lf 14429659287)) (node (lf 12550840477) (lf 131956428505132) (lf 12550840477) (lf 12550840477)) (node (lf 6913040483) (lf 8117450174931155845132) (lf 6913040483) (lf 6913040483)) (lf 3195149)) (node (node (lf 86441664369572614550798358) (lf 92368640770088) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55531042054213) (lf 1135039062526099552) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298240007368016167116) (lf 1071977664975962126) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293509)) (node (node (lf 11745435815) (lf 1135032460087623780) (lf 11745435815) (lf 11745435815)) (node (lf 5704933445) (lf 12013797408) (lf 5704933445) (lf 5704933445)) (node (lf 16712114357) (lf 1153009474127659040) (lf 16712114357) (lf 16712114357)) (lf 107212853870620)))) (node (node (node (node (lf 90119) (lf 878287699444989976) (lf 90119) (lf 90119)) (node (lf 1917102) (lf 756690502258327580) (lf 1917102) (lf 1917102)) (node (lf 1108007568553951382) (lf 16577708126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018041) (lf 999895880608383024) (lf 17249018041) (lf 17249018041))) (node (node (lf 1206988891270258698) (lf 900827139535339566) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564839) (lf 837761893560320040) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 140746616209416) (lf 1826911) (lf 1826911)) (lf 70927023808577)) (node (node (lf 1269787) (lf 131956429316192) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1080980471284400186) (lf 8523341883) (lf 8523341883)) (node (lf 7449927719) (lf 8707863078881247084556) (lf 7449927719) (lf 7449927719)) (lf 3195163)) (node (node (lf 35736342732825) (lf 900815592649981998) (lf 35736342732825) (lf 35736342732825)) (node (lf 876623) (lf 16577003528) (lf 876623) (lf 876623)) (node (lf 8855513644349823500462) (lf 8117450182627737239578) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342685))) (node (node (node (lf 4630585349) (lf 711654507528044572) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 7084333436405832597532) (lf 16040583343) (lf 16040583343)) (node (lf 16711852185) (lf 5682227753418909384712) (lf 16711852185) (lf 16711852185)) (node (lf 2072701) (lf 1071964470836330564) (lf 2072701) (lf 2072701))) (node (node (lf 96766755176584) (lf 878307492936286266) (lf 96766755176584) (lf 96766755176584)) (node (lf 8120639513) (lf 9298167911833444024360) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918370892693662) (lf 9395355660) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751857)) (node (node (lf 51129505521691) (lf 1135043458626453624) (lf 51129505521691) (lf 51129505521691)) (node (lf 70922862469153) (lf 9372062987713613070400) (lf 70922862469153) (lf 70922862469153)) (node (lf 1925227) (lf 999887084514967566) (lf 1925227) (lf 1925227)) (lf 3457327)) (node (node (lf 106113677893777) (lf 1116998270368809024) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480325) (lf 1112510063635562508) (lf 15906480325) (lf 15906480325)) (node (lf 1007699) (lf 8191345245313766752282) (lf 1007699) (lf 1007699)) (lf 3359091))) (node (node (node (lf 10134560903) (lf 878297595452440606) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607913) (lf 9371846795140289593372) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 1071931485486956552) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719069) (lf 130856648556636) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5704687645) (lf 131954483134528) (lf 5704687645) (lf 5704687645)) (node (lf 1414197357163462682) (lf 1116998268757737516) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15101321437) (lf 720652911562194956) (lf 15101321437) (lf 15101321437)) (lf 3162371)) (node (node (lf 121506840682637) (lf 1144000076923781148) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559265) (lf 1135039060915486792) (lf 17248559265) (lf 17248559265)) (node (lf 68726792429613) (lf 655374) (lf 68726792429613) (lf 68726792429613)) (lf 3506491)) (node (node (lf 15369314437) (lf 1008923973939626070) (lf 15369314437) (lf 15369314437)) (node (lf 184723389923400) (lf 1112477079225761818) (lf 184723389923400) (lf 184723389923400)) (node (lf 8389599349) (lf 8191237162221244547104) (lf 8389599349) (lf 8389599349)) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 900827139132686376) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 53332555767837) (lf 7231916385199915925512) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985951) (lf 8707863122861712195676) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14429708439) (lf 1035944475614822484) (lf 14429708439) (lf 14429708439)) (node (lf 16980123829) (lf 138554572242988) (lf 16980123829) (lf 16980123829)) (node (lf 15772475619) (lf 9445615748240659480588) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 122606352326807) (lf 963862688898400296) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940565910645915652) (lf 9372081019704308629600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598604) (lf 1071986461069115406) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3260747)) (node (node (lf 15503515783) (lf 138554572406908) (lf 15503515783) (lf 15503515783)) (node (lf 14832804051) (lf 1112510064977739808) (lf 14832804051) (lf 14832804051)) (node (lf 16443547861) (lf 9445723845626832846880) (lf 16443547861) (lf 16443547861)) (lf 107214061830190)))) (node (node (node (node (lf 548883) (lf 878304192119652376) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 7379454319987958022172) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150809) (lf 17181335680) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 8781641067768174051376) (lf 8389615707) (lf 8389615707))) (node (node (lf 112159850864772) (lf 1135014320159031342) (lf 112159850864772) (lf 112159850864772)) (node (lf 2023591) (lf 1144006672784916520) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 1071931485487497224) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 85232590831888008332066826) (lf 1035953271707844708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 1135039059975962682) (lf 12953575611) (lf 12953575611)) (node (lf 135255904018598) (lf 720660604922314766) (lf 135255904018598) (lf 135255904018598)) (lf 3490077)) (node (node (lf 10625756950164884652056) (lf 900822189719748666) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695949) (lf 1062947927477813256) (lf 1695949) (lf 1695949)) (node (lf 141303419363565) (lf 9445615755937240875034) (lf 141303419363565) (lf 141303419363565)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 878304192388087836) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 9297942725255005323292) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711753881) (lf 8117197971152999383048) (lf 16711753881) (lf 16711753881)) (node (lf 14020102025499227619436) (lf 8781641078763290329156) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 1080990365681238056) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 1062926485121253388) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686273)) (node (node (lf 2214830093) (lf 711654512695427100) (lf 2214830093) (lf 2214830093)) (node (lf 11806492703664705503264) (lf 1080987069293789256) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040960235) (lf 11811553294) (lf 16040960235) (lf 16040960235)) (lf 3391797)) (node (node (lf 123705863905425) (lf 1008916277358231624) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906480269) (lf 107764152565774) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 8781650062872800903194) (lf 2007267) (lf 2007267)) (lf 3539315))) (node (node (node (lf 9740061028098481635332) (lf 954870333990141982) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880040) (lf 9298113862040845713436) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846135515) (lf 693629114774667272) (lf 16846135515) (lf 16846135515)) (node (lf 17249050845) (lf 140752387571806) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182981059645553131524) (lf 954873085252239432) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1532059) (lf 131954817695788) (lf 1532059) (lf 1532059)) (node (lf 15101321377) (lf 9445453618654073847820) (lf 15101321377) (lf 15101321377)) (lf 3514795)) (node (node (lf 1302559) (lf 900806796556959774) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 1080987070099095636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788191944845590572) (lf 15972810766) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193)) (node (node (lf 15302197380) (lf 1135024763506229334) (lf 15302197380) (lf 15302197380)) (node (lf 14430150867) (lf 10335182874) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 122056528871456) (lf 8389566565) (lf 8389566565)) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 1035935127954047016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 516153) (lf 131951998894110) (lf 516153) (lf 516153)) (node (lf 12839366271999406669852) (lf 8781442887394336833544) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824415) (lf 9445795937305731367006) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1677910025) (lf 1144030866671910996) (lf 1677910025) (lf 1677910025)) (node (lf 138551351525556) (lf 1144052852273938476) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852630117) (lf 129751768203276) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 999887088878043286) (lf 1144006673993547816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7822338331541218279556) (lf 1135039062794535012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584176538450182222) (lf 87971265249306) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244369)) (node (node (lf 3288670217) (lf 1144052853481914492) (lf 3288670217) (lf 3288670217)) (node (lf 16443482325) (lf 13154803780) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 107763951239216) (lf 991351) (lf 991351)) (lf 109964250185800)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 61027123585039) (lf 9150341751067296202780) (lf 61027123585039) (lf 61027123585039)) (node (lf 16711868617) (lf 129750358917200) (lf 16711868617) (lf 16711868617)) (node (lf 16980599019) (lf 120959433146436) (lf 16980599019) (lf 16980599019))) (node (node (lf 9961593097067773902854) (lf 963877534721294388) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543157) (lf 9371810772940340330536) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 8781641045777941495816) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002337)) (node (node (lf 837756402579759250) (lf 1144039662764933220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 1080987068756918336) (lf 12819325103) (lf 12819325103)) (node (lf 6913040425) (lf 84667764260878) (lf 6913040425) (lf 6913040425)) (lf 3178785)) (node (node (lf 106113677910173) (lf 1026922979286351930) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695939) (lf 1112473779751305228) (lf 1695939) (lf 1695939)) (node (lf 140753663541484) (lf 129752707727386) (lf 140753663541484) (lf 140753663541484)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430824) (lf 7379562406379015110684) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1117010369560772760) (lf 9445363544462503018504) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 14020102025498824900700) (lf 9445732872617296904260) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14161240211) (lf 1144021520219095098) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 1144046258022760488) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329633) (lf 84671790792716) (lf 70925010329633) (lf 70925010329633)) (lf 141303956119745)) (node (node (lf 10478164982626875817996) (lf 837755302262030364) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575585) (lf 8486529204579442917448) (lf 12953575585) (lf 12953575585)) (node (lf 16040943843) (lf 1071953475719790606) (lf 16040943843) (lf 16040943843)) (lf 3408183)) (node (node (lf 8264866511433774596240) (lf 1135017066924834888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436465167) (lf 12013142030) (lf 5436465167) (lf 5436465167)) (node (lf 2023651) (lf 96767761055776) (lf 2023651) (lf 2023651)) (lf 3424633))) (node (node (node (lf 9740205152083657170948) (lf 1035935127282958366) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1080969475564830864) (lf 9150611967044938924060) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14967070875) (lf 8781343808202534502408) (lf 14967070875) (lf 14967070875)) (node (lf 16980484317) (lf 999920069864292432) (lf 16980484317) (lf 16980484317))) (node (node (lf 5838725143) (lf 1035937878545055816) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 131955623100460) (lf 16845856923) (lf 16845856923)) (node (lf 141302345474209) (lf 8707655913298387664908) (lf 141302345474209) (lf 141302345474209)) (lf 3211529)) (node (node (lf 18144022421519) (lf 131951999713310) (lf 18144022421519) (lf 18144022421519)) (node (lf 1614019) (lf 1135039061720793172) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 130849266335758) (lf 139104396091621) (lf 139104396091621)) (lf 3178821)) (node (node (lf 3154452519) (lf 1117015862554853472) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 98416626106394) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 990879885126402080) (lf 7852564533) (lf 7852564533)) (lf 3506559))) (node (node (node (lf 7379454317793767399558) (lf 1144021519011135528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515699) (lf 1080980469405351966) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 8191237149027105013768) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099733975230)) (node (node (lf 88520954929289) (lf 131955758227542) (lf 88520954929289) (lf 88520954929289)) (node (lf 138551351476380) (lf 1080980470479093806) (lf 138551351476380) (lf 138551351476380)) (node (lf 15369789637) (lf 999876089399083020) (lf 15369789637) (lf 15369789637)) (lf 3227925)) (node (node (lf 999903581552459926) (lf 117657408553004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 1144050660901109880) (lf 1646665) (lf 1646665)) (node (lf 140203907735783) (lf 96767358402586) (lf 140203907735783) (lf 140203907735783)) (lf 3359063)) (node (node (lf 11342766217) (lf 1080959578281459736) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 1112511166905303108) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 8781532981377116962864) (lf 2040055) (lf 2040055)) (lf 125357412974692))))) (node (node (node (node (node (lf 90117) (lf 136352529252472) (lf 90117) (lf 90117)) (node (lf 101716705222793) (lf 1135039057694261272) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430134423) (lf 14765416540) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 130853695766576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 136352529055788) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 9371972897029367824414) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811278492) (lf 122054918258696) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841377)) (node (node (lf 12416458905) (lf 1035951072684589152) (lf 12416458905) (lf 12416458905)) (node (lf 8523358271) (lf 9371846808334429126708) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 8707854071681992327180) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490073)) (node (node (lf 35736342749209) (lf 138548129792044) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490495625) (lf 1112473779482869768) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 8781442897289941483546) (lf 140203773452463) (lf 140203773452463)) (lf 3195229))) (node (node (node (lf 1089541) (lf 1116999920173121560) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 1116978477548273692) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101239449) (lf 1112518865097424988) (lf 15101239449) (lf 15101239449)) (node (lf 17114816699) (lf 990899676335702084) (lf 17114816699) (lf 17114816699))) (node (node (lf 97317584773261) (lf 1116999922052169780) (lf 97317584773261) (lf 97317584773261)) (node (lf 8120705081) (lf 9371846801737359360040) (lf 8120705081) (lf 8120705081)) (node (lf 8265145767599913156766) (lf 720652908340822028) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358904033)) (node (node (lf 1286173) (lf 136355549569144) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1135039060378615872) (lf 17114325151) (lf 17114325151)) (node (lf 8120999977) (lf 10737680398) (lf 8120999977) (lf 8120999977)) (lf 3457315)) (node (node (lf 123708011454623) (lf 900825488254632000) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925339) (lf 16577036300) (lf 1925339) (lf 1925339)) (node (lf 140753663525040) (lf 1062934181703188506) (lf 140753663525040) (lf 140753663525040)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1116999920441557020) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607919) (lf 1080973872201269276) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869907) (lf 74772159512584) (lf 6241869907) (lf 6241869907)) (node (lf 16980599021) (lf 17180917840) (lf 16980599021) (lf 16980599021))) (node (node (lf 5704491033) (lf 1026927930309902400) (lf 5704491033) (lf 5704491033)) (node (lf 1414164371814629402) (lf 1116994970222805036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12987084341976450695200) (lf 6493974566855176880140) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482770506746634698944)) (node (node (lf 121506572230797) (lf 131951865495580) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 9150620998433449492552) (lf 12953526433) (lf 12953526433)) (node (lf 1941613) (lf 1062957271447273486) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 1306097771362959395) (lf 1117009265485086804) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 15973728463) (lf 135805524606990) (lf 15973728463) (lf 15973728463)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 107213658357800) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482931) (lf 1117024659453181980) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 8191075019440519381000) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634747966) (lf 1071978764487606352) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 16980074677) (lf 131956696973356) (lf 16980074677) (lf 16980074677)) (node (lf 106993846205060452603936802) (lf 8191237151226128269324) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244301)) (node (node (lf 88521357615255) (lf 837761899331797032) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953940565910847266882) (lf 1144046261780856928) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1135039063399416036) (lf 1062971565098647566) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 15503532199) (lf 1144039659342381156) (lf 15503532199) (lf 15503532199)) (node (lf 6241820741) (lf 16577200160) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 8191345248612301635616) (lf 16980549861) (lf 16980549861)) (lf 107212988088350)))) (node (node (node (node (lf 155655) (lf 878288798956634136) (lf 155655) (lf 155655)) (node (lf 15704998062) (lf 6420223628153316507676) (lf 15704998062) (lf 15704998062)) (node (lf 15101255893) (lf 15839158380) (lf 15101255893) (lf 15101255893)) (node (lf 1153058410315284664) (lf 1071953475720052784) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9887652997285959254020) (lf 1008913530592428078) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564823) (lf 954855485616783400) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 990866690986868744) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 32437673631771) (lf 1117015865977405536) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1080987068354265146) (lf 4228243487) (lf 4228243487)) (node (lf 135255904018658) (lf 8781650055176219508748) (lf 135255904018658) (lf 135255904018658)) (lf 3244315)) (node (node (lf 53328528777241) (lf 131953073455150) (lf 53328528777241) (lf 53328528777241)) (node (lf 647179) (lf 98415418146824) (lf 647179) (lf 647179)) (node (lf 9372026984762365821102) (lf 8191237158922709663770) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3162463))) (node (node (node (lf 106501) (lf 878288799225069596) (lf 106501) (lf 106501)) (node (lf 1071961176731410598) (lf 7379481341585722294300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711950537) (lf 7231754255613330292744) (lf 16711950537) (lf 16711950537)) (node (lf 68727732019293) (lf 1153029265336959044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 96767761850508) (lf 900827140340645946) (lf 96767761850508) (lf 96767761850508)) (node (lf 12953526453) (lf 8486529186987256873000) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 76971182768140) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751841)) (node (node (lf 1946378253) (lf 1144050657881211000) (lf 1946378253) (lf 1946378253)) (node (lf 11806208975238511067168) (lf 9372081002112122585152) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449976939) (lf 1062937480237678606) (lf 7449976939) (lf 7449976939)) (lf 3211569)) (node (node (lf 123705863938193) (lf 1135012668878323776) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931085) (lf 1112511163147206668) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 8707854079378573721626) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 11208302727) (lf 11208302727)) (node (lf 132503030800529) (lf 8412670146501176623132) (lf 132503030800529) (lf 132503030800529)) (node (lf 104576584825608357357961242) (lf 6493947543058389352456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050869) (lf 140752253354076) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182836931263069306884) (lf 1116999922857476160) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564859) (lf 1135012667535654956) (lf 1564859) (lf 1564859)) (node (lf 141302345490653) (lf 8117288045344570212364) (lf 141302345490653) (lf 141302345490653)) (lf 3195139)) (node (node (lf 14832378013) (lf 756691608480841758) (lf 14832378013) (lf 14832378013)) (node (lf 106115288670369) (lf 1144046260170244168) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 14764703758) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522875)) (node (node (lf 15369412741) (lf 1026938372449140822) (lf 15369412741) (lf 15369412741)) (node (lf 184724396580942) (lf 1112485875318915098) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131109) (lf 8781532972581023940640) (lf 8121131109) (lf 8121131109)) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 954870334661230632) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387172460663054386) (lf 756691601769955358) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725987057693) (lf 96766150443016) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985919) (lf 8781650099156684619868) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14429642887) (lf 131955624009812) (lf 14429642887) (lf 14429642887)) (node (lf 16980123805) (lf 139654083887148) (lf 16980123805) (lf 16980123805)) (node (lf 1053968771944571074) (lf 9395896332) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3162383)) (node (node (lf 122608365609119) (lf 1008898685172187176) (lf 122608365609119) (lf 122608365609119)) (node (lf 125908377215173) (lf 1080990369707769956) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135039063399366860) (lf 1153051255569743886) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3342667)) (node (node (lf 1035923583082487942) (lf 139654084034686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295916741) (lf 1112511164489383968) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 8781650066171335786528) (lf 16443547829) (lf 16443547829)) (lf 107214464483380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490654584856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 164933992316973) (lf 8412471988117571960860) (lf 164933992316973) (lf 164933992316973)) (node (lf 15101255881) (lf 17181892736) (lf 15101255881) (lf 15101255881)) (node (lf 8389615675) (lf 9445723854422925869104) (lf 8389615675) (lf 8389615675))) (node (node (lf 112160656195725) (lf 878307492533633076) (lf 112160656195725) (lf 112160656195725)) (node (lf 2023575) (lf 1080966176425066536) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 1152996279988125704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 85232590957989897477251082) (lf 131956697751652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575599) (lf 1080973874617188416) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 792718200033984526) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408159)) (node (node (lf 10625756967207516225564) (lf 954865385248292922) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1679555) (lf 1112518859460280328) (lf 1679555) (lf 1679555)) (node (lf 132507192107185) (lf 10335420442) (lf 132507192107185) (lf 132507192107185)) (lf 3408225))) (node (node (node (lf 1122437) (lf 878307490923020316) (lf 1122437) (lf 1122437)) (node (lf 35737416622121) (lf 7379508363183486566428) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867253227720) (lf 8190984947447971807240) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 14020102025499227619420) (lf 9445723865418042146884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221203) (lf 1026927929907249210) (lf 221203) (lf 221203)) (node (lf 12953526441) (lf 9150620980841263448104) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051105) (lf 1071933684510212108) (lf 53332690051105) (lf 53332690051105)) (lf 141304224555201)) (node (node (lf 6241394717) (lf 756690508969213980) (lf 6241394717) (lf 6241394717)) (node (lf 96718788228421268019740704) (lf 9150593976835685220424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726115) (lf 96762392346638) (lf 15906726115) (lf 15906726115)) (lf 3424565)) (node (node (lf 123708011454617) (lf 1026930675867746376) (lf 123708011454617) (lf 123708011454617)) (node (lf 1695823) (lf 135802839924750) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 8781713113267584204826) (lf 2007251) (lf 2007251)) (lf 3252619))) (node (node (node (lf 9740205143286557491204) (lf 963877533244899358) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080961229026295952) (lf 9371900838335818137628) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832853147) (lf 8117261021547782684680) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527069) (lf 130857722298476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981059645553180676) (lf 963880284506996808) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2056379) (lf 1135017065582231596) (lf 2056379) (lf 2056379)) (node (lf 141302345490593) (lf 7231916387398939181068) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 18144022454287) (lf 963857191340261406) (lf 18144022454287) (lf 18144022454287)) (node (lf 565315) (lf 1080989269122383956) (lf 565315) (lf 565315)) (node (lf 1639378441399468076) (lf 17180917774) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440961)) (node (node (lf 125356406538372) (lf 1144031962760986710) (lf 125356406538372) (lf 125356406538372)) (node (lf 14698586323) (lf 12013748250) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 129753110380576) (lf 8389566549) (lf 8389566549)) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 131954482937896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 466967) (lf 1116979577059901470) (lf 466967) (lf 466967)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 9445804944504986124382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 2214797321) (lf 2214797321)) (node (lf 1135012671697354908) (lf 1080966176827719726) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315693637) (lf 130851279847436) (lf 7315693637) (lf 7315693637)) (lf 3326223)) (node (node (lf 8191210140627843104918) (lf 102264245534764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 1117024664419237990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503516619794991923246) (lf 720660608143589402) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260753)) (node (node (lf 3825541129) (lf 7379400274593406222360) (lf 3825541129) (lf 3825541129)) (node (lf 16443416773) (lf 16577495108) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 882802289357127728) (lf 1040503) (lf 1040503)) (lf 116561319952468)))) (node (node (node (node (lf 1204359) (lf 1026927927625547800) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 9297915703657241051164) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430052505) (lf 135805524607056) (lf 14430052505) (lf 14430052505)) (node (lf 16980599003) (lf 122058944790596) (lf 16980599003) (lf 16980599003))) (node (node (lf 9961593105863866925062) (lf 1008913530995081268) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825639449) (lf 8412616109902717845544) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862863) (lf 8707863076682223829000) (lf 140202833862863) (lf 140202833862863)) (lf 141304359002305)) (node (node (lf 981871590655615122) (lf 131956831969382) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 9150593972437638709312) (lf 12819325087) (lf 12819325087)) (node (lf 8121016393) (lf 1062934181702746126) (lf 8121016393) (lf 8121016393)) (lf 3211553)) (node (node (lf 88521357598865) (lf 1035930178541109306) (lf 88521357598865) (lf 88521357598865)) (node (lf 1794255) (lf 1112477078286237708) (lf 1794255) (lf 1794255)) (node (lf 1153054011731837104) (lf 130852219371546) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3178861))) (node (node (node (lf 1613957) (lf 1008913529384468508) (lf 1613957) (lf 1613957)) (node (lf 106114751783081) (lf 1080969474154692636) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253129368) (lf 693629111150690312) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224768237) (lf 14764703824) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 945853788618670227) (lf 900827140743299136) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 693631313797922828) (lf 70925010313297) (lf 70925010313297)) (lf 141303419248833)) (node (node (lf 88521223397517) (lf 900805697045331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248559295) (lf 1080989268317077576) (lf 17248559295) (lf 17248559295)) (node (lf 16846282987) (lf 13153894414) (lf 16846282987) (lf 16846282987)) (lf 3424567)) (node (node (lf 8265006124671624773784) (lf 1144024266179592264) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449862223) (lf 120958292295694) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 792721500716531744) (lf 2023635) (lf 2023635)) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 131954482855966) (lf 84122371432583) (lf 84122371432583)) (node (lf 434227) (lf 9298185919634883772444) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 9445426594857286320136) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131228) (lf 1062970465587003472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 131954818703432) (lf 10268893331) (lf 10268893331)) (node (lf 12953542837) (lf 1117009263874179116) (lf 12953542837) (lf 12953542837)) (node (lf 17248821409) (lf 8781442889593360089100) (lf 17248821409) (lf 17248821409)) (lf 3227913)) (node (node (lf 34636831121423) (lf 1116979578671136798) (lf 34636831121423) (lf 34636831121423)) (node (lf 1728707) (lf 1144046260975550548) (lf 1728707) (lf 1728707)) (node (lf 132507057823949) (lf 140746078945294) (lf 132507057823949) (lf 132507057823949)) (lf 3195205)) (node (node (lf 6912548903) (lf 1135030261064368224) (lf 6912548903) (lf 6912548903)) (node (lf 14698569875) (lf 135800021450778) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 999887084515360800) (lf 16980582645) (lf 16980582645)) (lf 3539327))) (node (node (node (lf 7379454317793767399556) (lf 109964249595948) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564857) (lf 1080987066475216926) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 8781532959386884407304) (lf 139103053717661) (lf 139103053717661)) (lf 9445881518900173848766)) (node (node (lf 10805780631) (lf 1117010368419266646) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 1080987067548958766) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 1062926485121794060) (lf 134706081079493) (lf 134706081079493)) (lf 3277077)) (node (node (lf 1318945) (lf 123154966773804) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1144052859924365436) (lf 5436416069) (lf 5436416069)) (node (lf 132507192058031) (lf 792718202181648410) (lf 132507192058031) (lf 132507192058031)) (lf 3424599)) (node (node (lf 97318121824393) (lf 7379508360984463310872) (lf 97318121824393) (lf 97318121824393)) (node (lf 12618104422856248672278) (lf 655411) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089207) (lf 11811815472) (lf 2089207) (lf 2089207)) (lf 126456924602470))))) (node (node (node (node (node (lf 155653) (lf 138551552508028) (lf 155653) (lf 155653)) (node (lf 828759099802173576) (lf 8264852999531353325596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14967038103) (lf 16577691740) (lf 14967038103) (lf 14967038103)) (node (lf 17249018101) (lf 140749300564016) (lf 17249018101) (lf 17249018101))) (node (node (lf 1206980094170578948) (lf 878300895061114926) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466535) (lf 1117024659587399710) (lf 1466535) (lf 1466535)) (node (lf 9298154428528259072156) (lf 129751499767816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841345)) (node (node (lf 12416393353) (lf 131956428505099) (lf 12416393353) (lf 12416393353)) (node (lf 4228341807) (lf 1135039059573309492) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 8781641047976964751372) (lf 1892455) (lf 1892455)) (lf 3522841)) (node (node (lf 53328528793625) (lf 139647641436204) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490487432) (lf 882803942382665736) (lf 13490487432) (lf 13490487432)) (node (lf 9372026984762366017742) (lf 107762474844186) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244381))) (node (node (node (lf 872488965) (lf 1135014318682636312) (lf 872488965) (lf 872488965)) (node (lf 131404458762415) (lf 1134992876326191132) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711852233) (lf 1153057309192093790) (lf 16711852233) (lf 16711852233)) (node (lf 16846119099) (lf 999906875724660804) (lf 16846119099) (lf 16846119099))) (node (node (lf 97317584773257) (lf 1135014320561684532) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825541145) (lf 1080980470076440616) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194654) (lf 792710503452491788) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904001)) (node (node (lf 2214830107) (lf 138554572824700) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 1144046259633373248) (lf 1581121) (lf 1581121)) (node (lf 6778593321) (lf 87966299193358) (lf 6778593321) (lf 6778593321)) (lf 3457321)) (node (node (lf 88521223381137) (lf 1008911879311720512) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053962173398220994) (lf 98415686582284) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1007733) (lf 1071941381092147226) (lf 1007733) (lf 1007733)) (lf 3309935))) (node (node (node (lf 1543626759) (lf 1135014318951071772) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849681) (lf 9150485866255372320796) (lf 132503030849681) (lf 132503030849681)) (node (lf 8255152219) (lf 990866690986328072) (lf 8255152219) (lf 8255152219)) (node (lf 16980599005) (lf 122060555403356) (lf 16980599005) (lf 16980599005))) (node (node (lf 5704458245) (lf 1035935129564659776) (lf 5704458245) (lf 5704458245)) (node (lf 1414197357364863026) (lf 1144016568389681196) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12987084341976450596896) (lf 7231844329804901122060) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770504547611443392)) (node (node (lf 14832345243) (lf 1116978479159509020) (lf 14832345243) (lf 14832345243)) (node (lf 12953460897) (lf 9371981927318366765128) (lf 12953460897) (lf 12953460897)) (node (lf 68726792478821) (lf 1071964470836232206) (lf 68726792478821) (lf 68726792478821)) (lf 3440955)) (node (node (lf 12148088965) (lf 1135023663994601556) (lf 12148088965) (lf 12148088965)) (node (lf 1513262256791076936) (lf 130853897093134) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 882793493264105504) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 878300894658461736) (lf 84122371432581) (lf 84122371432581)) (node (lf 1532083) (lf 1135039057962696732) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 8707583853505326350344) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138711704186634616894) (lf 1153043558988234832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 16980074653) (lf 131956831207468) (lf 16980074653) (lf 16980074653)) (node (lf 15504023779) (lf 8707745985290935238668) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 105014166282395) (lf 900812294115098664) (lf 105014166282395) (lf 105014166282395)) (node (lf 11953868501719538221060) (lf 9298276029010826690656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1080994218402152652) (lf 1071978764487606286) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162443)) (node (node (lf 11745419399) (lf 1135033559599251558) (lf 11745419399) (lf 11745419399)) (node (lf 7852499029) (lf 98417028759584) (lf 7852499029) (lf 7852499029)) (node (lf 16980549845) (lf 8707854082677108604960) (lf 16980549845) (lf 16980549845)) (lf 107213659177000)))) (node (node (node (node (lf 286727) (lf 878294296514854936) (lf 286727) (lf 286727)) (node (lf 1917114) (lf 6862945485923151052828) (lf 1917114) (lf 1917114)) (node (lf 14430150857) (lf 16577822828) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 8191345257408394657840) (lf 2056315) (lf 2056315))) (node (node (lf 85771571798148) (lf 131954482987054) (lf 85771571798148) (lf 85771571798148)) (node (lf 2023615) (lf 131952669982760) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 999873890375827464) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 50029859676187) (lf 1135030264486920288) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 1080990366889197626) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846502) (lf 9445732841830971326476) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 53330676293661) (lf 900818891184865332) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 135798813491208) (lf 876635) (lf 876635)) (node (lf 9372026984762097385646) (lf 8707745992987516633114) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 878294296783290396) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1080959578549895196) (lf 1450033) (lf 1450033)) (node (lf 15101141145) (lf 76974940848136) (lf 15101141145) (lf 15101141145)) (node (lf 70926889492573) (lf 8191345268403510935620) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 96767761850504) (lf 954870335869190202) (lf 96767761850504) (lf 96767761850504)) (node (lf 12416622761) (lf 1080989266169593896) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 990868890009583628) (lf 1843297) (lf 1843297)) (lf 141304224751809)) (node (node (lf 6241361947) (lf 1144052856904466556) (lf 6241361947) (lf 6241361947)) (node (lf 11806492703664705568816) (lf 1080980472223924296) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315742819) (lf 1071944679626637326) (lf 7315742819) (lf 7315742819)) (lf 3309873)) (node (node (lf 123708011454621) (lf 1144019868133081152) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906611405) (lf 135800021008398) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 9445723842328297963546) (lf 2023669) (lf 2023669)) (lf 3424627))) (node (node (node (lf 91269532549255) (lf 878307491057238046) (lf 91269532549255) (lf 91269532549255)) (node (lf 132504104607889) (lf 1080980469271134236) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967087323) (lf 7231817306008113594376) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653533) (lf 129757271130206) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046451145162756) (lf 1135014321366990912) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819325083) (lf 1144019866924613676) (lf 12819325083) (lf 12819325083)) (node (lf 123710025212065) (lf 8707583855704349605900) (lf 123710025212065) (lf 123710025212065)) (lf 3227907)) (node (node (lf 14832345229) (lf 86871082631198) (lf 14832345229) (lf 14832345229)) (node (lf 141300197695649) (lf 9372062992111659581512) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639370194860933164) (lf 14898937870) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3350935)) (node (node (lf 12080971908) (lf 131955757809750) (lf 12080971908) (lf 12080971908)) (node (lf 184724396580936) (lf 882803943590625306) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121131093) (lf 10738073632) (lf 8121131093) (lf 8121131093)) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 1008913530189774888) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515701) (lf 1080956280149180446) (lf 1515701) (lf 1515701)) (node (lf 68725718556701) (lf 792708306576998408) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358887647) (lf 9445732885811436437596) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 1117009268907638868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980025501) (lf 1135043453861691436) (lf 16980025501) (lf 16980025501)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 122608365592731) (lf 1116985076229275688) (lf 122608365592731) (lf 122608365592731)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1153052355081388046) (lf 1957999) (lf 1957999)) (lf 3178833)) (node (node (lf 1384489) (lf 1135043455203901560) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 12013928496) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 9445732852826087604256) (lf 16443416757) (lf 16443416757)) (lf 107214867136570)))) (node (node (node (node (lf 1106053) (lf 900827138058944536) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 8486258964412544385052) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 135804450734160) (lf 16711950551) (lf 16711950551)) (node (lf 8523833403) (lf 8781650074967428808752) (lf 8523833403) (lf 8523833403))) (node (node (lf 112160656171140) (lf 900827139937992756) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361316282518) (lf 8265006128515753967656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 8191345235418162102280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002361)) (node (node (lf 85232590957988797898440714) (lf 1117018065000661092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 8121016421) (lf 882790193923571726) (lf 8121016421) (lf 8121016421)) (lf 3440927)) (node (node (lf 10625756967207516209176) (lf 963872584503050298) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1794253) (lf 98415686041612) (lf 1794253) (lf 1794253)) (node (lf 141303419363505) (lf 120956614574106) (lf 141303419363505) (lf 141303419363505)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 900827138327379996) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 1080966175619760156) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008923978503880856) (lf 8707493781512778776584) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020102025499227553884) (lf 8707863109667572662340) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10403111059) (lf 131954483085370) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 1117024660258488360) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 5903651734897633214476) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250849)) (node (node (lf 51129505521677) (lf 85771571003420) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664302850080) (lf 9298167929425630068808) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 16846266603) (lf 990888681219162126) (lf 16846266603) (lf 16846266603)) (lf 3522869)) (node (node (lf 123708011454609) (lf 131954818285640) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 1466382) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 9445804907121590779930) (lf 2007219) (lf 2007219)) (lf 3375481))) (node (node (node (lf 9740205152082650513412) (lf 1008913529518686238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1080969475564880016) (lf 1080987066340999196) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967070931) (lf 8191047997842755108872) (lf 14967070931) (lf 14967070931)) (node (lf 16980549869) (lf 140753327095916) (lf 16980549869) (lf 16980549869))) (node (node (lf 2080579607) (lf 1008916280780783688) (lf 2080579607) (lf 2080579607)) (node (lf 16845856923) (lf 1144024264971190316) (lf 16845856923) (lf 16845856923)) (node (lf 17248821469) (lf 96766418878476) (lf 17248821469) (lf 17248821469)) (lf 3383707)) (node (node (lf 34636831121435) (lf 1008893187614048286) (lf 34636831121435) (lf 34636831121435)) (node (lf 680003) (lf 1080990368634028116) (lf 680003) (lf 680003)) (node (lf 139104396091627) (lf 120952453726222) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 15302295684) (lf 1026943870007279712) (lf 15302295684) (lf 15302295684)) (node (lf 14295916691) (lf 16577151002) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 130852622024736) (lf 8389566517) (lf 8389566517)) (lf 3408255))) (node (node (node (lf 7379454313395251101828) (lf 1116999921246863400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 516119) (lf 1144001175226777630) (lf 516119) (lf 516119)) (node (lf 12839492372788973043740) (lf 882780299124572168) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106334)) (node (node (lf 3825475609) (lf 1026938375871692886) (lf 3825475609) (lf 3825475609)) (node (lf 138551351525532) (lf 1080969475362652206) (lf 138551351525532) (lf 138551351525532)) (node (lf 130307497681093) (lf 140746884644876) (lf 130307497681093) (lf 130307497681093)) (lf 3178773)) (node (node (lf 999903581619609754) (lf 109960827043884) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670170696942895236) (lf 1135039062928752742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538449985582) (lf 8117288053041151606810) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293521)) (node (node (lf 10920724719606218145800) (lf 1080949682676662296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 134705007206597) (lf 107764152664132) (lf 134705007206597) (lf 134705007206597)) (node (lf 974951) (lf 8117450194722365145136) (lf 974951) (lf 974951)) (lf 117660831580246)))) (node (node (node (node (lf 1597575) (lf 1035935126880305176) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 9371702679952213475356) (lf 11879702695) (lf 11879702695)) (node (lf 16711868569) (lf 140749501890640) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 9961593105864873598986) (lf 1026927929504596020) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639541) (lf 8486403086197690269736) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 8781650052977196253192) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969585)) (node (node (lf 981886983952629915) (lf 1117019164512288870) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 9298167925027583557696) (lf 17114325179) (lf 17114325179)) (node (lf 8121016361) (lf 1071941381091704846) (lf 8121016361) (lf 8121016361)) (lf 3277089)) (node (node (lf 106113677910169) (lf 131953878761530) (lf 106113677910169) (lf 106113677910169)) (node (lf 1925327) (lf 882803942651101196) (lf 1925327) (lf 1925327)) (node (lf 132507124990128) (lf 140747824168986) (lf 132507124990128) (lf 132507124990128)) (lf 3195245))) (node (node (node (lf 1105927) (lf 1026927927893983260) (lf 1105927) (lf 1105927)) (node (lf 97318524493969) (lf 7822320292945868685340) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867118911640) (lf 720650709317566472) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224768221) (lf 14898937936) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 5704458259) (lf 954870336271843392) (lf 5704458259) (lf 5704458259)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 8117261023746805940236) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506747171700960)) (node (node (lf 10805813403) (lf 954848892573876252) (lf 10805813403) (lf 10805813403)) (node (lf 106115691323553) (lf 9150611991234194735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958123) (lf 107757508788238) (lf 1958123) (lf 1958123)) (lf 3473719)) (node (node (lf 8265006124671624773776) (lf 1008922874427998292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989263) (lf 122057803939854) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 8117360113933724549152) (lf 2056419) (lf 2056419)) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 1116999920575774750) (lf 92918464454791) (lf 92918464454791)) (node (lf 483379) (lf 9371972895929856196636) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 87970057289736) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 1071977664975962192) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 1117002671837872200) (lf 10671562903) (lf 10671562903)) (node (lf 12953542813) (lf 1144030862041055276) (lf 12953542813) (lf 12953542813)) (node (lf 1153045214564941984) (lf 107761535320076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217)) (node (node (lf 52229017165839) (lf 1134993977180651550) (lf 52229017165839) (lf 52229017165839)) (node (lf 1859779) (lf 1080987070233313366) (lf 1859779) (lf 1859779)) (node (lf 139104396091597) (lf 999920069864292366) (lf 139104396091597) (lf 139104396091597)) (lf 3227973)) (node (node (lf 3154436131) (lf 1144037460319125600) (lf 3154436131) (lf 3154436131)) (node (lf 8043744303020015894674) (lf 1112511164086730778) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 1062937480238071840) (lf 16712114405) (lf 16712114405)) (lf 107212585435160))) (node (node (node (lf 106507) (lf 126456924258348) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 1080989265498505246) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344076) (lf 9445615746041636225032) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9408965512754617893054)) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 4362592315) (lf 1135039059170656302) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 1071933684510752780) (lf 16443613413) (lf 16443613413)) (lf 3326229)) (node (node (lf 18144022470681) (lf 125353990062124) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120437257) (lf 806221308240166920) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735759) (lf 8117360110635189665818) (lf 140203907735759) (lf 140203907735759)) (lf 3490135)) (node (node (lf 12416589993) (lf 9150395792063801491480) (lf 12416589993) (lf 12416589993)) (node (lf 1540295949585891350) (lf 1466448) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2023655) (lf 120958090969136) (lf 2023655) (lf 2023655)) (lf 16107307019))))) (node (node (node (node (node (lf 548869) (lf 139651064135806) (lf 548869) (lf 548869)) (node (lf 1523886) (lf 8412426952121298173980) (lf 1523886) (lf 1523886)) (node (lf 122609976631447) (lf 14899634270) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114361) (lf 990888681219424304) (lf 16712114361) (lf 16712114361))) (node (node (lf 1206988890263601156) (lf 878307492130979886) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466519) (lf 1135039058096914462) (lf 1466519) (lf 1466519)) (node (lf 9298167940976408625308) (lf 130851011411976) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808609)) (node (node (lf 828750302635278472) (lf 131956428505155) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341791) (lf 9371846811632964010042) (lf 4228341791) (lf 4228341791)) (node (lf 7449927779) (lf 9445723834631716569100) (lf 7449927779) (lf 7449927779)) (lf 3162395)) (node (node (lf 53330676293663) (lf 837765197866680366) (lf 53330676293663) (lf 53330676293663)) (node (lf 745551) (lf 12013600776) (lf 745551) (lf 745551)) (node (lf 9372026984762366017710) (lf 882790194729222170) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3277149))) (node (node (node (lf 73733) (lf 1144021517937393688) (lf 73733) (lf 73733)) (node (lf 16040452263) (lf 1144000075715149852) (lf 16040452263) (lf 16040452263)) (node (lf 14295834777) (lf 630578715562180616) (lf 14295834777) (lf 14295834777)) (node (lf 9372081034554964132026) (lf 1062957271447371844) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87970662154376) (lf 1144021519816441908) (lf 87970662154376) (lf 87970662154376)) (node (lf 8120639529) (lf 1080987067146305576) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161129118) (lf 882782497342078988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358772929)) (node (node (lf 18143888236557) (lf 139654084452478) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862583841) (lf 9298276011418640646208) (lf 70922862583841) (lf 70922862583841)) (node (lf 8120770601) (lf 990879885126008846) (lf 8120770601) (lf 8120770601)) (lf 3375405)) (node (node (lf 106113677893785) (lf 131954281414720) (lf 106113677893785) (lf 106113677893785)) (node (lf 14832738501) (lf 135799081926668) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 1153006175592775706) (lf 958547) (lf 958547)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1144021518205829148) (lf 2617368583) (lf 2617368583)) (node (lf 106114751733905) (lf 9298059818845317169180) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869851) (lf 1062924286097997832) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 129757136912476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704687641) (lf 131954280783936) (lf 5704687641) (lf 5704687641)) (node (lf 11585104751532957909018) (lf 131954280759340) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976316379168) (lf 87970325725196) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9482761497348356702400)) (node (node (lf 10805813389) (lf 1134992877669023772) (lf 10805813389) (lf 10805813389)) (node (lf 17248559281) (lf 1117024662405972040) (lf 17248559281) (lf 17248559281)) (node (lf 68726792478765) (lf 1153029265336860686) (lf 68726792478765) (lf 68726792478765)) (lf 3473723)) (node (node (lf 15369412777) (lf 1144030863249358932) (lf 15369412777) (lf 15369412777)) (node (lf 1513262256791076936) (lf 140749501890574) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 8117450185926272122912) (lf 2007157) (lf 2007157)) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 878307491728326696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466515) (lf 1144046257217454108) (lf 1466515) (lf 1466515)) (node (lf 68725987057749) (lf 8781370829800298774536) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985967) (lf 1071986461069115472) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671546503) (lf 1026937276360065108) (lf 10671546503) (lf 10671546503)) (node (lf 12953493661) (lf 136355548954668) (lf 12953493661) (lf 12953493661)) (node (lf 15772459235) (lf 8781532961585907662860) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 122606352326811) (lf 954855489643642920) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940559313576148996) (lf 9372063005305799114848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399416012) (lf 1153043558988234766) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3195211)) (node (node (lf 15503581351) (lf 136355549151352) (lf 15503581351) (lf 15503581351)) (node (lf 7852433477) (lf 135800424103968) (lf 7852433477) (lf 7852433477)) (node (lf 16980549813) (lf 8781641058972081029152) (lf 16980549813) (lf 16980549813)) (lf 13087408172)))) (node (node (node (node (lf 548871) (lf 878300893584719896) (lf 548871) (lf 548871)) (node (lf 15704998062) (lf 7084306414808068325404) (lf 15704998062) (lf 15704998062)) (node (lf 16711868629) (lf 16577839214) (lf 16711868629) (lf 16711868629)) (node (lf 8523849851) (lf 8707854091473201627184) (lf 8523849851) (lf 8523849851))) (node (node (lf 918820095555379332) (lf 1116999921649516590) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1368215) (lf 1134999473395957800) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 1062924286098538504) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 85231410240267290920763402) (lf 1144037463741677664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523341855) (lf 1117024661466447930) (lf 8523341855) (lf 8523341855)) (node (lf 135255434215590) (lf 9445795892225754628108) (lf 135255434215590) (lf 135255434215590)) (lf 3326235)) (node (node (lf 53330676293657) (lf 131953476108340) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175328519692063621130) (lf 990890333439754248) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372022478413690945710) (lf 8781532969282489057306) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342687))) (node (node (node (lf 565253) (lf 878300893853155356) (lf 565253) (lf 565253)) (node (lf 26941189365801) (lf 9150368772665060474908) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711950489) (lf 630578719991365640) (lf 16711950489) (lf 16711950489)) (node (lf 68727329366109) (lf 8707854102468317904964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 792721505079361672) (lf 963877535123947578) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416622745) (lf 9150611973642008690728) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 999876089398542348) (lf 53332690051153) (lf 53332690051153)) (lf 141304224686305)) (node (node (lf 51129237069837) (lf 131951597060120) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 9298113886230101524552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 882802288551657486) (lf 8255283307) (lf 8255283307)) (lf 3375413)) (node (node (lf 106113677861009) (lf 963880281084444744) (lf 106113677861009) (lf 106113677861009)) (node (lf 14832738445) (lf 135800423710734) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 8707863086577828479002) (lf 2056437) (lf 2056437)) (lf 3506547))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 864788446912512144) (lf 9150539909450900865052) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14832853203) (lf 84671522357256) (lf 14832853203) (lf 14832853203)) (node (lf 17249050861) (lf 130856782774366) (lf 17249050861) (lf 17249050861))) (node (node (lf 10182981059645553180690) (lf 1144021520621748288) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16845889723) (lf 963880277192015916) (lf 16845889723) (lf 16845889723)) (node (lf 17248821471) (lf 8781370831999322030092) (lf 17248821471) (lf 17248821471)) (lf 3252619)) (node (node (lf 990879889489084556) (lf 837756401773658142) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197630113) (lf 9372081006510169096264) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399517228) (lf 15838576654) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3375425)) (node (node (lf 15302295720) (lf 1117010364996714582) (lf 15302295720) (lf 15302295720)) (node (lf 5839167571) (lf 1112496870435356698) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 120957017227296) (lf 8121131061) (lf 8121131061)) (lf 3539325))) (node (node (node (lf 110512261243017) (lf 1026927928699289640) (lf 110512261243017) (lf 110512261243017)) (node (lf 2007221) (lf 954849988058644510) (lf 2007221) (lf 2007221)) (node (lf 12839492374438441861204) (lf 8117360100739585015816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358756543) (lf 9445795936206219739228) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 105565599989916) (lf 1144050653250650156) (lf 105565599989916) (lf 105565599989916)) (node (lf 6778806341) (lf 122055186694156) (lf 6778806341) (lf 6778806341)) (lf 3260687)) (node (node (lf 855771900802187414) (lf 1134999474738790440) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412670172896167502018) (lf 1117024664285020260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438291503) (lf 7231844337501482516506) (lf 69826438291503) (lf 69826438291503)) (lf 3211601)) (node (node (lf 2751782921) (lf 1144050654458658936) (lf 2751782921) (lf 2751782921)) (node (lf 14832804037) (lf 13153894451) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 9445804910420125663264) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 107215269789760)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 1080956280014962716) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255833) (lf 135804584968272) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 13153992772) (lf 17114833147) (lf 17114833147))) (node (node (lf 9961448981879698046982) (lf 954870335466537012) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515577) (lf 9150449844055423057960) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8707854069482969071624) (lf 140202833862875) (lf 140202833862875)) (lf 141304359002353)) (node (node (lf 102815008792731) (lf 1135032463510175844) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (node (lf 6913040457) (lf 10334978062) (lf 6913040457) (lf 6913040457)) (lf 3490079)) (node (node (lf 88521357631633) (lf 1008908580776837178) (lf 88521357631633) (lf 88521357631633)) (node (lf 1925325) (lf 806229005090111500) (lf 1925325) (lf 1925325)) (node (lf 141303419347121) (lf 122056126218266) (lf 141303419347121) (lf 141303419347121)) (lf 3539297))) (node (node (node (lf 1155205) (lf 954870333855924252) (lf 1155205) (lf 1155205)) (node (lf 1369121227842879528) (lf 9150422815860589019164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117015867253227672) (lf 8781280757807751200776) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14020088513050675347548) (lf 8781650085962545086532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161207443) (lf 1116999922454822970) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1135039058768003112) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 7231817308207136849932) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250817)) (node (node (lf 6241361933) (lf 783712106733486108) (lf 6241361933) (lf 6241361933)) (node (lf 12953575601) (lf 9371954905720602493000) (lf 12953575601) (lf 12953575601)) (node (lf 1941739) (lf 1062946276330831886) (lf 1941739) (lf 1941739)) (lf 3359031)) (node (node (lf 7084274890716363292816) (lf 1117002668415320136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7449747535) (lf 2023438) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7231916398394055458848) (lf 2056439) (lf 2056439)) (lf 3408249))) (node (node (node (lf 9740205152083657170950) (lf 1026927928028200990) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8855301943827497287824) (lf 1080989265364287516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846151899) (lf 8707556831907562078216) (lf 16846151899) (lf 16846151899)) (node (lf 16980549853) (lf 140753461313646) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838675991) (lf 1026930679290298440) (lf 5838675991) (lf 5838675991)) (node (lf 12819325083) (lf 963886874261880876) (lf 12819325083) (lf 12819325083)) (node (lf 15101304993) (lf 8117360102938608271372) (lf 15101304993) (lf 15101304993)) (lf 3178761)) (node (node (lf 52229017165851) (lf 1026907586123563038) (lf 52229017165851) (lf 52229017165851)) (node (lf 811075) (lf 1117024663211278420) (lf 811075) (lf 811075)) (node (lf 139104127639781) (lf 129749620490254) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)) (node (node (lf 1368103) (lf 131956428898400) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 84667764465690) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 140748226822176) (lf 7852564565) (lf 7852564565)) (lf 3441023))) (node (node (node (lf 7379454317793297612932) (lf 1135014319756378152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123072213014) (lf 1080973872335487006) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441811996) (lf 8117450172732132589576) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106302)) (node (node (lf 10330428900450345598984) (lf 1035945575126450262) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138550948823196) (lf 9371846805035894243374) (lf 138550948823196) (lf 138550948823196)) (node (lf 15906676963) (lf 990868890010124300) (lf 15906676963) (lf 15906676963)) (lf 3195157)) (node (node (lf 999903581619609750) (lf 116557896908844) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670172895966150788) (lf 1135043461646352504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735787) (lf 7231916395095520575514) (lf 140203907735787) (lf 140203907735787)) (lf 3342673)) (node (node (lf 11879653543) (lf 131951596240920) (lf 11879653543) (lf 11879653543)) (node (lf 1098999269653364932) (lf 135802840023108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974935) (lf 8191237171017337569328) (lf 974935) (lf 974935)) (lf 123158389719136)))) (node (node (node (node (lf 1597587) (lf 131951596429336) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 837755296490553372) (lf 12819243183) (lf 12819243183)) (node (lf 15101239497) (lf 140754065293392) (lf 15101239497) (lf 15101239497)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520417976457) (lf 1035935128759353396) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543145) (lf 1080973873006575656) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 9445795890026731372552) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969569)) (node (node (lf 981886983818403986) (lf 1135033563021803622) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 9371954901322555981888) (lf 12819226783) (lf 12819226783)) (node (lf 6912811049) (lf 792721498568917006) (lf 6912811049) (lf 6912811049)) (lf 3326241)) (node (node (lf 106113677910161) (lf 1116994971833925690) (lf 106113677910161) (lf 106113677910161)) (node (lf 1794243) (lf 9395658764) (lf 1794243) (lf 1794243)) (node (lf 1153054011731837104) (lf 990876586591518746) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 1035935127148740636) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849705) (lf 8412616103305648078876) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 882780298318823432) (lf 1794139) (lf 1794139)) (node (lf 17249050875) (lf 15838576720) (lf 17249050875) (lf 17249050875))) (node (node (lf 5704491027) (lf 963877535526600768) (lf 5704491027) (lf 5704491027)) (node (lf 9150449853405299277976) (lf 954865381221548076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313249) (lf 8781343810401557757964) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171700928)) (node (node (lf 121506840682651) (lf 1008892088102420508) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744801) (lf 9371972920119112007752) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925347) (lf 990899676335603726) (lf 1925347) (lf 1925347)) (lf 3506487)) (node (node (lf 8265006124671624741008) (lf 1026937272937513044) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731087) (lf 135804584968206) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 8707655924293503942688) (lf 2056403) (lf 2056403)) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 1135014319085289502) (lf 110510650499207) (lf 110510650499207)) (node (lf 417827) (lf 1080990364875931676) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 720650712538939400) (lf 1810525) (lf 1810525)) (node (lf 70927023726687) (lf 1153042459476590672) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10268893319) (lf 1135017070347386952) (lf 10268893319) (lf 10268893319)) (node (lf 16980123835) (lf 1117010363385823276) (lf 16980123835) (lf 16980123835)) (node (lf 1859683) (lf 882782498147827724) (lf 1859683) (lf 1859683)) (lf 3178765)) (node (node (lf 52228882915343) (lf 1144001176435408926) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 1117024664016584800) (lf 1613893) (lf 1613893)) (node (lf 139104127590605) (lf 1062970465587003406) (lf 139104127590605) (lf 139104127590605)) (lf 3260741)) (node (node (lf 6912598055) (lf 1117018061578109028) (lf 6912598055) (lf 6912598055)) (node (lf 1744981) (lf 1112518860668239898) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 1071944679627030560) (lf 16712114389) (lf 16712114389)) (lf 85771571191836))) (node (node (node (lf 122891) (lf 16106676268) (lf 122891) (lf 122891)) (node (lf 1515671) (lf 9150611968144450551838) (lf 1515671) (lf 1515671)) (node (lf 8265136760400524181660) (lf 9127460872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2105473)) (node (node (lf 101715631349897) (lf 1144031966183538774) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592303) (lf 8412580087702768582708) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 1152998479011381260) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 35736342749213) (lf 16107307052) (lf 35736342749213) (lf 35736342749213)) (node (lf 4899512329) (lf 98415417606152) (lf 4899512329) (lf 4899512329)) (node (lf 140203907735727) (lf 8191147086930162090010) (lf 140203907735727) (lf 140203907735727)) (lf 3490139)) (node (node (lf 11879653513) (lf 1080973871932833816) (lf 11879653513) (lf 11879653513)) (node (lf 1540295950055694358) (lf 974928) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 2023639) (lf 122057602613296) (lf 2023639) (lf 2023639)) (lf 16107307075))))))
set_option maxRecDepth 524288 in
private def p29119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27f233ec5fb0cf919de2fd867687bb0d6c1ee437186b20dc233dc5fb0cf502ee13380ba8a1f17f428745138bfa144a285c5fd0a1517662ec8e788a1b17f428645118bfa1442275c35d09d50dbe1ac836e86ef0d641bb437586b20dd21b9c35906e510262ff840887eb0d641fa4faf8d523b9273fc3591cfd3eb61ef847e9e5f01f47974fab8eb61b621fac03b074e0fd428083769f53135c3d24f8b88a23e2a7a7c4ed03a11e961d38f4e8f1b1e343d24fa7874e0d641f783769f4b00d41d3835907de0e0c1b8434b86963e627d1c61d04193e8603f86d90dda014c04c80ef02a206e27ccc0491f31095e19e822504ad3e7e05183af0292024a7cec0331f3707fc0e84a97814a2a5a7c8c09f1f213e6602582949f2f14ac2ba4f9589da154a760c3a701463b027c9cf8d0b313e461d781490062023a54bc10103fe01e236ec74d0db901ee09f8a9680f301e400a807a9f1f0d641d383ef00760dc27c6c53d1e413a6e13b85ab1d361ce27c5c44f0b891c263e287089f1314fc1074f878db21b863e286e0957b0d6c1d24abb86b200ec1b947a39182233c34388ca8f0f1e1c3d1875e9553188433c45bd95762aa43438abc8a7716f429d850f0b1d26964d689a50d0e26a27c2c4bf08e51c1e38380cd0f861bd27c1c5410b893e0610a8f3c9efb08547a2438b87160e1c7be4f7f827e369a7bec0b302293dee05880ef01951eae3d585aa8e2f1e5438b46cf805a13cc36746f78f061dba254c359095101663e286f680af016400080569ef30fd41f685388df31ecc37c4f77805600bc66e4f758e0e1f0c3ac477b8f761dea7b9c5411ee314fc2e24f6f8e0e1f0c38c4f498cda3d22787c44d1e1d1c7e3a6871e8a7314ec29c85c49e9b0e047a64f6d842a083a7b5cf1f1c7a0ef46a44f6986b200d41c183729ecf3d9472083bb1c793d961db83b51c9d3cee0b38f3a9ec713b413481d49ec3007c1d24f5f858208327aec45902393ca62698f289eb719cc2534f598cda162a7abc03701293d561ae85c49ea7005c08f4f51806e0732374c74d0dd13d3e1f7847e9df70e2c1c38efa8e3b1e8c38e47838f8a1e0a7a6c1f100a93d2e29e83a49e93133c2534f47889a19b426584a69e8b14f41044f4387020f327a0c0251e6d3cfe1608f3d8a7a083a79dc45902353ce601280869e6f0e247464f35872a0e44799c5ff0bf61282798c14b03813cbe04386df0f861c1c0958efa9e5b009402a4f2b85a20472791c1271e463c52386c7a30e193ca633684a69e4f00d403b4f258c7e192c2e24f238dbe1f0c3838efa9e4308841044e8d9d1a021a78fc3b5077235321a6c33f069a0a5278ec26700413a36746854e9d5f00940f88eae9e371b1c2bf86c08e5b1e343964f198eee1e241e3838708e13bd60168ef49e2f0ec404a4ea5875a3a9278ac07d005604c4042479f897a0f322bec78d0f3d12a601d8374894b12a41cd84a48aef15f42bb83a49daf17ec18e8ed68cf317ec33c4f13806a0e0c1ba4f1180a61bae37587c30dad3c3e26684828ed71dac1c74f0d8eb61dba785c3c71e131ba43a687768db71ecc36d479d8f8a1e72783c43b086a1a74782c5df0c153c0e18b86a506a10b1e12e810b058d3c0612e82c68fa31f4c3e8460b8bf20aec3054eff8892057c0884efd85160d4277dc0b302213be677980868eb71f143ad4ef79d221b7a77ac08506ca3bce374874d0ec51d563aa87570f9d1cce3dd87328e831f4c3a04ef183c6143a195c75106550ff606c83cf07f912662fd84990cf20a2c2044eef8bf2182a776c10100e53b4e2fc8ed29dd704040dd4ee987d21712773c5e30ab2196a772c5f905763b4a39ac3210b111b4e36987349dc717ec30b86749adf04b46b74edb8bfa3b6a3dec7530f731eec3dc47258e4a1e9c3de41758e621eda0b8c171051605d265ac12d19693b8636987549dbf13942814ed59daa03da380c7bb0e013b762fc85dd1db609f430547a98bf21784158860a8dab1b543d485aa9db713942874ed98ea21cc63e587309daf188c33c47378daa1cdc13b4ed58e021eec3a94ed38bb6182a768c6170b893b3e3a7832a9d9b040403b470381da0a52368c6d10e053b2e13285fb0c461712182c3051d93184c16247798fa61de2763c6170ced3b1629b8208953303343af86fb8f461bea54bc45302352a5654c8a950d0e2a5a761cb2116ee1a145bc4ec1829200e40474ebf8bd2140a75ec6a7062e19e275dc2b904093ae61d88eb7806e02423aec7b30eb90ffe2fb83fe9cff00e473f4eb580720eac04847298f4e1ca2759c1e30a213ac60f384e50a193abe043872b846e1b843e2872a9d5b0d4c279802906cd1b3e04386e30d9e1d741b34eab89e61532754c6e51d4f1e8c3c34ea58a6e0e92751c4550b890b36166816502313a8610b809a9d3f11641d2408780fa021a04dc07f01353a7615a83509d371f2c3d5426b84d61cbe13b872f0fa61cda74cc0f303213a1619186171d093a5e36f8e958f861baa749c0f905293a463e187069d1f1c243e286ec9d1b1e7c3c686e684e709cc13a832e9d17119c2e986329d130bf4162c25d05893a1e1e783fa9d0b17ec24e86990cf13a0e2fe81e305293a060e480209cff0eac1b9451383ce144a73ec517168d2bfe14e82a315fd39ee20480e1087939e614c8e7784b609aa73ac299065927f614c82a113f9) (ReplayFast.packedGroup 6 0x3af259ec68506060cba59cc5790cf52a86180832e953b15dc33b4a9b96722a8454e851515352ce659e85230a3a2ce259ecb430a322cf2863c301218b1a3c151860321871ef419750c18ee20f2285fc3b90792426c04d50bd8a62159a85dc6170cf141fe03f815f089241fc04c50b9889a42de1e083a4a16b0edc1e450b3895e0f1233ec3230cf942c625d83c4a123135484850af8c5211f2856c5290c52159a855c3a30ac942a609f90a788a611fa852c4cb1fd540ce0139032a0430fa41f89020a14704d40424103a12a0f1a07dc10301f60a527f5c3c11fd51b5e7f086d68d9b1b3437150a182ce06f284fc34f04b142767f0876ca1371bcc3bb509982a6026284bc4bd078d425636e8776a12719b42524f87804a3e1a848c64d08f9423e27f8377211b406c2b2508b9e120212844cf09010d421e223873ca10b0ef40ae809ca107006c03b508188b205da83fc6f30ed541f627686290ad141ee1d88090a0f31b7402a506788ae419a83bc217013941d6018905e9d430efc7505071a0e20332839c48308fe179430c85c4a0e3002c029504981664122837c623063a19da836c37f00a541ae0a88e86a00700bc801504382ba12cc82144fb89ea13ec2e250699fe240fc3798788a0cf15041d24efb807e3bea832c027007e40cc36c86d70e123a5477d506382863f8a830c0390756417e0508090a0bb132423e505b8a561532082c10501fa0a5282cc6e11e293f2e223904909663a447e543bb87761cea82bc6fd0f1141561b088c2a0a721a429188dca0a3132423f4ff189663fc2827c6d90dc23c8a826c4490f61412e3a585aaa093055c2248110a08f135423e4f8782623e1c819500d86a6403281cc3a920713dbe7b78190a08b14047894fdf888e054c7ef8110a08740fc0c8871d0ddd4106019807300ee07fc055503f877a40fa77dc1531df6026281fc15d01310f7620083dca07b026474b8084a07714c474f503989fe3fea81bc03f00a540d601684f32047408c042503381e6014a818c209041a078418c822aa05f0ec47ab4ef39de63ed2816c6fb0dc91c2e37c870aa057057c3d65029843a0822813c3bd02be0272812c4d90905408e7798366a04314d429985c4a02b0eb480a501f8256021280ec0b302561e627cdc03509fe3e6a80dc5350a663fca80cc5211431405e09b8084a02b15942b4864d0b41404e76d858895770ea455d501188520702805c3bd20152aee27f8abaa01f0eb427e84f7201d2af67c58ea48ca7116c2e246418ca619047c58abd0b89403e7c5848308fe19047744f879f0e02127fdc5311ff5403609b83e30f65402e0af8098a01300ec27f8fa6a00f0ec4018809f012140161f180cca0070f8c1b25001807613fc1bb4fff863a188c33e4ffd87220e742b24ffb8b2615927e1c3bf1f853fe627685649f5707c41bf80551f560d927fbc1ff1feb04040384ff387d60fcc2e24e7d888e045212bc0330b2602940ff825304ae09641118e931cf93fc622084709d2703fc7494fef8dd20212776c3791dd93fb610a8ec49fb73f6c7f44feb8cda12821c7c38f0e1a3fa6059812d02213f9e14a8fe581c6039c0104fe387563d5a7f0ce9501313f7e38686ef01313f762f483f68a8b151423a4fdb9eea3ed274fc3c11d3d1bc604d86f10e5a08da7ecc09f1d693f5e1c183709fab18b42a74fd38412085404d86ed0e123d7c7a34fd1875e05247ab4fcf82920ebc01c80949f9b040403c4fcb8f0211c27e4c0a31d693f1e7cc80709f8b00dc0464fc3807e3a827e0c34f014a06fa7dfc7430ea13ef6220876a9f7708541044fb98e961f6a280c4f90a0217127dbc4590f553ed61f183689f6719b43614f5b9d22111c7ad81109f633a4422381151eb7004439d4f47888e3cbe05981149e5300cc0ff807086970cf41a54f23804a021277fc4490f593bd610e82949d0f00fc04c4e7d869601c273dc2111e7139d601f809a8fa700ac04347cb810e1f26000809a8f8b057c3cc87c3801602622bac52b042e15d23ddc1fb04060a5229dc5b70a751ece03e8ef48f63020479147af8bfe39ea3d6c02b1e5d1b3e1a986ce8f570f0479447a787823d6a1fec5f707f91e660408efe86cb0d4c1b2436986a60da21b1c35306c50d9e1a983668587097416143fb8bee0fea3cac5f71d0d180e2f886028ccb17cc33246618be61982331c5f30cc50b2612e82c8821f0204087411581020452089c08102251e2e28a8e7c82230204088409d80fe027204bc07f012d026603f80988eaf0bf473a408580fa0212044c07d0111022e03e808a8e9b0f047a3474b8eae1d2a382c7570e091cfe3dd873e8e471eec391470f8e9a1c3a37ec74d0df91bce3a686f28e7b1f1439e40138f8a004a225c79508951df63ca877c8e231e5438841c38f4e070a3bfc7cb0f551da63e587c88e871f2c3a146cb8fa61b2a366c7b30d99138e3e184e28e771f0c39d46c98f861b223b3c7c30f1516ae3d885aa8ecb1ebc2d5473f8f5a16aa271c79909c5112e3bf844a871f1da41c7473d8ece0e3a39dc765071d09de39f82768e731cf413b47238e7609da390c73904ed070e39181c28d971c840e140138d96004a366c6cd00251b2636480129e2700d41b94ef186b23c4a763c5fd1de13af62fd8ec69d6717ec75e4eb18bfa3ac2756c5fd1d6539e61bf8eac8ceb17ec33a49fd8546)) (q (ReplayFast.packedGroup 6 0xa41f180f302663c6436e86fd20e149361c089b4a497127433c524988a604fc7d45247896e0f32800c3a92001429e1d790a6a48b00e41f7918aa4870ee484b5241877a026283cd0790ec50eee22083ba9f730f04285458d861218541628fb90cc5161e2c6839d0b0d48fe0518eb8a47b1014251436d86da140c1d683f6a47719ec76b831705e91d563078755167948e63098632a46f04ac0968d02a46717449195235891a1e52919c5490c2618c2918c2a922d148be07481789dab03541508ed5154148b615185c90c260cbc3aac7550c6148ae2e78e76a45304ac68d52278256367a8c8c5cf23214896190867aa4471a14910c60f0cc9487e1dc90ffa1fe3c8a90ec6030c66486e3b487b6a433075c3915027a136409a862c5c92189485e1bc80768223111c0888ef7011148563288482a4271854332504f804a00fc8278054a423164c85e520f89da408a906c6590acd1fde3fb8020a41719bc0b584a6a413177430552078a422762902c1350111043e0a98127013a1bb43708709010a00140875203806609b410081cca40300c404f91c6a3ff05347ab51fd828602528fdc3b9007e07c48e751f988a643428fbc6570b893cae22981451e55453674a914ca2df0ef48b751f5877247c28f9c5c50a720d7485c51f187020f228f7c4bd07953a660998e98a3db1dc436d80f300ad47ae8ec83cca3d347641e551e787120f227e6c0a51f99479616b8206a3c70e5c10646f78dee11ca8f0c0a323bf051c7e2415987420082022c04502b2026236bc6d700a5477601f802507921dbc3b687710dc23a5436d8f230132014c091815101de06ea8edc03f2065476682c876e962b1a2c58a4015802a07428ebc03303a147564ec852712d51396272850aa39347243b751d381de12b40df51d1870242561dc803f0792425402a51cf87023cb28e6c76f07953cb61e490951e59472e22381530225472637090169e630d147984163816a058c08d51c7828e02327a4c3c11e9147160fc81cc822304bc08851c383fe029412c51c18a6e435a8dfc4fd09ee17128ded0dd202d46ee25791b9876a0f2a8dbc349068a16828dac3b7076a38da855c395215546ce01a8374a1630edc8018f0d216146c60919022a35f0edc1e551ad9d7206ac81751ab85a2082a7b0c45d05aa3d828d4c3190419469e1bd9127228946961d88092a347111c09481109faf00c41d58fd6a34300a41be8364a33f00b41b24555875a0e8c2aa8484a33b08440434fad82463eb28cdc2111e6d46661598204a32f0d943c3846e9fdf11cc7f78788a32b193c2b150f7a1ee02228c9c44d21230eb4848479581b21e52330c60f0cc1464614e8602a31f02d489a8176a31b0094081518b87560dc2853c143214d462603482b9230e0a3e1478204a30f01a415c8106a18300fc1dc80530db643021bbc03906ed040e01f83b90206014a3d7c7af08653c2e785808489c3138474d5185824e3bea8c1c23d040d46064a0852312653d867b0811ea2ff0df41e3517d874e0dda8bdc3b922e545e60a9810ea2ef00b404291758dc21dbc8b9c37b079145c61dc83c6a2df057c743516d927624f41b08940a2d726c44de836113a945a62e68602a2cf11e42f2865aa2cb1274191867aa2c70ebc0a68094a2c317c415480d50e45457e280915d80760dda045c0b30056022c08a40df82960bd206dc0df01b600828adc3671e1a0f1a8acc02d010d455e1dc809aa2ab0ee4788c03f1e22026a8a9c37b07022e128a8c22704520a5289dc14b2275453e132820ca29b1db41e447c59d223a541de87c4a2971c343b951498dc2451e3b783c89383031c4e0514589e60dec1b351438bfe17e421b5023805a408a8a0c0e50041022e38686e5011544fe7c5864907e2120204bc03f012d44f61f88f8aa2771944240513989161e5289bc7d10f2144d618f831b1e7944ce7c680a8a2630ee404e512fa25a31fc1bf8e16a25b0dec1c08c72a25738940af8d3ca2530ee41e451279e1a0f22883c3c9005e4352556caad220d44962c890bca2471b4c3e751218a3a297a586c51d1619447e3a087c6a23b00b477c8364a2370ee4698511987460e6c88bc5fd0bf6161288ac03f18d5444e01f8054a2230e8c106510f8702443601f90be9f5700a47d5510b805a3eaa3ccd0271d1e1e62556caad156a14945b74aad8a4e148455651099f3201da883ca9f1676148c5a35105802e0054076510387be1532880c52b076e1cea87fc03f1fc21b7a2a6c3cd0a9a0de42768374a1fb1f0c08850fb8dc2434a87cc137202e43de7548470a1eb1dbc3ad9002890f11041da873c890312041ca8486a0cb049483250f3824e084404450db8dc23a5486d808481cf039c06e8072a1e300b485150ef9d4e11da82fc03120bd43b600b808e9fd3111c7f450eb8a6e0832874c78708e9439e26d8349038143963878788a1c705ac0df50e186ca437e3c38470a1bb3c241e550db8002026286cc39721af0b4410650178056405a86acf0d06c9434e0978efb805a021237ac0f3024a02cc06686f51d2a3a4477d50d185a2047a82fc3b120bd15ae3d481cc8ac7158c1cb856a8a2715ec289470581ee131438287968c3703540c280f68c33186430d83a4a19f0c3433150cd875e052423f46998c2e1a6432d50cb8c2a3c02864c5d308da18ca75ec60f0cc52d0e34b83210afe) (ReplayFast.packedGroup 6 0x3bc091900d007e16541a784db037607040a8824501320e241df83bd0a963974731862926d511869b092e308c111969b981c088c34d849b7834f1f2e136c279802d06ce1d842be875900fa0d4c9ad8f8d192214ac1df873b0a96111c230846518a204f452a4f9789b613cc01683670ec21e341a7935b191619447c686c301be324432e8fff077e3e5c226821526994d6e279802d06ce1d8c36e87591d2a00fc029903500aa03bc09181ed03764d6c12853758a563e34648536fa6c24dbc806936126de0d3c81a8d550246194417a82d126bd4dce06e81bca6e314a429590d71a394dbe1bf8c42a6c300b493c9360a6db00b493c536b889a4d329b0d36b06f60d3c0168f8d228a1d8c3ae86e90ee24d849398c48a6c33c8c85a9360a6d70dec7c6936b0eba1dc48069368a6d700b48a25369a16a3582990c4d309b23244646932119154d9e0b39334a6cb0f7c86ad0d507914d8e7498fc68cfb19f40dd4fe182a23f829b0c65101be0b440958d1ca6bf04ac68c535d9f7639d29adc151042a025a9acc15103753eb6370875b1f593ba61f88ee8a6af04d47c2c62d1f094d562f985f50ae13e26229814509053e0e1078f891f054d4e3149344a6a307b413481cea69f0d2409e81baa69b052c1048397090502f605e8052a6970d740105093899e424a882c40522094d261e88408a26f199489b84c28e571cac8ce5333876e4cca9a3c12f20694d160a58480a6871504104534185560a5299fc13118c94cf601691a6a677476485a533989820f328bad175010d3f6e2238fda8e171c2c0685337899a11343d35335a1ae0b4409e83a30239439699690e51fd14cce2958572a66312bc997d0030f0e4cb622383e3025a11c2995c5ff0bf61292994c4bb07994c9e16e820ca64b17e421d5323895e0ed41e253218a560eea98fc629090104561608114a63b0c5c33d50f5876e425a1e2d0f5078947ce3b7879e8c9318f432491f2a1df400c1f1813321de1d7a989c4ed26254c6e079931300ad4c662008feaa62f1a045925275a4ea400a984c08126114c5627686c8a62707b4364c03703a102f605e86c8a62300a48d3530f80524c361db91a6a6170f3c74d5309888e4402983c151259d4c1605a8020a6070ed46ff5301875e024297fc20103f20a5297ec0dd05294bee0358436a5f300bc8d352f7893e1b0297ac76d23714bce1bd8c00a00b04a401480f301664012978c37b19d54bbe2558417094d4bb61d792eb82863d5a8fec3af23f94ba6040844723de44043b650d989920ebc226814d08fd124e16882068893055c22484929ea70b440a090d922223d4c04a47218e861c827f8c13307c63fc2973c4d522794b9628185eb03994b8e1bf8c7ea5c344f423f86571f1544f6241913d090135d60958131026e35d296fc1cb00414b7600b81d0a5b7098c0ea52d9991212d464152d7870a1fc296ac34505f14b4e1ca83a30acd15561d685630aaa15a286fc3e321be400a6dacdb1096a36d2968c44708823152967d0031eea3fa2966c3b7190d422684483c8a59714dc2b252c9a006373a963c3b71ba94b1624e849f086d37be6f784b51bd537b625784bb1bd94b0e09a8ff0a5170e4494552c1876e0f1295fd283248d4af6628904919194aee1bf8c8ca57303cc819800b01954ade1db8e48a56b111c2208da0a567098c13282f6a563099c132811ea55f12dc2608e6ca55b136c0dd465388ba194a955c1d505c615a28dcc4b723714aa637092a2a54f0d94786cf0d07994a961ca83a30ad14a8e3b791baa54312dc1da90dca53f4374042529d8032073294dc26d039d4a661c8839d0ad14a5e26091eaa52b17fc07482949e1f0eb432c814b1e1d4a4e2768f9ca523197c4f5528f86ce3c34859523b89da18a42b147558d0a1d5283fc3bd20fd3f7e0948fde9fb700bc7ed4fb181023ec27adc0811eb548b6771923a8f970ee43e54ed583063b52088c12f0221482e347922ca31f463c0b8502b889240aa045c12b0115431e2e490c69f9704a47e551cb8252472a37ac4d32415138e01386f484bf0d5c27141c384be070a365c25f0d953ed60178fb4a4570a7491551c580664712911c3032445471e05191c6a4270c24909513b89b244ea865c30921950f7622a83dc9f6f059c7db4f47825a3d1a8ffc3af23fd462e01c918a86ef0eac1bb528d8a7e13aa945c39d0acd4a267869128a50f17144f8c26f03a926b64f789ad0d1e27c2942d283079148361d6920ca5073c341b3528186b602e4010527f89da15a293ec1651e5549ee189822aa4f30ee48d3527786f60d9c93acf0d216949ce1bd90b49cfb17ac281426184c2097473e46cd84c2097c01686cd1df51cd639a8584a35708548d55271889a133423f4ef3805a3bcc80b525b89760f2a8cfc6e124b53eb68cf8fad1df549be1a987b2a4db0de47c7526b84221f4a934c3970411499e07980caa12f43d484b505d889a4172166c13d0599498e0b39262a4cb0b2c10f8206a4c7116409e811a841714dc165820aa4c3110487c51a98a6e46a4762525f842249768f78f092409496e3b79128a4b304c481a514ba48e452c8245257a24e400a92ace9722dd3e8601f8fa0a1670ed485952538262408a928c03f207d1b5636a87c70c653d561ad8f54a49f0844367507986fe07c483c8e78a09304948244f19819227ea37ec4bd06fa))) (q (q (ReplayFast.packedGroup 6 0x3382756c37f0219396e984876c9aaf13b48ad4c8f9d5a13940e8439b8736121260dc3df231530660988efa973300ec7d347b38b2e1eca5cbc0b907b90fd61d383f5007645f427684f90a963e2c8574b938c5211da109c3ad04252e463b7917e953f0ea496547b38c9a158a3c7c4bd23791d8e22381291f091ce6316937a88934124224870f0f1d1c9e26083ca8dbb1dbc85a446388c60d8a366c37b1c7d1b2e5cc8b9705291556019876089df00b4370875b010a0d9c1b281230aa912fe26a864d0d85084e32c8f8883df094c12783470b31077632291f6838712f495741b7897e3962078d0dd010d02f65a38b410a3a2a7a009c0f10026043405e8e3e81e30434009802d1aae474c04340bfa102047a05ec02d1cc5004e00980bf01e202f408681311f2e3772078c013014a03c481184ed02024e82078c013017e048c078900d021a396c798801281e307fc052834526de08549b08151020206da05fc013021a45c49298d2a817b4a4c8114013821a4ae405e801301e200b404286e10ede043401f91291f0e3772009d2b9017a043400981311bb9004e08692b9017a004c99f40bd821a02fc05e80f1a33e323a05ec02d017e0214370876f0dc61b6c36f8e95204613bc1a987b3021a01f401f904f206e1b340f981ef225202f40788c191f1a070c7338739077e086473a40bf821a048c05f87630256315c647810d17222e4c93e845302c607f4016928908a60d9c9bb8364802700b403e822d25120d4c00940bf821a02fc0ee900d1cb50776091834526d604340958da318363dc205fc34502460434016835300fa08b436e801386ce0d94277803f017e030c8aa90370db2004c0ee82130d961c9a95cc10d005a311c8b892b91a5545c6086802d259e04348068d5f17862f0409591711a3507f60fe81f70529479610f91e48f87054c3e191a2a59f02143708f8d0ede35a49398d56a3a71b847c6876f24e635a237dd0030ebe3a9c37d83e3259e02cc996815123a603329d0c1ff002a3ca29cfc36706ca155627683df0aa94e7605c811ea73700840f28294a7330b44177520f875a158c969920f09054e5e0a9809ca2e30d147b84763a01a325a36ec03f0eb21d8c3ae8e950dba1dc48b8539581860d927b8c45302960b4406f811f0c8a195c05c8f7104194e4e0ab8d18a7232ed45db85c4a71f0e8c242538d847e08229c5c3bd0dad483e091920ea713054c8d15359843e082a786cf0d06cd45c681b83b922e2026407784ad26b14e1e32c9341875a15a26b9c21503da0942688ce951ce905b60b687a68ec3098c0e6426f843e0cdc127410da68240d408681ff006600b427983670eba1dc43b0857d0776150c1af8f9d039a09bc28184e70412435c6889129025635ca9a0c10d24a73e742769252a33f00b48cf8084a61b490c78490f0a3f305148fc47ad82a61eb2688d035024613cc1dd8baf201a04ac7c6821d043e349c6888d2d05a2114c9bd811f0c5202d417a82f724b3098c9a0422184423cf2086c3bb261a043492c8c5e821b39e43b186e9261a40d478a8e790eb20eec1a98f8d1bbe14ac6928e9500fa00fc1df873b1cea026410a810d092635ca986d30d077600b427992591f1a49dc6335351899e3faa95cc13101e63c5481186e309da1b6c37c805726a24ae2986d30d24b20eec0168f8d041214a41cb83a309e639e481a92770ec21d74091857d0ee2152c1e6862908d612b42418de6a61b0eec0168215221a49647c6930d1a594e163e88664a70713b400a538187721dbc3b687710dc23a5436d8f231d0e05f481b537f8cba2694344868b13b14b8e1bd92e2a6f30dec5fe537386fe32229b8c265041d4dbe1a2824e86571cc41955369877a1cea9adc7a903a50eee1dd8379152e0eec971837b07754c5e10a8492a3cf16fc32d4a3b85c608321ddc3bb147649947c683450a8616648e193790a86166401684f306ce1d743b891290ec215f498b936f26f6479c9b953178a86166401684f306ce1d743b891290ec215f41a2931726f6479c9ad8c92a62f00b427983670eba1dc4894935b1921479e1a2862925aa4c5c17a4f3189ae04040528f3094770eec01684f306ce1d743b88a3b1f1a356c85a8d6c9477479c01684f306ce1d6474887610afa0eec2a1936926f218a47c6834525aa0bd43d482d10b324d7c51d868f14c54da67c6854b071a14a49b8820d025602cc08a51e7877613cc01683670ec215f43ae8771068a150c7c6926523ce1664314862d26d2052c06f92d5262f0b4c3d486771d861a3c98b537d83ee0874127537b8a56152a8f3d1e70a954de609190348daf00fc36b535b89ae4d6a9bbc4ed07be4b740e7937505c6047a9bac4d726894dce8068e5ea6df403472e536b84c609941775361877244a484d809ca6430d1412c4fc18bf217ec36243bb877602941a7854306be00cc0ff824f1f82087c10e81d1039a098c2f58e930b72140a7e0c0a503fe0d3c12780331e5200540e6920304c617ac26d85031f8216e418f8f989f2f00b4894876f0eb64a4c1b34e6387724222230d20326c50eee9b7936108c24b8c2ca802d00fa0d4c27983670ec21d642be8e6317162e349ba93211922152c1df86290e7610fc7cb8c8b0776111c646936718a13e5e932934d048a087407d8f309cc700b427983670ec61b743ac8e950ec215f401f8053206a) (ReplayFast.packedGroup 6 0x2dac28d8b6ea7ef14845b940bf817e04629fac3a1041d2fe62918872977f11b423588e4937b11b423589bc97572fac5d58c21177e305c5fc93f386f64c329f8d3ef127e119c49e53ef928e271423489daa76f07849db4fbf85fe3efa60dc37918353c1e78384a0a7db110425790f8a70300949c05069826641a29f5c3b9067b0f8c19e53e9a30a4f829c5c15d271547ce8f990f0a3470ee40a980991d2a468a9f3c15d20ed4d0e2e586029f7f08c47448fbf0659187e30f8674a4df0eb4226864d2326120c1ef812324dd43e61f190f8a20b078411547bb807608249a183970a7e14048af85c50bda075237dc12d0df50cf61be91272341080e0808fcd040607ec19e816b02d24a5499287ba867b3f3408080a5265606fc1a5833d00e644143dd53b58cde0c7c25340e39dae0c8c0b881771552038c08f532d807e41e60149078a4870ee49d69242a55305a40b592fe9e8712f47a1449b8a7a126a80ec1272039461600091a6a2034404996501d8f8a1b7c8c242c58e820b1278cd2a9202d3a3e80e8e8f22dd28ce09d8f568db30ee43c7405380a63eb436c49f393e6030c78c49f393e6031c51953b380f201d40258104a7630f541e9811e8c7307849d846358c6a169431c4335862a068c0bb4331860e3b22138c33504e20cc27c1c2d91f053b0e9da8ec327662c9281fd03f1d2a1db41bc9246a7cb491c84d903ea7c73ae4817814901594f8681f909b23713dbe0ab8f6ea76b19749da4b1d8d122c72812c3ad20494ae601d92b8a7430a849d0501f8056407a6f6c4bd1bd9482e17e920a8aeb0efc2ba50cd899a43329d1c2b727452ec675c8bb0858b0c2416253a787624e9a9efc59723294cde0b5933697cb1c345f25071804e41c2847c3a9211d41ce1d19072a7bb0dfc0094fab807e3eaa3ccc0b3025a1e629edc3812165433622690cca13b054c84e53d9814604ec7e2509d877200fc84e917ea7af0ef403f8e950e76003c81f4f6fa09212dc09280f31edd4f5609783bf02a63d6c36f90a3000200147ef454da1ee1b9c37083df0afa1dbc2a64e9b87062aea07ac0f51d354eb63b793ad0ed947ce37091f2a7a7165c32692d320494f467be90bea79f1b843b791f4a79b0ee498853cb86fa40329e4c6e1278f1dbc9394bbb87c611da2a8cf13006a13b41b8855107be2eea9e2c4f91fe541de1df9076a78715ec75853c1806a0e0c039446389e614ac1a9879d0eb61cf4231937aa77f0ee48d38001217d1bee01786faa77b35dc6fb815f1a5d4eee2bf83210ced4ee600b801b00e94ed676193b327694ede18f822aa7671a249d953b58d022c8a9d9c68f16f54ec618f9294a75f1a0c58d4b1d8d021a1c58e50438266410a961d0590dd91e26961813520d21e2400086e92145409632690248ee712bc22084711d4e1dcc8dd5051889a0fbc82853ad8e123a543e153ab805a0d4c03e84470e761b7c92053a9804a1b849204fb389a63eca7bccf7909354e9e3279124a6af00c483d4fd58422481437386e50afa3a9c7ea838d26ad4e960a08f56a7471adc77753a183062a824d5c681135542e69bf89dc8a6714cc275449b86b20e9c85c42c58c2a0b1224bc49b092e0e9253bcb3114ee123c5a55241825e0212072c3d901ca02ea8fbc4d524292e1601f92408443302c5c2855504412e16894876d1d2a0ee43868c0b077647dc9b88555042a39d45c251f7a3ee4dde10a937184ca081a8fbc03b06b244a43b68e950772099c8fb809aa6df051c817536b877239d2941d28322fd3d661e08f58a673051c8d252b386fa42d484d8fc2a2ab04fc8aa517b810e1b843b7917aa4a714c41d690b898174abc605404d80760d64142828704ce00842aa804ca43f149473151cf84564dc28a7c4af24c13c76116828504f2098c01d8f1c8f971dbc3b686e11d2a1f2a870d0bf0002398a84bc4bd005e425c1f1838721c13c7610281cc97c3478c0484bc7845a02b2386c70d045a2f16141828504ca453c29e822b040d2f061168bbd815a3ad25ddc38d08e92ec62e185b504c600dc75a850303a91c365f68be1255e15543864b7f86f6004a3cfc35900723c72386c70d178208845ca8b7f05060a1c1c091cf176200a473c84f30eba4afc93b8771177a2f1499c879f178e2eec3a6925302dd473e11092b3172908861108b7ea1b712f48d75081804a0e048444221a09e2ec41ac8263044200ec0e68bc51e3a07b41db803d239d1c362aa870c971f1dbc86d876c8e1b2e3c0a9870d024e487c5c34b8f97a6155438690811e2a1b7c74a83b9028a4dac3c78b8ea6d70ee4132803f26c3026c99fc215040d4cee1c092428e1b2e843868bd3028242028c1c3af20e91c368c1870ca59f4b3c8d1c3b926751c360a983b90166300c8d1870d0ee647ba99dc76d23dd460e5d083af1d6e099401b91830ec14cb63b691ae8443099411052cf9d2a3a443e1508185060a1c13282670232420495852b984c613fc0ea52b386b200e478e8285050e418402652af84ca43aa2aac1ff0aa94a861be8b86a4fb049c9508f229e1700ac7854f099e2a3c24923525382864552081c381020547de01e8020a3a7175491c519f84e20b128b8c0b31fbd455622992b0a15f053432c92b2801300240079100a09f0df408647078e0e3fa281bc5eb0b89399672f84b31cc93e9e1bd810c9f2f0e0499d4f858266)) (q (ReplayFast.packedGroup 6 0x32f453e811d1eba1aec22e8eb31a0e1a04541418192ae06044a0495385ce25dc15784a9020e28f4a0f836f06ea2ea40338263062a254a1bac97705ce0ba41ba8067055e12a44bb810705ce28f45b589df06de0ba4a16896d045a29444e29409128d29462a4862d14a2500c5a9846d14ad294619d8cd1026625024b6c2af00ce0dbc4bb89df0952041c5b5942d14a21524316896d06760cdc702496d85ce25dc15784a9020e28f45b5836f00ce25b4669940307c62d4a528c2e7147a0ba44b68cd319860f8c0998a50949704cc65a44a992ee0b9c17481b3137a0d2419c819d036625dc1b78067283e0b9c16d82af04c636245d484a9040e08348a8839d0746150433b84a717c1277e4bb836f283e505c4ef81b305ce0b6c1748a4b1b13478c0494a4b937a340a4efc97706de019ca0f941705ce0abc0838b6b12f2277c51ec0310119277e6668d0319ca0f8c0998a4b13be28f25b6cb6f040d2aae90d923894bb48e4864860f1589293e09b81311b8d0dbe4bb836e93c300ac8164977855e06bc8c3810700ca07421b7c2e706de2974033813712762504290894486eb260c49a846d12ed0dbe1ba81b314ba019ca0f82e7055e25f41b789411bca084408381311f3a36f21b7c2e905b6019c52e897d283e505c4f089b7138627b41b0854906dd27860338a5d06ea25f40d9852105ce0ba44dc893b0a9237921baca5d00ce25f417382e9137a0dd24efc521149d26fe0e8820d040e14f44ccc313220925b60ff941486eb019ca0f941722da26641ba8b6d1f3a25b24ccc2db282e507c033916d1332297417382e9002e04642548b6d1b120d1ca05940d1c650dbe71791e306dd26668b68a5d00ce507ca0b82db05d20abc0ce899916d638ba4ccc9990a922aaa4ccc9d513be26fc4cc918113c145b652e8067283e505c17382db05d245ac8b689c522ba06746f2854913be26fc4cc91818d1a172430992390f9a1f1c3dc8741233e45a26f2d41f282e04c46f2515d85ce0b6c8ae85492302444408e5181810630828aec9df1332255c34685c91b57184c163911f247129761578a5d020e308e1a487a8984348dc6d54b6d9c5e08446fa4a5d80ce00cc4bc806903a125e62fc8263282a1ea419d92fe92a74bfca0a406788620b9c174842d12f226f44a9834500ce0b9c4bc808d06f2507ca0b896d1de229746818cad19c233dc559c3b925f129760098e1892f3254c035896d868a2db24a9c2af12a606bc5594953883610b4a0f82e705d226f44b6872512f2067419c84a512a6308492c497985d20b6c216841b05ce26f44b6872512f250bca0f9417055e019c046810700de4b7452e9259062a0cec2528953023246046d44a5d984608445d4497992f2260c4b9897b2856509c4c287c7091629724b6d431020225b41c8915c92db0abc1739417283e10b420d942f05d206741a491df020205ec16d826312da45768ae838492db0a244de8395072e0474251896d0b463a0c0f08589245a50a44a99291042239a2a17d42f2863019c157810700de0742033c2af00ce041aa17c42d06f2507c17382e901de06bc08089bd18de381c01390c11a6950b617382e9137950ae346868315dd50a64c18981130a25344bd8681226d509e4c189731302172491c49e3873e00824e3c9e3138e0d844dd49c5938a27841b089b8a84b00c48b1541fa83e508e17482e708464e3ca10c2db04192a6e92c85fd1535507e17382e905b644448f18482a83b07e40e8541b80660184010541980623c5aa0bc2db21d5039607280bb07aa10caa0ac033002a01d2612c5f90bfe254c5ee8c2527e35034a05496da30225b44dec9bd27e125b66298dad1afa07c44b7896d0d1a25aa8c0d40b281a4604a09c12d0256341aa06d40d281e042ca08c93f0d1a251aa07c9a10d1a265aa06c9550d1a2572a05c945133e042c4ad4993927e1a344a249718f9a1f1c3dc87411326432c4f7897114a6271a4c9c99f12c6294c4c9540982663312a03c393074215a2816c137202e40b4069540587aa0fdaa01c1b30d760d4289bc60f091e0c3c89b42c7860e0b1aa00c7cd0f72180a9fbc48f061e48829f7c83d0041406641a8020967724f42e689449293251c4a48681128929862e685d314d129763e8921294a70a9c8b44a3f94a629241b08a5c9427284c51f4a1194222982509ca130a4a4062509ca590a4e284a4bec975130214844be4aab93c227b429089b8947f2aac51f478b8f162cea1cdc39107352f866808d0719c233dc4a984b5083645aa4e9c03717c126f609189bd27dd257e1c88395094d254e9fb89d312be122c4a949d3891a123c4e953ff833a0c540b941e58626079492c4a15833a28529feca650d02299a9fdc393073e11fa948cd051a024a44683538f872e4e3a3cac4910f294fe6524868114894fde4ee89c90922255255ac5f90bf61af2558c3590a0502f655a80bd0a36149c5584a4194c6448450b4a15862a2d02508ca110a36149c50a4a11942214745204bf986b22dce2ac85028e4b17ec18b925883eb0a9c0fa87250c052dbe18985fd03ce496255ac0bd16e6147c55a4b41817e05ba530ca451432147c530478b8f164fdc5a04b6d855e041a5b5cef1020d2ace0358106955f2fe44914aab9422148c5224a9b95362aac28b85250a422aca555caab0a36147c5574aab9556149c5b64b3b9676) (ReplayFast.packedGroup 6 0x16363138f5480cb01840e38064811b04ac0988bc880cb508c16d9111055e0b9c0d9808d082e01840e581070b1a01943a182db085a047c9dc861592c2081a2cfc6cb024a2e6a2c6ca3d0142458c04a835103f6137217dd38f241901960f282e7055e06cc046806504371c8c4bc406585ce0194505821b085a28aa10dc2e703ca149c51740658c2a02340f282e705b60ba4157806512662514293842d127501960d9842d12e60d4417d8317130a01941178a19141a28744bd858d0ada1682032c9851c0a25ec5348a3714320c140ec87470e52086c2b680ad0156167c0328f1692f725ec50d8681143925ee4bd852727f126165318a1727fa08bc7024973885a09344b9497b8a4e291a4b9ca63142e149c5214615811a108c0f282e705b60ba41578615126a25cc1268a2092e706cc5048a1f144a288c1a88317144e1a0416287b513892586189824106a11c8e189824306a118560f282e90c2a2a3c5768527085a2b4a30ac1e5138e18545738723082e2b7a391c1e5055e023416d8ac30c2625840d98973062a1c8c1a8497395de29cc16387450ef61e524b0c1b31e061c8e12689808c2b271c0d982db055e18545608a890e462b14781824d12e51c8e21182e90d02183c4e54615938e174c23682db055e184c30a8a8d0e462a4434089bf21921f1c3a087d112f51c8e0d98f03049a258230ac61304ba17c42e9846d054e185418382c70e8a1d2c3e792390d02149c4c28725082e075c39180d9085a2b3a4c2c42d15a91856046842305d20abc30a89d51309185604681b3055e0c5c30a835114e209344a6498583662bac53a831506a209344c249d58c261a044e5c9cb2191271e21181e505b60ba45458adb157e0a9c30989df15ba1a044ea89c7025a432a4e3c9c70e89277e21182db157e09740f28adb0be21c9420b861503ae2b5c5378307058e036439049d588460b6c55f81e515b61724174923913971f344e3c7b9138926fe5448dab14d5185624e8334811b26fc04686a70d7619fc21181e505b60ba44ea89c70f6a1d043e8861508da2dec4e58b108c2b2d6c58486152196484c163810909124ffc53c49d596ee11b45ab49c7937e023435386bb067619fc21182db05d20abc13189c713aa2dbc4ef846d16aa10b428d8b2c93bf1aec5ba842d0a362d224eac9df08da2adc57e8b7b16223a0c4ea8b7493bf2a9457c8b5b16123a0c5aa89d58ade16324e3c2e9084619fc4e2c2a7085a180c2e685c90a4e2cba4dfc6a70d760cec33f81e505ce0b6c17482af04c628d45318a6514ce172416287b5137e28b42c6856f14be3a0c4e28a16937f0b9c35d81e514c601845b79121038e285a046c2db16da02344be86bb03ca0b9c520497996de2902046c67f12f226fc4e385d3011a184c91c87cd0f8e1ee43a087d1058e1a9c35d867f03ca2754542897b16f1275633f89c4811b26fc4e385d312f2023435d833b0cfe06cc0f282db055e27542fe8b6f24b2075c083804f13be07d458749df845e2bca4eacb0d161d271e35d82db05d22c4435d867f138e1d043e889cb05d21a9c35d8b7a93970ba430a82c72196484c084848927fe2a1a4e3c9bf12f21aec33f81e505d21ed45298b76938b0a9c30149bf8d76108c1748b590d76108c16d8b0912f21aec21181e516ae19fc15385c9280248e24bcc97d0d76108c4bc8aa492fb071c030497985b60ba44bc497ba196484c084848927fd25e635386bb0cfe133c54989790212042c9ff8a6c92f32ae486586150e961f3c8648ab6811b1a9c35d867f0366108c17382db05d213540468a2115b21d0c0848ac115d22bac4bc911f219525e62e98a5c811b0abc0d984cf00c2072c08385eb05ce0b6c8178fe3011a025402d8393072a0cd496f811d0176170428141e580c20b9c16d81cb03ca478c04a4977862e1a841a84953949a29542338a6483cb018415784311846041c0f280ab068e1ea24a0ca4f1f0a33123a1cd75149632f40928cca83cb072c0e385f905b601d40f282068e2b18847514067996e04b4670406180ce10a403382af00c20d1419b810712ae07fc2138a9a80c3019c1ef941705ce0b6c17482af01de25dc7e2895300c2041c2118427082205ec0ce83490e2916a606c848d0b511c56134894112f2276c4d0895d13a21c4e246810b060e03642d4c1610e2a1c4c3bd874307f616a4163497988d6275490389b09283250449a8947128a24fc2a4868d13c2343a030c95305ce019c4bb85ed283e0b6c17489570e4a04042088423084e505403083d501760fdc7898391072a128408e896d862a05da030c0610066506c3fb87e108d620124abc0332839254e16d89bf12a6255c173806712ee3f142f6941f282e0b6c17482af006600ec08383f7084606741a493b112f225b41088e13281a35f24bcc2e705d225144f6915d13b125b661094111cdd254e4bb895292af0b9c4bb8fc5283e33b24a9c067084e25f2254c68d12f50dd60998d6e86df1ea455641fb872a0e4418a8317095506061be8f0c80cf0dbca0f82e7055e25dc4ef84a9020e2dac51e837519c213cc4a982e712ee0abc2548107147a507c1b7837516d63384665806712f20b6c174818122d6105c4ab896d14b2296c52b86bb1a0e1a0451f87251e0607ec509496d830245ac09289cb197a04747ae845d1d66340424889c692af29fc5038a81024a)))) (q (q (q (ReplayFast.packedGroup 6 0x191c7aa497d8c8619547aa497b82823f8a4bcc28904f6081238bc0e1081105861838f0102c21c5c3a4497385fe43124b8c3b91f4125be1f1835308e21e043c2873b0eba14a47fc8fb492d71e0c39e90ad08e525a6220893292cf03cc01390c084070e0c26882028f37084482d879b0f423a543748ea1000246724b1c4411fdd125624a82150cba162a4aec3b906fa449a4adc613058d24e60f089390409255601d8501250d25460f891d0929f0b64106470b9e8e3dd47da438b84220e2c6e945418a820b4c106438b871613fc385494b895e46f2385cdc31b9a14dc01692af09da0dec93b836720461d743b8917322520ed45d7843f06b634b469490d724a635d221fd0eb05a646fa1c5c9470a6e020c116820921d647046ba82c11ae2053c1c581cf03aa008c00c80330e16193c4a5855d0b4202142c08f4b0dbe10fc7488f2e9297020c11680af12851c2e0f0919905f10e2e4a391c1127635c46ba826921d60b041c58dd91b8a3d1c01580b307c61c2a1c5c38b1b8e3d1c77b901e87173bec36f86e11d221dbc1c59172928f14dc9c344cb899649ba4a2c0ad1d7124f673f93c5231524ee29b83a921d613fc01d92aa927309ec115493786f6493a375c03f22261bac750493586fa4532499c07f26d11cbe12d83010e5e1c4a418c683226d20b615487d98b9248720bfc2a302fe2a823a3c6930e8d1e5615b8eee8ec30c5c5544747854606348619168863f0c7c7f34725863e4bf2389c5d51ced1bc622b84a081ef035c07b46cb89220c3c3ca92210efa1f62075c0eb2281036e06d801a8c6f0e0485a4615876e496a2f8c14d234916f61dc83b71965046618584df255e04642de8b9c8233137c0fa830b17ea04645f6430b8616302a2f5c52b077e1daa185c543061616f626f85c30b6a00dc28192da861707d41858b8b17da3ab45d2430b97da1c341dd81f506162e545be803f06fa4ddc85f430b8e1a0c2c5f645a987062a5a2cfc441095e3fba26fc04d17d912a6212841f0d8d11768328c1b09c50db6371875d22890cee19d8bc4868f170c2da8263039a073c01d850286774abc2e185b504ca098c1a385030676073a1a3c26500761d8419dc23f040d0c2e0518bb085932a542de86850d1e1a445b342af842e0efc378422186fa42520fac55517d90796403811d8d12200a08cd1530441041e28d8914817f0e0c73f408d842a3a548ab40658dce086c2be83df263e154a031c30b01aa1cda030c37d2181006e157801b00c206bc083406180360abc083805ba3be0674a0f806503ca018402d84110836071c1a482e705b60ba4046806327e20ba416d82e7068a0d240e3808d00c602fc4de8119266a32f208cc9bd02324cd46be4119842204644f689b90a4e25ba08cc1190d1a25ac29389b08233267c4e186130592174c88f8636817f260c254898080c726f405f405b80c2071c1a4819d02f6507c03281e505ce0b6c1748063137a023402d80bfa8264cd46d6405b817e276c4f689d113422574a06805a817f02fc4ec896b132e25544e485f1054e1a04a06825d060e184c06c89dd1e021c9490c8744817f1a344cf89cf2816016c4ad408d817e264c4a3406380c2071c1a4819d02f6507c03281e505ce0b6c174842700c602344a28527126502360468997133e26844ca894f281e11ac24694131b5a3d74736408d811a252c293895a811b042c183808d0b524752046c9690a4e273a031c991135e26c44a887131275016e18385a88037040403281e500c20b9c16d82e90232167c00d805b038e19fc2f5801f07260e7c8fb8729023e1d0c365883710862114418882d14c2294c2338aaa80b7006c03081cb038e167c03281e50bd60b9c16d82e901de09a4010805b0bfa16e42dd80bb00c60f7c213836d1f1202344f08be902622842046c5fd17522e6c0998a1080c716e42ff8433070643ac281405b855e0ba416d82e700c2079403281190676167c00d81cb0042071c33f804f0bd6098c92c81d700c6109c0358383083626f405f808d021207d42f8811d12de259c4b489630b920f3c12e86132472016c36a41f5821219fc05f89bd13da267c4e189cf04ba184c2e985f7079e1b54864805b89be016c4b8411d937a19fc2f5851d023a27a44f284e50b223b7a08ec2a70b9207d430187b70ed2509c91c822f13362dbc4c340bf937a24f449989471676251449c92392436294a031c11900c2167c00d81cb038e01d41a380aa80b702e42e2845d0cd205dc08e401b855e01840e581c70b3e046419d806503ca0b9c16d82e904c6006c031805b1f3202fc2fe808d1421167e1738031012a0e5ca1041198c2a046210dc02d1df20da208cc2db0e8e0abc1738fc5023201840e5897d00ca13b416d82e904c6023405f93b906f2109c1c18481128226f410d8d0719ee332c2608337805e3c3210dc02d06ce1d743b881311bb244a4693408d8e86120421380752766012c046859e82330abc03081cb12fa019417382db05d2098c10d8411084e185403a93b9142a012c08c8725094a24d419b8c25276524d61a887478626081a30ac2af0c291ca61ad83590726120c1fb46cb90764b7a30ac2db0c29086e15782db0c2a086a0acc1cb0bd6098c96f815913c6163210dc2af12fa0794173821b12fa013c03281e505ce0ba449b8933128e2cec4a2893f126a08bc0ec868d03e9) (ReplayFast.packedGroup 6 0x167a52cca4314a600cc01b802309fe13b452c9277216a47246154a59986e3bcc63d4a539486196401184ff14a613b472492771c31294e52186590b4a00cc01184f709fe155c2ac84ed14a6143c0f38ec494a716141d9912d250a3862521ca430cb238ea528c3c10b09290e32c85a5006600dc00c84ff0aae157c2f1855914860fdc1e983d1074a29445298e1709da29641e08ef319f1296627683c3094a05447ed89b5201a32ec0b380a694a7294427f8a43006e1564276844107be18a459884b10c9e294a52bd0e91f69294e7158cff1f6a04dc8744a5189fe00cc8974a4b8152275a524d2bb1c49290e01984ff0ab2290c1f1912f1659290e27f8e168c3317f400c84f70aae157c7dc83a50c3211548df4a4188ae46fa51fca8d146f147c5724a35a26626d2516c5f9086528ae2fc80bc8b4b1694513c03309fe0e122d2d2af0abe072427b85570bc6156432786170b4a0a2413d850f1da602f22d2d0bb003217ec33b8715216d14462d2866489d3143c28884e90ce60f042c5472b83d2143a157c211055e085c000872a8e4b00d41c193b285730ae4392427589161f443bc922104ea44e2512c2b304923c0a511c6810c1e43220bfced902fd287e2ee8502911f2244347888e809301249824a1d81aa0c0439b4a1b8b921a343014a17862608ec1a84a158d5a1e52398d1231ced1c4e14c87128b9f2b545a685cf16061cc43e08ee10f6e1da43da8741162e2cdc34982a3142a2d3c50b8a4905c22c1c50cc2fd1d91285e0c6846b04e218d411a85491546071c59f4a1585da29240c6832f05fa0b8c5834731962e2cdc349873115462b542918b3f0546180c2d285c90a3a2d2c5a78b4505c64f0c5838fbf15ed1cc658b82a30d26071c9a18b3e8b9f2d3459b8b170d2646445a68b170b9e0a8c3db87311ced0fee26d87a882ff0bfc19640d981b21234349817f05461d4c3dc877b07f5284e90485628efb17749d146ff87063c9a2d3d14901110fee1fd85a70c05018e03186ff0c350ffe2ef879484ef17dc13b877d07fd283604c8cbc8273026409c4161821605824ecc10b13b1282e404882f1413031c41b4a078192030c40749e5849a02aa4efc09913be33124f1c82313c3030442149df824a32da031c5f503be018a4eec1af1d39276e3dc919093b303540b049d58b0a079c2c549d1875213fc2b249cf8d7e108436149cb87520dc24e4d34b0a1d271e1dc93ad07951cee31684bb0e75264e06e93fe930f264c4c349c5886a3c1421d49c38bfe4c924b8d02723751c960f0872481e30ee4078473ba33626fa367cb5f16c21a3c58c412b87de4dd204cc09902561cec4cb81311ae2048c01589710cb231449ba83ef0d9e31324b8cc5112e2315a4dec4d9242925c65c18b81137a312c1dd8971189926f649b8c4d1f520fbc226913b18aa270c62d473b8e7604ac6c9473b8e7604c40958d711e62265a39dc9bd138a24dc098812b1ae21cec4e28997020200ac68d89c706f60ee41ef80c3250a44ec27685a3006607444ff806d125d271e68d837b077243524e2c99702563e946c249c3876a12d44dfd0dd233926f639d8997025600ac6c08d130772469c4de473b824604ac0988d71132e1cec2a18c0b075a19647d28bcf137e363c29890bd270e082427e84f70a8216047aa8abc937f3e942b68bcf0a86302c29b8541270e48348df85a1089e40924decfa51aed1cee01586cf86f61b3a086ce950a561cec0078ea081330264086935e8133267c086804f026204ac6b8802b0106048c01f84d7137e35ec05489c31b46467410886df1d2a3a846d289bd26ea18a47a080990136054410a81bd05be3cf24e1c4d70cb24d144dec3df07de26f46c349bf89ae2f6c5ec89bf1b460eec6c383a700760fbc1f484f922f926fe1d68659201e4a9424149bd807e442a1f4d13d25c20fa40ee49af8a6e48324d0d19d1d2e3a824cfc137244e04360868997826e04ac6ca4971874e3ea41f7844f08a2457a086c131025635c408683ef26ea196431481231f521144227844d07020e9c015899712e208446058bdf22bd25c6095802b0702048c0988d71021a3ea41f78451089e0e9c08c89711796457a4cbd089076a3d046d7497189ae0d144cf83ef1f52114422783a7175a457a086c381026204ac6b8802b024604342a1865918161b3c26b83ad09062f3c80792a48d9f150c6058f0f0cb20eb426b934509060f7c95290d5076a2f7480743f189de1dba086c131025635c426b810d025600ac0988d7102460fc43678d771b0249e468946cf805604ac1088d8d1a3625748d080c321810fc602780830152021c37089711a2a1b3c68d410d826204ac6b8802b024608b408c8997021a19447c983f0933f0ee401f90c1225203bc3b68fe103750fc64cb83450702004c68a803f217e35cc84a410d932e0e047c6810d07e2135c226934d1a2a0854886410d821a36cc1db936526e90fc61a280df179e363c8da937507e20fa485a876d1d2a0b4c2e2853f0412085473a8d14932f0d141d686591e1e4f4c96a80df1dae48443d48381132e42d43b784ef1b16364426b84b50cbe266e5b38b690d1e2c7a4cbcd8f1b6236d427783b517212656346846723a5264e4c98acb0d022b224c9c6890d0a2bb24c3caf1159a1a3c57742fb8cb20bea4c2c97d0acd260e170820c930325f4a0346478c76)) (q (ReplayFast.packedGroup 6 0xe4c54088c50efa15a2540c7a9113e19043488903085e108440e80c711d129e63208a7510ca10fc1ae891b1d8e143c142827d05122a045578a7911920d444be899f036a2002432c86514ea150c5628c0b12f92b161d083930acd2a0e5418922958314644394a7992460c942a1864106b6180434489f31226249c2fd8617181646fa432c64100320cec53c8865280e075477285e7158a2b2c56085150d122464566c5fb0c2e3d52560ca7910ca501c7728ac09597232c564c51511852b1653c94071587006417481d49583041c55188029517145440141079516041c46b4a8b8a2e2a2a55fc8d10a2e239a55ec89d15532aa4473486594f2219428c851d0a3e245446b87a9084a227447384311553031c40d486590de145c28a886910ea10943d4886510d610c45544a79887e29e42d04ab9818e208a554c0c710192a5628e851f11b929e653c8ec49523119c41d4a79952a4a7454885590c8215fca0b88670a3a24a453c892a952b2a5490485590a0a19041d08399154a163c5548807100a1a044014aa98c820d645518a9b225e146c100892912561a1434188cb121606d450b4aa58afe3b12551c35900da0e1254dc8dd11be1a044704a95887e1682447c88f110d2a4e1ac8df090cf219c43b4a6994d21f92548c0190ad52a3e21880709517145446e4a8980321692543d20903992a16491891b150714744394a8187420e4c7698eef0bba15822dac2790b6a3bba21fc43f14eb0d645f9487d94ea247a431c88310fa14744314a7f820a01c253ec8dd14db147446c443f87420e4c536833b12fa15a41ad843e94f31a14465486790ce1a3c43a4a75923a1a3c4624a73870a44bc537c8bb11ba1a3c46f4a6d845a04644c249ff924e248c34488c893e72494491868f1191267e48489250d1a248a3f3c9270d0a2492320cc1318220d6c32089ff1ca919064cf89f319ea190470282110fcd19064f98cf506b238846a986411caa4db4721464193e633d41ac8e21133e375c1cc839318220d741d08c1314da19047258d5327e6390a536c9f319ea0d64710802d07420e4c2b4921109da395c93b8e428fcf02ac3f34a6b8032007400f87f694d314744014a67873e0e649774a63804a3c42530cec710cd297e1bd8e2093e727cc7214a5d85ca083252dc9830399296682a88bc94a7146446c4a518ee21b6c8ed4a43874208324fdc02f2509271e25e89c693e727cc1c980191aa602541dc814d0282392c9678d9c93e7375c4cfc9fb1486267c4f99373013e33d24f9c9fb06b2294404f838526de27cc2d188da94a3267c67a49f3933e27ec0518cf4933f290c4fd83a11aa6267c05293731c860ee4644914d26b9267e6a98e430772304c6088e05148600b41bd928513e6267a521c3591c4127ee1ac8a4325ae27ec7028019003a3fda4c2c3a107262612521c359148629269b98e209487006400e8eec944f0d6452149fb93f6289a521d12f25ad289e11688010b463ae467a49fb86b23884400822d0b460cec4fd8c1f06b627fe21f898093f700b41bd8c131aa60ee494289f389da26024cfd24f1ca91d7e2f185028de309fc77e46b3997604b467b461982ce3d722d2d2090ad5167e014837d251d155e33484d108ae1bd437884050832099e97f91088173099c05c91be88df0f8c7d541c9975243bc5cd4181944e07242ac864f030209e41428ed303cf3b6c05e41818c8615640e48557030228ac00b91bf0c3202f421083dc8303079c0c08557095a19640198037004613fc31484ed1492167c237837f1486322a2cfcc2f06fe337a0f3c1810aae12b432c8037004613fc31481e719be33dc67c83e30882465a0f3c1810aae12b432c802309fe18a40f3846f9c46294c71241e78aae072c0e4855909da408c09181e7017a108421789f31659079e0f38ec488b7275476d85848303155c25686590b4a072c0198037004613fc2ac862909da116c237875f070226d435981810b3d1ace2ac81c90aae13b427f8023006e00cc22d846f0ebe0e044da86b30d5602f40f3825109b602ba0f3c1e71db5167e26e81b50362167c5808b4b162627fc4cf8689168d267e21080c71659167e2cf8e388ebf12b43148a5b06f60d9c3af8ea7026e2eea237c45b0aae12b40198037004613fc314846f186630ac22083e306f6465a237c45b0aae12b432c81cb006e13fc3148381133e338c22090b30ede1e0c23784730192030c4a0898d036227ea4cfc38108b6155c2568037004613b41b3875d0ee24b049ed8a511a15116e2ab84ad0cb200cc01b802309fe13b422d8d0119c230c41da837b2505116e2ab84ad0cb200cc01184ff09da116c64a8c77076a0dec8ad445b8a86302c2ac81c91456155c2568659006e005c27f838114b238b41da8f0b024625044cf8643237e116c4da81a1023529662ab84ad004613b40c04a53888204dc7f74a43826e0f8c2208a568aaf290c01984ff0a86302c52c912d0aae294c01b80230c5213b452e8a5b06ce1d743b890b31de630ca52ec5431486302c52c855714a613fc2ac8a510702386c2578b30945717f45154a518702150c605802309da0d9c3ae877121663bcc2ab803719dd155e2d285570ab218645284a599486294c01b802309fe13b452c8a5d1c3e3bcc6794a5d870249dc85a876f0dc2405c66e4a59806613fc8978a5894b730ac63c859f826e) (ReplayFast.packedGroup 6 0x21ec56e9209162e1fcc1b087f8962f092ca0385a295bb10ac00c801d140e215e1ac912e90a3215c1b08850959f0d7456e488f8c821a3c1928b168a1b188c9dd8b0283af075c2bc857f10fa077c44741d783ae19044f9835d0a1a21f40ef81db111e219c190823f04552986191924a940f10bc03b447986c2240221fc91306c223aa1a0c35906b617b41fb42f3940e225c060881683bb19041a082f303ba11e421f8a61167e2d142108ace968b19045308b4505e610fc34288a5169a03044124b4d83ba190423c8a61068210bc59f4b4585e6077421f8341112603040648813085222f259fcaef119e233434188c096772cfc4644a6196aa07742fc835d06b62cea23cc47903ba176c2dac5b51599250606488ee8f470e7c1c984830842121223cc2f3087e048c1a082f8887f1ea40ee431d924a1a4448441dd94860bcc1a0843f0c820c7432b847915be1874171916703ba2d3223cc64106820c7432b82f3087e232c4678681119a1874171916708f2224a32bcb450f450c761a0864106ba0d6c7658ed7063a195c4c088cb14c2233232bc2f302460e7c1c983590032007c2f2847f012a019c9318940863b0d6c1ae8ecb05e6048c1c9835900322bf418e865716a50c761d08623063a19dc7908341087e19042d189f296b7108c4094afd873e007c08f8afd02352b7e56f868f0d1224b25abc5fb0c2e0cec7aa4479819222f20eec64106ba0d641ad86930d1207742f283f708f22d1448485fb0c2e0cec77441dd83ba2d56179812307260d6400c8b5305e6048c1cf801f21a12d4e04a806683bb0bcc1cf8393024611fc1ae835906b6007c32b8acf0bf63a1476581dd02360cec5e6885b021622d25a7c0c310452d3647680c911452d2e1ae83591cf9287e1ae8359143d2a1e00c8a8703a92d1e484869312452d165a2890f0d12242a5a2c6930d1624aa59fc9270d16242259dc5b503b92cbe063842f10412ac64808693122929ce190857f2209260e1d08a5c85e70bcc4c183a1068229cc52e88cc94e72ac4320843f0c520d044f988cb0d02233c56188c50a3a219c53985a295630d6421f835d143e1ea452dc01903a9260e1798ab10742006452d83a100322cbc904898303a92cbe320868f0c520d0458bc3a113e62c5c56f4ab187422ac452e82f295632ac432089290d1224b41a089f307422c5a539c35903fe29ca596c35d06b2006458fd2e503a12c5e10483a12776188c1064b118bbe0fda558c019151220be3d481d48d330d7455842f3868210fc320883316221a6442182f30d221a2c42288470bb6185c32d42f385e620bc34c88430bf2098c2f08a098a823d52179c83b0d32210c588835906b62c5c40482f3108a176c1fb8a0885e709a434c8843068220cc320835d06b618a4342884705e63b2c2ef8a08962f1a6421788428d332c441a08833087e190400c801d003e1a3c3498689108a20ec42388410d32185c77385e50bce4fbc41b882f018e2024216852110692c461a088330c820d741ad8b11163e210c3448847108217ec58b4b1f868220cc588835d06b617e44208b1786760772588c641073e0e4c2418845090a1a3c2108842961f248c493868112492c36343892296130e7c2ef872895030e845404b078726006404a4b0387420822580c84510861a3441d4afd893a3b5a534c06709ae277a1a0c34114d20e84121820895870d745614a69887e168c1a0499794d21fea1a0c3411001258612685a286830e849938340910321dc46f8525122d166e44089130a9224921a0c59b087e0e7c1c98359003202544cb8961049a0d041238af9155e1e5476985df090a2502557caaf12252be61ae835900324b924b0c59b07422be457e8b0112c20822580c35d04fa0acc2878a8495fb10fc2d14af98f520adc76982f706220d4257bc6410742082410689610afe0b7c15b8af2932f265c1268840932f10fc2d188408b370d140d4819f036a10fc3208997108220ec2cd83a1041208342bf82df108e1a0c42249978726006404a801f073e046c1ac8af700cf265c0334af787260e7c1d08a8109052bce5798af7121e1a044864af78d0e1a344964af3925224ac341890a93b3215441d88b113b22062578c5e507ed144e1ae851295df2bbc496868b12192bbe3488685121d26064c089290d262432576c41f11d52bae765820c95bf24ac342892895b7190446688cb0d021a34467916511812a0616f820c94f321cc15988c894c31a3446049818d1e1a4448548658c4e46fc4c0443f90ca29e4540843f0ab2298456d4add91b23b1c4344adb86ba006448e8ec703a1298653c843f0676219456d852314c217ec4be4ac38af2142a530c5590c822b743448ac314c12b761ae89211d8e21e2530c35d14c2231256dc559067624442fe897c95af14942938914887f0e841ae843f10ca29e45408ad715b6142c2bd820895b707b432083590032007448e887d123e149c340868d11b224844818317085a0e1420f881d00e223a40da8351018e0aac44f4ad7950229e4432843f0c822b5c48e887d123e21c4340868d056624844818f03036a1fea56bc35d15ae142a56cc35d12223b1c4374ad786ba3b1c2bc887510ee1a0443c4a8186ba00643d48a811d8e3b740e94ad591de10c4569c0c710492b3e47880c9114d2a0653c80191502156477281d09503219448f8a790742))) (q (q (ReplayFast.packedGroup 6 0x231428b82770242069c40981ad112622ec212819c824309dc4658641056a233c0d6889313e61a3446081b3024229ba0afc15f1ae106ce216841f033a204a0d6c7a904ee190415a88cf13e6232c561887d1596071c28e886682432b0c270408f811e1ea409041a79512230c0ee8429117a0d8421888ba833b031c45e416186b20d6c5884121950e023a06ac1692479023e320813902420584047868d056a03545354161849a06d44cf412182721904047868d056a09dc1ae835913e6233c460812115b629842bc85930b5e21f42818ac8824309dc04786410d1a230409082b504ee067446741398c82023c34682b504ee058446788c1027206762688ed682731904047868d04ee0584460813903421fba09cc27702c21904047868d118204860bd812103561fba090c01f073e048413b884d1152184c320868d118220cc163810b0e8a1d24388813908da22f45ad830704ba0ad413b88cf0c8227cc0eb916082c31904047868d02f60ad400c801d003e067409180d515e6267c3fb8317033e277442a88190a1a22c412e8613060e256c4ec87450912458498e8b390afe240c0ef888a81ab1904346819d02f6068c0da81b310021f8c40387dd01aa14343f640d581aa0c5c400825d0c260c1c16381610e8a12248b0931d167215fc3fd81df0fd106760ce81ad036a1f820cec019003a007c41d81a90fed023e13b83a11196508413b88cb11461214047831d1045023e320899f121609dc46582b512560e7c1c98019003e06bc0ce81a710ba046c4218483011e11ac28688b70216283218ec8030352278215ac2770c82197418e8af3161e108c34088cb08160ad4242c1b510050ad63208681090a290c18888a306a20b7415a89e288170c7413b864108461a04465865d161e2bcc1d082ab08161c8c16d820e890b0934401440b8c821a041cf801f02f6068c0d981ad10ba046c411884301aa102c16d88b68817183c163810b02c21d24248871111f604e4236840b11d9108e320831d0cba2bcc13b88cd0d2223bc440842d104a108c0d680c31089108e13b88cd08460b9c4328641063a197413b88cd08462bcc4408691073e0e4c1cc801f090a137420984ab062a0b6c5a048658c820c7432e8b0f04ee233443286f091031a444778277119a108c320831d0cba077400e801f15360d8448b82e71102006c149888f85b60562440c84510db23bc06188248d230c7413b88cd0c821974587869110cb093440246918cba190418e8b0f067609dc46684230bda163457982ab0d220d422c6c3a1073e0a34188858c8d2306d44024423863a24a4320865d06ba108c763891f15e61a44477841f0a362a6a211c69111de0c74320865d15e6077400c801d083e2a6c211807725c51a4645288650d22247c18e89290a3a21da432c277119a190418e865d161e0cec57983a1073e0d6c159824910da168c1a8828d06222192436c1b315a51a4618e8277119a190432e8b0f15e60d742878805051209f412683cf836a0d4218ec65d079e0c742a4c2630d210c76320831d0a9210844758b2f11411f9e06388208a9324943418908863b152418e8431084a20943d488ef018e229218eca890a920c7446f454995120cec1e7865d0c821a0c2a489010d2210bc544889d08422aa22a4c6410d061524218842b084a20643d488e5018e226a2a4c6410d060f3c2a487e710da0ffc472486d88420d74292886b1d8e145c47447e791aa108446845498c821a0c0ee83610a922352348c5f907420e7c2f08f5505b6189a2a4c1dd06c210bc3d48815018e22521e7c65d04ee07743208b3f084222f4544842b11860d8445d427783ba190419282770cba1a1459f8adf0856108454488df064323bc1b0891684ef09dc19089290c820c941e78a6f0a92149c433454992521904537835d1d8e138628d887c879f09dc19089290c820c944f9892d158621f428e886715462012190ca8904ee1ea4452831d11be109456a431d922e07741bc836111de177c305888084ef1904348888f0a9209dc577831d277616bc30587e684ef152444781dd08422a24436842b0a261cbc20a83210afe4eec8b2867b0b5e18343118489085e182c1e788510602138443588e9102e238c13b88ac89c30d844378911103623d44598277853e076c06b825d04ed0f3e43488d111ae205446988ab11b20a7c0ed85d301ae17dc1e7825d05fa1382436ca8903ba10fc58b45f58f5222822a4c88f03ba15242fa842110da23e42158a890e5d23e60ee916508562a2447c88db10d2235c2bc8a5291f310fc2bc88f906c221bc28f891091f32afc474486d83ba4824215872f14c216bc305472f91c224641b088f08beb190434881dd0bea190418e87e715dd152644786410d221524577831d0e5e1f9e3f38a8912011f9e4368ac30a32240a397c6410d2207742fad2090f52182c480889b0bbe23941b088d50862031c40c4549911e07741ae87e708562b745449407084223e43d48ec7085e2af42a486cd1112213c46c8895102a17d40ef829901aa1cba47cc7e7111e2a2421581dd0032007421787a9084201dc55e92e311c221a45618a528fcf223c320835d06b61f9c446885b0842105417f88eb11f217dc5a2891324121774439842f1d960a7c0ec8233104222d40c1825d143a3b3a5a2c1dd06c22c5e21588da95bb223c21581dd0842) (ReplayFast.packedGroup 6 0x1d456687ef12311fd61ae8359003200741c280711d8e2a2c3fd47ef900201d43f4c35d17f11f8628680750d5e2002286c7e90fde006400e801f0fee1f8403a87f50d2614323f0c64100ea19443f0482188f6201e8c886030b9a225a402cb4711911f863f0898300e9200e1ad8f248fdb1fa43f747e18fc20cec40047e1803e006400e87f70fda1fd432087e90fde1f8403a835d06b63c9456685f9100e200c18187470fca1fca3fac7e90fde01d434588010fe32d5c40347ed8fd21fbc03a864b0bb6190434988028fd722fc24588ce8fd32a0403a47e586b20d6c1fb47e3961a24223eec5db15991e462f28acc88f717941ac835b08f60fda3bcc35d06b62a1455785fd0d96178c76846cb86ba1c5c285450d8bb6200a20dc5e316e50ae60ee8a89085606b213ac9270ade246a084c291050a191a071cab9114501d615c87e510020ae45138019003a01c403a842d0862038c08486c11586265a084c2b900320074513807100ea106c07e8431085a2014071867f10021a9400d83ff0f2214341cf839909420a9c30187b50f6e1d043b481090ef2226413a88a682130e7c1cc84a111e6243c3658855132604248658a231162045c41d4779819226543bc88af05ba20e23bcc779246a09d443088b9108e045c4c947918572006400e8a2700e201d421387f28e47245428e89108a2b21d428a886e8a1b143440147178742006400e8399003e27544e485848a1b0ae428641759142248c475829d245605d48b4471586ba0d6c13190368d2317e42fd86be863b208418e88a08cbb248c48d851512250ae640082b910090a3e13f828e8aab0d6c074840885530aa430144c385520a8446543ff8baa172445142b9811e19fc00c801d003e0ffc32e8715057215540bd84db0d82109420c87f70fe61fd4245846704ea1e44261455585721c8c38a83ff0cba023c1cf8393003200741cc801f0aaa1b043fb8691084a106423e87f30fea1284233848b1bc515561ff87150fde0c0c15c87230fba023c33f855507420e4c35a841f10061fcc91887b5018e1f443f58ebd038e15b42b4859c85730ffc1ae8ec706760ae2388c31921d50ae632e83a106b2006400e83990ff61fc451380730e221c5c15c858f0fd215bc393c17d1c3d1c5e32e835906b61f8c53387170fea124470d837b1c791c462fc87108e2b023c1ae8ec70d6e1c9c38a47e7820e2b6446c852112391d26421883f0a3620d2393c08f0d761adc15983ff0c1e19fc1ae8ec706760d6400c801d003e0e14391804f0ff6200c3fb87dd0552286c3da87bf0fa21b4423586130fc61fa431c87f5091603dc909818b0fda0b743f046138ade433a1ffc08f0c26023c1ae8ec707fe201c34e86a30d221c54391c3590e451a4600c801d003e1a42391c06f07090ffe403808f0d3a0ffc40187ef12e61fa238ac7fb0fe21c4628d88028d231fbc3fb818f0fb91a0e34188bf11f6482c457468381ee204c408920b104519de4658a19116d184e35288068beb09dc1ad80e90812133c97b427784ee023c46642b5811e0ad4496458d87420e4c1ae83590bba159c28145798b5e19da2aac55510020e849c645558aaa200c286ca27003200742864555900a023c400860106ba165428589968a1b2a3c03a448d891a23fa270c2fd0659095e95c825689bf0c5c2c642758d0609d2255c14b137912762fd8714890b0ec42b444799e3a137a236c02d06cd11ae34193f6856f0adc4bb405b835e016a211c23d276d102e2ed8a14811f18a404743ff847e29ca163d1551ee1095e01d908e84930e5c8394243875a4f4a0efc133212d075e0139266834f0edc393419d86f643d20bec37b1c8104862aa82568183023c13b88cd056a24b40ee822d06160304492410b86ba3b1a071c08f1009030618b85fb06b200741268243049215e40f580c1225e0e1446f40c18032007453f408f8c820674060899f15e6048404783a101c62bdc837820c81c719040ce80c10032007400f88030d1a1fda060c1d7085a048415a80e3104e290c16d82dd114e030442340e383ae038c090808f06b2006400e8a25021614340ef93f4821709340d340e383ae048404782b5124e0b1c45082db05ce22d44208afd085a2084085885b093a038a085c17d021635c2163c1d7058e10b441042c7858e075a18ec0c711d50b1e0638aec83af06740eb892303ae236c163852710e50b1e090808f04ee236c16383a1142e0822163c52714f1075e0ce8121011e0ad4320835d03ae2894763892b1536146c49041d7833a075c56182c710ea21a4183c51b10e10b1e5618a7d1586149c28f891c83bf3c0c13e857f24f5075e0ce82b50c8224ac54d852710f10676090808f056a077415b819d0842075c544842b0e5e3c0c12681ac83af0674215819d0842048415a81d70a9223c4453842f018e209a0ebc12103ae2c1c1738a8683af023c090819d056e25dc2fc81dd045a0c2c4c281d703be10841638a1f03590b1e04780a683bf006400e8a0683af10840ee9209048e06b63fc87f106c21fca0cec12107fe06740d688db011e048415a8927073e0e4c23e81d7150e17741cf835d06b6007c76582e7023e2c1c3a1884083af10fc0ee41b388f223920d6c431084a06742fa819d0fce23aa0d3c0710709067609082b70242023c3918b0282430ad413b88cf024223245448ac31186)) (q (ReplayFast.packedGroup 6 0x382162c01b0676063419680dd06662b0c16286410d2e18d42a18393073e11f400d807506fe320421e806915f10b1623382c512150cce00d88ed1586146c474418781ba006c19d818d065a061c2088333093223b415185c908f5126600d81ad0b9a0a8c23dc6030f6a1d0450c82e108d722b41b088b2866717ec1ae835b0bda3b2c2e283410c1a117c19982a30fb10cce1a0845f122a174431983330f8d10460c3801b0676063419686410d2e0e7c1c98483082206b41a088ec8823006c0c381d8861f20dc1b0883c830f063406e8187061e071c43a823511050cce3a08676861f17ec38a860d00360cec19682a30b92180c3db87690c62150c5a540dd80360cec0c6832d0c821a5c06e8928831b063400d41878036061c0c6c8cb1586146c462418780360c3c0c6818f030e208c561891d003601d497180690a3e21d20c3c01b06760cb4320818700360d741ac832f1d7e165c1bd8dfa865f006c0ecc52703b1061e00d833b065a06340c386410d2e2b0c21985f50a362162196c981159a1e442f18ab106c2239434988ec831b006c0c6830f92162b0c162c51b120509c62f18acc831b0cec0c689810d262b342f285e3023906363208697031a0a7c151829910ea24a445182c5116e09c43a88769038e220c9198914858b17ec1ae835b0c463b2c38a85ed02390636138818d0035076656187e6831b1d4c3dc80e11586247403a851f06f621d41258dfa81c3190434b8a1b01bb146c561891e8037076446a801b1176236c16280e111ba1a4c1518641061e097434b88df01ba09c43a987b91435037646f88bb11ba0a8c3498019003a007c0bd818d030e4064427832301ba286c3e08ee109c222ac08b816e861f22ec46a80e111ba1a4c32082a30032007400f86c1061e063480c82ed05ca225441088ab0f7a1d5a187c8e10606235446e86930c820a8c19d835d06b60ccc18785ff1e490c3e3a787d10ea61ee446e88d30916144430140e191760c2407088e086130cec18442c591b60cec00d81d901b20b14184c69d0fba09da162c1d90036236c06c88bb11aa237434982a30c821a5c46f825d14361f047708309058a2a8442742c583b2006c45d88db01b2097406e807503360b12184c07502f6061c42780dd058b461c434823510f5097621e88d511ba22ec34986410d2e237c2e4881505521f04770818f054601d41ae835b218e25cc197884f11120bf478d88ab08463b2c2f4825c81b30cec45d88d506ba0d64470868b0606190407088dd0d820a8c06c8815087a063c2f2832f0ea6270c3dc86470552172c28188d681b32354470868b0c8201d41cf835d00320d6c00e8399003e0b14468847b0822406425088d3031a122c06c884f1e4a066c5f542c585460c0c3458019003a007c8b487470f6a406417282c51155038634586410d52237c07087db1dc21f543b4860f1d1623441878b3d031e0c22187c2a1061310a440a40e1a44611ac244848b109e1554469401b83b201d400d80e106120c5c34d89dd11b60cec56685e50bb610f2184c01b03b2235447088db0d621904343840b11b90a9e03a839300320bac1a48241812a02aa070c0e100e90796120820881c30904581401b91be023c00d86a511b5006e46f808f03b2006c43481e501c223620f2c1e511be023c18488e111aa234c24588df0c1e023c33f88dd0d7a0a9c2898a1b11121ed4186938483cb237c470860f011e19fc46a81e511b20c2446e86bd054e144c50d88890f6a0c343e8866508d612242aa884e86131adc36541e591be023c070ca950d6e236a00dc8df11c2183c047867f03b223540f682b311b60cec35b8acf11ba17240f2801b0f6a1f44309846b111218e4427401ba3220aa444a881501c2006a0f2c8dd011e19fc469848b03ca1f5c3dc9191020e071c44a41e58c1e023c33f80750c2607943308889109e15b421142a5847a08220ecc1d911b508ce185822d06a1079618784912441076624c886903b2237415381e50cfe1aec35786a31176237c47083030b92180c3e08ee120a6235c119832c83cb12640ec88dd011e237c0f2825d91ba21a429188d683b321a403a833b06ba00641ad801d0bf21ad42178415011e205403b88d311be0a9406b85f70bb62b342e288e10c1a1874455825d0612143445d8663048a22240ec87211d11198e04788df0bf20cec4be85a28a1b01d41c98019049a06d405782eb0129126624c88dd0d6a3ebc04788de893307b45678601082e023c46f81e5020d105e0f68acf00ea19fc35d86af0d4622ec46f88e10546172430783030c061ed43e087d11dc2488c33186130ada2224211884f0922234c20b93a1102908ce0f288df011e1aec45d82331112144c53642b98a863afa0f2c07506760e4c35785e30c822b344708689117609340da82eb1eae02aa08ec1ad11d901d63f0850d057204743f98801067601d42f28acd0fda1f840f286408573108415c41ad91ba0d8448a411d87be1f840ee87ef0a1a1264217811d035912663f7850d0fee105424c811d07be1fb43f081dd0c821fe439783610d12237224cc7e10a1a01d41ad8617093104763f687e10c82047440080750bc61fc23fbc7ef07be1f8428682b908711fd640a836110351fbe286842b085a01d43fa87ef0bc61fe23f7c7ed10021f84320807506ba0d643f7868916e624523f7c8010676) (q (ReplayFast.packedGroup 6 0x76e12d82c50f6a076c06388271046204c167c6890c821abc3bc41db91e2205c45e886b11c609c42f983030986035c32087370d5e076c36588e8858b0b3c063882710460b1440942cf91da09c48c842c58d12464215dc01b085a0aec20f8a0a857b0d641c242bb8036107c179427191e223b434488bc823b17e42ed8f5481d30d6c21b81bb01d24b1420440c98742047400d8075154603240ec8271155d076600c801d003e0a1419d89c9150903262ed86950b69006e00d80dd0bb603249bc8acc8193006c97181d901ba006400e80c900ee0aec06e85db0bf23d5431f8eee8193040406441d98192006c18582c5020208b419d828505060e8400c801d073201dc0858585239d05f618082ff1091018e4098893110e2314460884d04b60a6c031416182fa032403a82bd04ee076400d80dd0bf218141ae835b26f2171400c801d02c2069403b83a1073e4bfc33582cf0c4d05f606e85f9057a09dc00d860506ba0d6c9bc85c50c1a076400c801d019201d40b081a500ee065c027867f003e03b4207832b02fa287a195c01b10a2296476a832a861f0e7c1cc86690941058606481d902020af413b81d9019203742fc801b06ba00641ad801d07321e8c0b0807705764de430284db086a17140dd85570aa90af60648349019201d40d481b501ba023c3d4884501ba229458489408193037403a80c9011e0af415a8277056e093449242bd81ba176c15e80c900320074305807703b10af618780dd07420e4c15e85db0bba15a2190d2bb06fa320a187c0c901ba0c3c19082770bb60af2190c0dd0852023c2fc801b06ba0d6c11985c5143e176c190430f8b5e0af606e82bd1dde032600d80dd26f203242fc835d06b618142e2860d061e191c199817d087f17e41d083930032007400f8567039a1a74170815882fb03742a1801b25c6013c33f80750726042c0e380690b1a449434e877d02fa10fc496891f119a20942b78ed51122108c42f443f80ea10fc28888a7113e203c2b78ed5110a108c42545118baa1c4c8918630887f224c40985d505361cc43184333803603749bc85f9061e191ca03430f81ba006c1ae860506b21b34281830f06661a742cd4333861e0d7406e801b0c0a0d6428185f926f20d6c2e280c907420e7c00c862705c20752187c01b06ba03742fc93791005032606e85f900360d741ac835b0192176c18786a926f21714323863d0fca140c21f430f81920c3c06e85db0666182c50f850d8032074a187d2af01ba032417bc5f912f9032606e85f900ea032417b82b504ee0adc119824d13090bde06e85f900360e4c1ae835b0c0a4de42e292e70fca0bdc9788341061e13b41bd841b9de638ea17bd02f01930ccc06e85f900360e4c1ae835905ee1b349bc860525ce140c3f2830f019213cc47340c986c2032444e434187420e4c1cc8f610e850bde06e801b06ba0d6c04782b5143e0bdc19085df1d950cce06e85f904c60d741ad82b106663c94769433381ba17e4131835d06b617842e283a107320e4c7b08b0706660d043d18742868303742f082630bf2006c1c9835d06b2211404792e70a060d04187433381ba17e4131835d06b617842e2801b07420e7c1c9839912fa3d842b4856709da1df454486b505ea120c160824786f6123a06ec35d06b20ccc123848b0932106c06e449980ea092c2cb8af885a7050478b40dd81ba0b4c94e418d80ea136c36081af0352063206ec33316960ccc169824701ba006c1d0839f07260d7400c801d0732007c89292e325e6142c03b871502b204041708f611e2e47dc3a1874885a7006c245833309324bcc19d80dd07420e7c1ad91bf05a6189a270c3a1073e0e4c1ae835906b617a41fb85c525ce135431382dd0d811266123839f07260ccc1ac835d1d7e411c276801b00ea0e8400c92e300d210f426d80ab012a0834160837b0282123e71d870b1b2512361d08fa28917006c1e7c1ad124509e600e801f111e4a72123c33301ba01d41ae83590c820ad42f1848b13fe10440da823304f2091c15983cf051a25f4281427981ba190424589ff06660ad42f1835d06b2140ca0b929c846709e4141823289170ccc06e82b508f7178c3f4446b908e210c344883288231f8c49343ff900a1b1432043338036041e1ae8ad7020e1f9c56c8ec70a4221d2197c32f121e1234430432f865e21542458852865f123c24888f2865b0b7404a432b8fea205a162d2a117f9076642b801a836732141be8e3e81bb037400d81ad01ba248a0d6c35d0a4e146c4398ec71235063621e80e1873e038206ec01b06760374352808f031a2b0c138891f0a3624a20c6c0dd0d4a023c00d818d1252148448b418d874204765a1820881bb0cec00d80dd0d4609dc3c8827103b204720c3c23106561762070c5e90e51037606e818707fe006c19d818d065a0d741ad80e10366228c0d688b71d9617a452d41ad835a2454162923311050b163e687330e2506b61ac835b0bd21c4c36987cf035a48e20d9c0dd030e0ffc00d833b031a0cb4151860301c203740c383ff00360cec0c6832d0bf60d741ac835b0f6e1da419785e90b8a183431981ad88be0fda070c0dd030e0ffc00d833b031a0cb4320869706ba0d6c1998361058a17bc0d981ad15fe3b2c23380e1155611aa162c18d01ba061c00d833b065a0b143e687330f721c4c44d88a30546) (ReplayFast.packedGroup 6 0xe841c9863b0acd032600d81dd0cce1c5a031ca75003701d400d8063019201b40b040c9857a0912060c9131582246a031c06302e5023e014806080c7018c122801b00ea2a8c1d083930ace2be2031c24505e603240318af909fa03741bc80c10032073400d808f04ee0e7c1c9904707420d741ad80e30036023c13b84ed003a007c25686a305c205040ac8337182a4cbc5ed4063848a0de427680c90246408c179801b011e09dc06e839f0742006403184fd01c2073407486a305c2189a074c01b011e09dc1d0835d06b6038e57586c080c70324122807506b20e14035804f0036023c13b849901ba030433f859d169602ac0bd81ab032e1b0478d8ac300c605f44fe80e9100e038c47640e98036023c13b867f2185038619d835b174646fa064c24500ea0d641c2806b0036023c13b849901ba0de406080c909b62c1c05540c9803e006c0478277073e0e4c82384ed0d8205d4074813902362c1c3a19023073e007c08d87430192332a06ec24506f2006c047827701820e7c1c9904709da0e841cc85f90c0a1a6420c842b01ba0cec18485911eaa12847b380e102ea40bc7b0818913f633da0c4c02d20464a1491340e18036023c13b8605048a1a6403a8aa3087d037600d808f04ee1814562869881830d641ae8ebf0a8617a400d808f04ee19fc03a835b02c2109c5518385083e1094206804f0d821b1c0ec85fb15863b2c7aa860d07ee117c06080dd102220b445b40dd8036023c13b867f0c6a1f343dc870101ba038448588cb031e208a070c01b011e09dc33f85c90552180c151881281bb1a0c26188232416204a060c01b03c9023e00d80190182083c120808f03121adc06e82f3049a073417380e0849b0934120808f03121adc06e82f30d910936120808f031201d41a489e48313091412681890182006c1d0839306ba0d642b38ebe849b109406042418182006c1208929084a091600d81608483006c060860101ba0bcc43b8241048a148c48b424586b20d6c7ee4241873e083c00d839309060b9c30080dd04670bcc94e420f8182108420f80dc83173b2c1074139886e4b142aa40c18272062c00d80c10d4e023c119892483b707842c44175848223bc4228469121903060c5813903b6030435086a50cfe05d40c44241977e2a4441b4175969605d2060c31700361904119899f056e1e5406085788467258403a41db8272006c1a48345011e168c49241398316006c11981db00ea06a40d78393036a08cc1d085670ad21a943be8641027221b4580423380ea0e841c9824d0acd076e0c582b701ba0bcc0c582b70036076c3528ac3011e079643b89290a3a247a0edc01b1589062e00d8075056a062c35c86bb01ba2a8c3658a848317006c0c5816083a701ac1c2418b8036062c00d81d3056a1af403a824d0156076c52141d380360ad4302801b056a0af435b807500da152400c8ac50d32074a0edc39300320cb20e4c567143e07520c5c349056906261ae865d1d8e2aba064c82b03120614404409586ba0d643af401b803203240e480950036190432b8b3b1f5e2a249ad401b812a07240c58fc10036150c605864680370724064809503160ffc00d8075057a01b42ed80190d3207420ddc7230a46146448e418b88f60aec00d41738032074204ac2eb0392032403a83a102e6062c1ff81e5039203240b9818b07fe0a9c04a418b812a05cc0dd81c9003601d41cf801f0d5a076c132828705060c2c9588be50e1a2f6411680ad00d62ee45a081891082054c0c5880a83b7123408e409582e606ec0e480c900360e7c1c980190c82104459d85f90bb608cc7aa8425012a11fc1a0884082e7076c064807507320cec0b985db0d52047477785990b4609f4122853a82e706ec0e480c900ea0e4c00c81730c82195c126824082e70cec1ae835b02e63c920c4c83b103206244604173803616b43f482710ca20e7c0e483991e660a3414985ff037603241c983590032007c1718095023e05cc1978baa84e30bcc28641db8036076c17980190ab207420edc1db255e0bda0edc1c901921044327864083770d6400d80750376027c1c241bb8392006c0dd93fb084a01d40dd81c903b60294064839f072609c4255864084e319fc20886590b45076e15e801a83770724064801b00ea076c32081bb035e10c432b41bb80360d641c281c9003603240ed827104fe06ec320807500da029420581d90822168c3f2914312f909fe3208075073e0e6400f819f1676195c19d8eef023a106413f827b0c3a128408f817884e3076c03a81c9019219042ed84110cae093432a85a283b7006c00c82f303b6178c2f381d283b7076c0e4801b00ea0af4035833b06ba0d6c79287e52285076e00d82710c9e076a138c07506b202941c241db803601d4054806d01921b2c1ac835d06b62a142fc85db0a06244c2798c0b1e49072600d842b03b6007c162801b00320ba406482cf04e227fc3208393012a098c25683790c520e7c1ae835b05c61944792811f057613b426d87432046072215dc07500320aea138c42d083e0ba4357842b0c8211ac13883030d122d3a181c0c3104d0bce5518074859f076c162801b085a107c17488131066030c45e42c585da076a15dcaa303a1096e465823510e9076e1ac801b070a006c03a806d057610b4064842b083e104c0ec82eb03b6224c45382cf1145)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640f4802080c70a940e8401f8bba0fcc8d9401d83ce2ab200dc04b03d5006600c835907260e7c1d0801b03ba018c04a85f9003e171c00e833b05e610ac354869d1eaa189c212847d0192073200ec01f0b8e01d42a18699003901d600f85c7012a17e4031801b03ba302c7aa807512261a6431d8425124a174c4754075803e025403185d7084a23aa00fc0950036077400f80750d5a1aa44644075803e025400d81dd07420e4c00c80c100ea1a842a481c880eb007c466809500c6006c1cf839306b21094215847d117a01d446040c1812a018c00d81dd073e0e4c1ac839908561adc34e88c1119a109420c847d117a1fac25084671c59007e031801f053e0a84179809500c610c4406401f81b202542fc8063003607741d0839f07260d6400f82630bc23d54060842b0d3a189c212847d01930b8407140c1803e098c04a85f90bc23d54306832500c6006c0ee835d06b610ac20c86c3061e0324765801b06b2387c0318095084a10ac20c80c10bee0d74285839f072611f4218801b06b2246c283850917de386c70c80e11162206447282fd01ae4c2a070c01b06b212bc70b40c1873e0e4c23e801b06b223f447188f300eb119c70c401d80c601d4551801d0181007e1198062803b02542fc801b03ba0d7400c801d003e1b2c4e4850b050a199c070409580c603dc06c81090036077407e86bf012a0e4c1d081070ac2107c2fe84e50cce10b438a831c81fb045c04a40f7812a0364084801b03ba1b1c56186c0812b0364084809500c6006c0ee867f00ea0d6448e891f118a172415180fd12060e14301804f00d61efc40e86d1031e186c07b88590bea23da07ec095123a042446282a301b2247c2e481070a86006c0ee867f01fa1a8c49086030c1e04e207ec095123a042446282a301b2247c2e481070a86006c0ee867f07420e4c2b086910c061edc3b4810b01fa1c52085c09500c610b440e889f018e107c47440d981b2041a084c107003607740ac86b1021205840858edb155d058600d81dd02b21ac404a891a82b3041c00d81dd07420e4c0ac86a50acd0566031807506b2074c0838543012a006c0ee867f06ba2b142c8850b123a247c490881d0b92183c15481398f6e1da431841178a262c0a083c06305e62cb2074c3490d8d025604a850500c60bcc4314095812a141403181bb05e6145204ac01b03ba0e841c980e903da025408381170ace1264549825b07420e4c2b3801b03ba1a9453a8278822f03a40f6847b1505041e28e80e980c6006c0ee867f00ea0d6404a80e906760bcc23d838510ee21d453a806b0b92203415487b70ed2150c00d81dd0cfe0d6c8df80fd8c1a18c2074c3a10726159c06cc01b0c9e077204ac06300ea2a8c57c406380c6006c0ee809501fa03a435b86b501b103a6031835d01d23b1c0f687e708f603a4031809511ba006c0ee8417012a237407481ed00c60d7476387e706b2071c44a829d11be172407e88e10c1e01d4125801b03ba19fc0c686030f6e1da48c48631057210f207ec09500c60d740748ec700ea092c0f6801b03ba19fc352869d0d461a5c45d87e711ba097446f82a300d23aec2e4887b038e078444a88891cee08c40bf409580c60d740748ec703da006c0ee807506b20d6c8978069012a1a9434e86a30d2e1f9c21e85e9038e3b2c17840e382ea386204ac01b03ba018c04a833b06b22fcc3028a08812b0d6400d8bf300c60d740748ec703da0cec0ee87e701c6191c04a40e386b203a403181ed06ba3b1c3f3801b01c62fcc03a912f00d20cec0ee839f072613840c69047087a10e46e18e19095a133c1fc8e1b076a1e3c2248cdd274a3612074c0e9020e03f408b8527152a247208bc30710e9041e00d81dd00c603f408384e50b222be207ec0630036077433f886911ba2a5429188d911ae144c56184e5111223842b68591061a02545a588df112a3af44ed87d681d3018c00d81dd0d6e0c2435a80d90036077403186b50d6e0c2435485f906760e841cf839306b2006400e8399225e01dc302810101fa10a420e8f55208e12843138e191c3605d41978117063605ba071c3590036385a070c6051ea903767a98d7080c7236c1e7813900c6236c00d81dd00ea0e841cf83590032007400f85f90c0a182421784150d3e1aac7aa912f0d961c5c313807701c2038c0f0842306321c0a031c0630036077408e813901d2122c3028f5501ba19ac26f86c281bb0d74031811d0272006c0ee848b0c0a3d54064850b01c20e841ad80dd0316038a06ec063023a04e400d81dd091618147aa80c906b2236c89780750032007406e810500ee08f488240dd8272018c08e801b03ba122c3028f5506ba03a4064850b06b2236c8978019003a078403b8ac50a06037209cc01b06b22fc208ec5ff145903a646d80e91eaa04742f1810681d30d6c00d81dd06ba191c1cc88db00c601d41cf8359003200742d78617225e140c38b86cb01ba10d403b80e101c60784211823d094e1024145822a81c709d444640e180360d6470f40dd86b244bc03a80690181018e46d801b06b22fc4031835d003200740d680e301c244bc6e189230202177c03b8f551d8e037448d8ebf0a2e244a071c01b06b22fc4031835d0842041c2f48ebf01ba3d52070c01b06b206b45f8806303ba385c49185df081e3d541878e1b096e242206ec01b03ba) (ReplayFast.packedGroup 6 0x15564db8681137515264cd8b1d16ca1a1458d453b840a0784762449fa52a48bc24f89d483b70a3c1028e8303b5096667f8e5f1de638aa0ccc1970332096229ad0231de60dfc645442799ee109c67c451f814e096208dc6530235147633684d30d8914560d58b308a272d8c5af868916310cbe28990231c720cbc71945139a1a33a46838c3900524a3a0e1c1c3096a12bc71990231a0d070e0e18d01204638b20e1c4bb1a1a3bcc71c41bb838606ea286c2c10e15142e7b78d168a1300a44a84433804e25421ebcf531b090f4e1eb83d308651416079803f2085140e6ff914b1af113ee0798de289e30dec63444e99e1a4a1425784bb0772359a270c4ed0132408a26fc71b0e321c2474a90fc89870eb429886590905129e005903c8943130425b8e50893330144e38bd4892f0ee46fe92cf1af110be1f1842f1de50b4e01882d2891b37f49218d7889173ed43c38172890f0f8c52b4483805a0ee41bd927f250911c609b847088ff0544898447b805a45ea23bd14f1bfd11c6258844121bd11ae08090e688d319640954449a5e2337a21fc3c1044a13a439a44319f3202dc010442fa47611da0afc15d02bd0ade89782b6885b05ac3d3442b87c20f9c3bf4427896233fa15ec2bd015a41ea211c987046a2c9c9d78b28883f18842fd91bf09fa11541e983d70cf2137413d8eef25f610ca20cced721d5105e1448edb0e6910462a08954881715047f943ff8a6a3ba21fccf8d18f50fa610885a6879f04dc6af43a5892602621d0c09909ae42a21cfd00d1a690e662c08ec48727113c8df43778c5e13c42a5435d9576107c800435b81c61cac37f435980ea27221a0c3a91ed10cce778928d1fe50cbe8e490b2865b40346b0432b82960fa218fd36701310c7624392a2862f470404c430f80560c1a186c4c101e10c2636f9016860f0844844430383be012217ecf73129e1402179c2f317790bde22084af0dee46ea179c13b1fc50ba65e38eb885b7052481742cf897a0122162c1471fc50af60a38f1682b3056485942bb85da075215cc0151fe90ade1c28964856b0d1437d42a982763cea153c2151e8a38c2085c3c102150a969348f56854714f486b429f88b24d4214ecf5318990a1e01492be85070e9c1414285875e0a0e22681e884ff1ac435d848284ef1dbc3ad827684f3130425b8e7284ef19648b1814d00464e7a13ac379276507960508141147903761e081e501b909c61e091191e650996079938a84bb005c841425b89da0ec4965413987be3f2a06ec3c1222e3a8c0e440b185820b447a38cb680c30204843404980923e3406e8cc700c2317469183b904b6374c99e8dc30272018462e804903fe00cc06e8cc71a46096c6e981cd04d20ee499e8dc317c61c3490192651f3200ac80b813700421b8c05886f9019603bc37f425b80c231746ea80dd198e01247cd8dc3005a4a4c93b404981ba331c0308c5d1b720e2c69183b904b609746ea806118ba03746638db90716348c1dc80491b8600d46e780ab17c61c341c182651ba600ac8de873b095a375c0738271095e3742138c3830cda3d244af845708aa4112073c0e7226a4bfc9d9426580c2317406e8cc71b720e2c69183b90092370c1c1825d1baa00d46e78be30e1a272c1d483df07d63c4c8a784fb1ba2098e1e081e484bb03746638db90716348c1dc80491b86085c3e5912906f22aec6e982af0a4a1e6a12dc0491f4a370a126c37b2019012601691748037480c9328c8f2212041410e801a80330064024424b80323f92122c019063d090600c939a81b7006406d40eb803203aa119c0192075083e00c849683d7006496f41e980323d2a0f3c0191539079600c906683c7006474f41dd80323a920ecc0190aed074e00c8e80839300641d24021803200820ddcded1bd106b61f190d4831f0064929417f947a07fc4e982e11ea1037606e8eb502fd063672d90b482ff05fc6e18dd31566348a0bfc17f006241ec06ec0dd014205fe0308c5c82df4b9c89f863d1dd211fa06ec0dd284a02b20b0c217217d03766dc80ad01ba058400c8be300621c3429e8fe31e8a08342a0920304520b848a88f9903aa008405b850081bb05bc9638dcf02fe348c03f8dd51ba6063406e810c831b2f8c386876d07920de40c5ce7f23160fac0c4c5410a0105fe0b78dcf1ba63d4c6ea8dc306a635c4984876d24e5037622380dc82df3a6c0188f17028235c40408123076205bc9d38dcf088e370c6918dd7077205d425d91cc82fb0f8c017837b21a905d61f183530f061d6c39e84751f6a14a483e41619a46370c1bd83b902c20f22083c4ff020d05ce1f1847082df37546e1837b216a05863b7875b259105663e2876c82733e946e74117875642341bb410b8cda116a084c44d2149041e1bb83df07623f8c2b48123172501860848f8d0216331c0838dc306fa00a49638dd5216a4354691876f00c21b840618f228217041c6e1837d0052348c84a83b903da4c549424107820e04266dc802712a2348a083c03b020e0eac7ab8d230702009c8879095042a07b40e682e1040d041e6638d23007e0ee402780a700760e048878f2d042a07b4103824f01fb0b6c0e640f78dc21dbc31b40e383c63b6a070c64d241d03661c5915881af111c3d840d386f64ca2067c6850d1227b2064c0d3000a033a060d09b27cd025684581a680eb)) (q (ReplayFast.packedGroup 6 0x158c2c980a9056e079e4d981cf0f52148c4db41cb8376016c2a184f709fa072c21885930ab602b475c81d98bc612740ec41cb80b60f0429884310ab6072c14685dd0391072e218855b0b2613f427b81bb00b6150c23b81cb057a079a23bc55b0b2613f427b81bb00b6150c17c814703cf178c338849d03cd10c60dd90bd076228d21ccc10122110b5601983b3003a06c413e910880b7016c2c88563224a14c49459117082e179c33391bf05aa0f6c1cc441f880603b21edc033040210c497f43b380664eca1ccc2d50066016c2c885312516445c2b191250bce199c8df8417039a09b47cc8021016e0a541138ec485bb05648118e171c32386c78f894a82b333bc6758ced1952056465c42d580b63e342c8853113a20e140dd912507620bc215cc1050c124422035c385014e26d202dc05b23fe01aa147cdfb1be236e41bd85028353040421d406b80b60eb4298856900d60eb429881a9039101ae27e84ff09ee1144227806a83530eb41cc90bc80d73e2c9c88ba317e6130c6004069a7222e8c5f984831801016e0d4853100b63ae48178485013e13b427f806b0bae01a2035c1b71c8638847288d530bda375c786800127c101a602d81a91d72027c0db8531090a0ec485e85e10b4a152420f81d880b7016c0d48069083201aa123c033057101ae019806b282e07520dccced025a32e2035c5310ad20ea4019806b105e033a039cdfb19aa11dc6fe406b9c86392c67a8e2127da3942034c1a90066016c0e8882f00d200cc4f840698a6215a402e806900da0ea401980210be6501421c405b88323e3403584fd09fe13dc27681a90a62179c2d290eb0b1e091c0fc8201019e00cc188835105ba252403984b10aaa0a547cc805b003206e40d1841301da0f6c2ff83b3039106e612581b880e700cc1bc85ef1f32016c0394247819e06be875803301f906862f681a080d71064035411b9bf633546fe8df123e636e2035c24709fe046c0d4806b00da017c0198f8d015606bc0da832f03d617cc2fa8436835f14c47c684ff0bce163c0d780ab048e046c1bc81a900da017c147898703560be40f590bd09da13fc25884fd09ee14c417a83db03920ecc2c0855705aa17fa1edc62507b617122c7ce4319ea38842418d52848f1ea408d81a900da0cba0d7cdfb19aa37c42418d308343390c7258cf51c4247cc6eb411b9f1a02ac12381a90b4a13fc27680330236071c03485fd05f206ac2e685f6823713b427f8f8d0156091c25881a900660cbc0d781a91f1a169405584ed09fe091c25884fd09ee00cc29880f90bee17340d081ab03620bd412e807722120c6408d872b0b1e0ecc2ff8a39148e1a3c52245ff94d2108c7bb92848bef392c67a8ef31c41091e27f8f8d0352169427e84f70bee091a2fec1b5138a10f49a480eb138917de02e80690066074c2f984390beb0f547ee45f387b21022123c5ef09da00cc1978247035f06bc15583392211091e2f785ed00660a3c0d081ab0362097403b811b0e560bd41608a11048e29a22f7d2f317e517b652f8e428bcf14c41c8855b08b5169601985a4835314c40d48f8d27c64d0427e84f7035240241c283ad03763e342a180a90bc617ec7c581d91369178e05485e30f521e5428841a983520f4e49d8384852f33bc25a8cea835310641e982970a6206a424281bb1f1a178e2aa82ad9c8633d46448e0523f6354a0f0c2ad03c10a5e0d48f8d0bc606a47c6853125320a5a288c9b9131a26ec4d1860f0d0a14422f1c7a90b6a073c2d789790cf10f4e7c685310352121405442978f5216d40e7860703c106ee1bc8abb225d06a67c681bb1d7240bc14b81a901590a5e0dd85e1076242f427684ff0b3e0a5c89783850b9a17ec0ec862107a646fa2f0d1ad09b917362e785e3163a2c520ddc4ed09fe167c14b912f070a17842ad9133037615543b081d88aab15544dc41bba2660a5c27f912f070a3e342a185e71dae06ec0bd85cc8bcf44cc27684ff0b3e0a5c06745e3966e2cd43408b328b3f390c7258c891c42167c72844b197462fcc6008c05096230222f0cf8d0bbf13fc89785d5870a0bc605489b4852f1ea49048f511f1a13f477782970f2a1ea427f912f070a150c05489b9134626342e682f10baa05ec76b87551375173626e81b7136110260758408896300b494741bb815226444d189b9241626da0dbc1bb0b9a12c40db8dda8687057c9c98d24857f0afc6a08dc902a6362a15fc15f1a42055c68a40ff8bb2159a07cc20104da0d0c07f82be80b703e402d91c51d2508d658c8ae1046a2a9a2eec4551481176e159929a85ab0b5405c45d985be43aa2ebc2dd21d506ee0dd8e651bc1174e27682588ba302a44d2937f21721a4c4f744b1897212c46ec45cd898237b425a8de28b97361c3cc8d3c8b9332ec67b87991955171e71184b11c4916d63d4860b039d169e28982c914a9108e04c86b28593504c04c8cc0851f261c2a482c90b4e108c11a8b1d0d1a2caa102c4af1a1907864bc828f040a3a0c0f0858e8b4f169c25884bb1c11169e70684b51c0d096612c8067282628347798cc08b37279c4f5868113d10cbe01981cc84b30cbc12c458d802e07320edc9790566076a2bcc9c1131d15de4d389e70d1227aa2b7caa5019d15864f489e70d1e269a2abc557145208bc5074557846228bc3478a30819f26b406789ab1351) (ReplayFast.packedGroup 6 0xe140dd80a913460ab4035855d01b6035477289b681ab1a4c34489b1041e26ea037c0691f3a06ec0378e211c96403467a406f80d2164c1c281bb01ca150c605805b1dca00741e08531222e07dc21f81fd215601bc4da84d1014d01be3c583c100de160c12a80d5014d03961b781ce803b0074067c5431816016c8178069006e0aea00ec0cf2012033c81c801d00d2150c605805b068240041ef8ee512f201cc1ae90bb0ba2390c6448d5323f633d2067c0ed0a86302c02d80cf0a6228ea067c5431816016c00e80cf01ca00cc03481d481cb3b940f681bb070a25e405490bb136e268c4dd86891c8638846448d5301bb00a411040cf803a07fc1c281bb00d2164c7fe85431816016c77285310f163b1c2e085b107ee1ebc26e80dd0362033c21c81c5081103762c989b4819f08f40d5858b1dae0bba00ec069019e01a43648069003a475c06dc1bb070a02a40f38964819f00ec0e8406d87621592035c1bb0ba9007603485431816016c298859320723fec1288ffd039e4b7400a83b1044a445c3d490bb003a161428f803306b101a62a18c0b00b614c427b84fd0ab2157c06e8068803b09440908223070a0072034c0db00d2150c605805b019e15647c6865909ba06dc072806b00da4d5c08240e581b6150c605805b0cb206dc26e864300d23b9406785590abe3e3427f83790bde041408d8eb9274a0a2c02e80e503a501be2e7806f0a25036e2a18c0b00b6033c803806909fe13b432c8643023e046c0cd81a1059a036a0d0c4ed09fe047c05c80da8337150c605805b0ab2033c034864309da13fc8038659023e046c0718ee506f217b420c828b038e161c2bb831900ba0bbc0e981ab027a039208fcbf325e612c208dc3db237d01a62a18c0b00b63e34034855f0ab213fc32c84dd036e04149d28235051d041605589d681db150c605865900b501a62a18c0b00b606042b580cf00d20de427e84ff09ee13b42a18c0b0cb2190c90080f90962036c09e86530172058c166811f052a0b8c8e240db85ba01d604c81b880d3150c605805b030215642b5806905120072034c5431816016c2ac80cf240206042b580f90c86196427f84ed2176036c258801d017a26d416a910900ea069403480b90b4d036e2f78398819f150c605805b0ab23e340c084ff09da033c7728979217626bc15e859f015215da067c4ff070a06ec2a18c0b00b615647c680cf015a26d2067c5431816016c0c08f8d0ad613fc2ac84ed08320e140dd82f11d7240bc8d681490b9e167c28a806f8d162c4a035c4dd036e2cc2034c5f7052e01a420d8e1680d312ec25a8e4480b714c402d83c1019e14c4037856900de01ac034805a80df036c076839500d601bc02d811b020a176c1a8831503f6104c3d34105872a0f042688f35085a066c9548104833713444ab81cf048e49640cf923c8237016c037806b0066036c2b180ed05fe0ec41d683a9023602ac0d085db06a23c0c188831503aa0b9c4a48f5d0e85046e06d806b00b6158c07683b1056e08ca082d23d25fd036e035806f00b613f42f387950bf619cc33891bf07b63e3419783db00660aac06d8f9906a23f1c0f581b507aa0f6421b40ed8b26158a035c06b242214c42b481bb00b613dc27f84fd070a07640cd82f080d701bc02d83c100d60acc07685930a7503b629881db047607dc809856280d70ea41c2806f00d60764a0b81ce80d70ea41c283b1037601bc178834500d501be02d83c10a6201bc067c5910cda116c2b1406f8a6203b42b4811b0532033c037806d0a6203b424281e10066016c1d483ad020a0684417856e820b134479a92a9037d033e29880ed0ad207841d68abb02360a640fc82010a6203b4242859300b60adc05581a10766033c2fd8673020a3e6482043b3823603b417fc033105d0ade1ca83c10202134479a842d1e0e101497f429981da475c08d42338066505400a8ecd0155078607685628397390c6a98e2108f633d2076c11b00b6072c08d805b078214c488b845b082e19c48df83db00b60f04298911708b619c48df85dd09ee13f40cd84ff01da046c85e83ad03c208cc7c681a101561582119c7a9084a16341ee41e1a17a0eb427f8401078214c422d84ed09a2040419784a30bee1ea4962856107aa017c0f540ed8236016c07681cb8ab601a6034823309fa13dc1e085311d72063c0e48263013e11542ee9391180212645f1406989fa13fc27b805b078214c40e4826308aa01a42ee40ed89fa13dc08d805b078214c488b845b082e19c48df819b07b603b20cdc53107620372076c0ed00b60f042988417222e046c0cd80ab0765066e02d83c10a62445c20b811b00660944111810524064422076c05b078214c488b845b0ce246fc20b811b033608040fc92ff25523e647498407016e03b20cdc11b00b60f04298911708b619c48df85dd082e0cbc1d987a9033609f400e419b80663e6488481eb0362066c1ec84a2830f01246e6411b87a606ec29881cb0862164c0ec8485015226cc4ba805b0376063c4dc89a30b262aec1e085310a86078428881870afe05ec4c48231023507863d481e1136e15fc3478989046238120c3c9a3131a144414c857f13120bfc0c341d98b26016c1e085310ab6076475c902f039202b40d58197265617720ecc55b09fa13dc2c981bb00b6150c0ec41cb957606ec29881cb090a))) (q (q (ReplayFast.packedGroup 6 0x6be71e81af03ef33bc64191fb1a9906be71e80351f4a06ba0f3c02b137d07866f584bd1cd5076e68481d9805a073e86a83df2275071e0e38c831a9a386c9598e4e838f320c6a68e1b007e0c849e841c3842e4cca0dbc0491c8a35344e38f531b2d06be0248e4519de0b3c1088135240a497437386e1070e0e242be876f220643da0c0c52b042e0efc3cd82af0a3215ca0bfc6e70dca15f4753855081ff194409540db842225fa069c6f300dd025629e820c80db19fc0e2806d01a6025407f8e251bb6382419480db1bb606dc26e8e59163204cc52a814105d64ad42b184ed091503fe4d781d9012a034c03681c50cfe007426e8f53030213041d88905076e05fc1948b190a6e03fa0bfcd7f1bee3834096817e830338dc735818105a635944e38db082ff111c4b74095935e02520b9c02902e5034e4d780d282e70df49424157a7923bea069c06d038a19fc00e81b709ba025482f80d302ae389472c817f20be323495a8da1025205cc82b900482af055c0d7905f028229540998c951aba13ec04741af9c5a05fe099814114a9055e82f83b102fe060448281af0266055a0d7cda9192a42746ae4157876e0d4c0ab86fd25a1060673586fd193905fe8da8e371c5a362c1ba8081088e241c0abc96b0ede069a069c1c500da00746f58ddb1bc637240e18c62812b071433f81b700da055c04a8e251cb233e409a90f11d5210ba04ac01d00da055c06983b702fe02540ce8d00812b01b40ab801d01a60edc0bf802d012905fe671878f1c59055e0e2806d023701246ed40d39c6e342c735802d21461b843b780d281b71964857817f0bf219fc140828d0bf60d44761406d935e01b408d81c50cfe13740ab801d030206bc32f84b901b506be25c801d1cba11040e784410266096c2454181897219fc6f98e290652197c0d74157838a19fc26e811b097201b400e81810cbe397471481c719fa417c0ab41c7888212e487c41818cfe06bc5b183251dc648943678a1304a1055e00e8e5d19223fc43c08e9524a2356208dc1c500da26bc33f84dd036e00746ef865f01b7071c5b1406d838a19fc00e870d00da08b40c081d90652046c32f80db09ba48340bf861f05020a341a88b24823701b40ec8329030208b425a81c50cfe055c08d84dc82af00744eb8b19015a1bc4169896d14f6055c0ae8d1c8393187c33a8621039107660e28048830301b40e2801d030207641168329096a19fc00e81050156269c378931d066a19642cd89eb12b2105424889cc83b308b41da84b50cfe02ac0ec83cb0ede1b8406c8ccf1946197c10b89eb244a262a0ecccc51a42372c1c582170f9646ba0c0c06d045a12d40e2867f09ba041206dc4b50cfe036a0bfd20d029a408417d411b8be20534a0c80ac80db26bc0ec81c50cfe007426e806c81b72d8c0d7867b1ffe4c7433a8ee3064e0c8c585860d0d9e05fc53d406d896a19fc06d811b00d905fe0ab81831e0228043a2841d08521dec5ae83fd16a101b625a806d1c22336c69c8dc127c2057401f81e118e101b625a8907120a19fc03684b503b6417c1da817f0301076e1da84b507961db474a8907120a341465989c7063a05748988cbf0a5246aa036cccf1bce417c633802906fa0c74274852909da01b206dc4b50e1a19fc0ed865f16c619ec33a9225064616bc53d80db057d078616990e51b0505fe1da837d22fe05fc3b684ed1d2a158c928862921de35820c0cc37193231241d8807f026606020edc3b5096a35146738e311b9637e40ae905f18f63a1c377871d1d310256098809483b30ed425a81c523d2012208dc65f16c64c74771811b0d9d073e87c8cfc838f19ec912820a838b19fc2a18c0b0179070e1be90b0835f2d8c98e8b18830311044b740bda6de02f400e8181035e00cc8758ec50632441417181cc837f144c0df86930d162de20dfc513164a1a1c59041af8302007405e8ee3015243ac7628319045609f416f8ed30aee26bc87591c105ca06ba0dcc13d273906c6012802d18e906962e48cf8830302f432c818109fe2a7a0c0c181017a0d148e18a4921d614dc76291c114760b940d281cf047a06be1648942834b47042e94181803a02f477183451d8a14dc51d81a50aee08f40e68181039d069629b8a3b0caa3b942da81810399066e76281998e22441208dc67b0cea09ec2d78eee817b4a2c969811b03ba0a44146801d017a066a08dc56309ee046c906814b07fe4e3a08dc01d034a066408d8ec4833306949b780bd035e066207ec0fd21d506968d4936f0ac613fc276801d0cf6069476185f6834b4dbc05e81990ac613f40d0d2031ddd06662ef8562817b158c00e84e526de13f427f84ed068a470c897838526b219ec05e860b038e3b0c17c813d04b102f605e834523864c8433d8eef05620be4091819903562cc40e18a7719f214d4712419b84563b120c7c4cf263102de05b80fb083d05fe1be828681b716fc06d412184f237ba00bc0170be5047e050817e803f0e0c00f411b84762662086c4f70a65014e012805281db01fc08640e586f64efa06dc5b71f0503561db92e8819f007480a406f80fe17aa035d3710f7501a67228d950f8a352a02dc24b02f1007600e85431816193c02d401d8a86302c02d85d9019e24ec00e818f00d6150c605805b00d214c40198a3b03a901ae037801d00d2150c605805b0a62) (ReplayFast.packedGroup 6 0x12048158f7e82c707e426c813f08a6058c97f834d02ca3baa02ec017000e13647c8805d227619441a484a9166211241088ae080bb3e440bd845f098e1e4c6758211005a4674373857d09e63aac10d8bfb17fe14bc296842a800f005c003805d1c39082e1c093e480bb001c02e8e46836b1b840618efa81831424632407d818246ba02ec1af00ba0ed40be405d9c7e001e00b81af00fa01741058007036a371c8dc876d1d2a0ed469f93e702ba38c47be809c836b34fc9008c77007e0e048878161054d001e105805d002e01f4003804900ab34ec4e383d6800f06bc02e820b00fa083c0d7801723761dc436d876d1d2a12bc02a8007001e1ffc43f8907036a231c11891571e9a30fa02ad1bb0ee21b6c3b68441046630fc6a3838103e2015c11a8d450a5600240018054846b03bc8dd87750e5a00dc7a28229042a08e419281471ea6016c9564233a3761db474a8441126614a4104821512e2455c01f829c844b0a9410a910e841f027c3ff820e84473df47244221805205cc1be93132129083e3fe831d1f8a25fc091854705ed082e02e81db835e064e1da92f882b3085407240c9876a4fa202ec01700ba385a048c43d02b210ea02ec193002e01740c9807d035e082c0568091188600dc69284b308823f1409181db0f0a0f8c079848b0df23d8c06440918326082c05681af00fa4cb401b8091072e082410a83bd18be057404e8f530dda1c2495e420b84163522069c35301a63f0a105c1af00fa064c99681471ea60a9462882150f31064e03e8017035e082c9008d3d1c4637142598441077a05747a98d8702e204a426f819314e208c42e5420b9c7601f40d78d492402061c259815d1ea643946c9415987a2102203ec07d002e06bc0ac8cdd03f70ed40fbc94b1c31056603e81af126e0d4c6768ca9095e110403f910119e64bc40ac407d835e082c0d28e3b041606bc220821122b21b94753835300fa1ba40fb81fa8417005c70b41fb88823dac3b541a589e60d4c67b844119560ef47da875901da24cc67e852921ae06947a241f7826e3bcc1f1854483b73fc469241b798ea34f49288dc480bb388c645932d1aa9005e0fb8fa503b606bc02e801703ee391c7ec80491fae0f7c0db41f7802e017464284331a9d076e00b81af00ba0ed4723894b19e107566668c3524a232c20d4cd0f193e47ec6b5401783523e940d4801700ba06bc1d583831fb23f5c1f983eb1cfe1c3402483df23721db47ab81230ee6301417e806883a713e40e941c78072458a0d4c01703130b145de40038006001c18e40e982be05c44ac401780ba06bc0748017031206a20dbc1330ee506a602491b90eda3a5401a80ab195205749f093e712b200f4679918f0041062602e8017035e0ed402484b703cd03fe7d28cec802f06bc02e80e901fe005a0acc53d21ae01d40ac401782023e941c18cf517462e846768ca909b612bc220807f120e440418e8cf30a52005c21a83df0ee6435c03a411d876a079a07fc3b503ce12bc2568fa51a96300c72581010706270c10880350fa61b9c3c68181036e3922074c05d035e03a407f8049185a46e43b68e9524a232a207fc05d01d202bc0d783b501fe012464484a1004a26fa07fc211076a012425b925d137e275c01284d5190103a60748cf500ba03a40d783b51912009418389bf06f212bc7c78e4a81d306bc02e80ff09b60ed4074837901520f244eb876f095e1b846408e7b19d903a61da80e9076a12bc5988381237a30b2074cc8119da084484040bb89b2052c1a480e9202244ea02ece3f01760b1402e80a903b503ae1608fb0802f0e0c29e8035002e102407580210b820fac3958371087a0e4430491510b1103a626c865101d1017605d8fd9070602ec02e803503ee3c4c1cb811d04224b6c1198cff0412083481881c706920754275858305c6273a08ec38303ee3c4c1cb80bb020206bc7d2805d07be04744e183eb07e600d496d8ae3031213ac2048c8f035206dc2da418983122b420fbc0bb020213e47d28383035e01741ef811d1386074e5e2840a8313149428b8a8d1d8e2b9208ec4ad09b633fc9308e5e80bb3bc41c1803506e20e5c05d8101035e13e41ad8189023a10d400b805d042207dc5d28209041a480c20182cb048101760808435002e2b4451f81d300ba25fa0c4c39709b633fc6ad82112056435c6d340bb81762ef40f040bb83c23ad41c18e7f1fae0fac05d8a2b068e062205dc4f91fc6050402e879f03a602ec1498410834b08540d241f7974e2e940c440db815e036a0f0c0ab03b7036c67541c784222e9c20541af9bfe06bc0ed81c71c7906be0d782c51c7a07dc0edc1af240207840d78e3d03f639c46848e3506f6358c89483b90ede076c37090171cd107ee0f08e3d03f633ba0f0c1af1fb206bc7268d4d0706040401a8cef180e39446048211036e323c5688e4f146e0aba0dbc04f24060d247a289f7158e089c1228ed514e106be72681af1c7a06dc107820b015a00dc980822106f613cc0f083368443350463c910f042a085c7a28e36841f372469480e5042a085c7a28dea841706bc0db8e3d041647fc0f0c4bd1c5a35740728215042e3d140f0420ba84a082c279837b066d082e6a08e2d1ea6271c6c541b79c7a06bc5de8fa5036d08068ec9128835f06bc72641fd877246f20d7ccef1c7a06bc0fdc9371c35)) (q (ReplayFast.packedGroup 6 0x3882044c00709a20404048845f0692053403a8089028b3374088cab319510226108811101121b9c370878d0ede0514894837b0302387a0a6c167269d0446108845f1f6e3ecc03a862901121b9c372857d0e5a3a9c2a9854f07120e3429483e908ea3d641b082151a7608dc015921e800b04bc0888005094d052649b8d3e828b24dc69d41399a9e0ee40ec410589e6121a048d2011bf633ac048831f000d024604880071e1e390c00380910c9e134c1a486c30cde12240bd81011c76352400e8e410c9e1b1c3048ab5009e085c0198105220a4abc8759109039a12a41708952823b134c0b38101269d02466fd8ceb0122390471f8d490f360abc27681ed23ad01e603c86e6820b2bec57a89f9098a0a843cb87051dc209ca070c52b2755036e1d1818f0a710246003853d012103260b484d104e20f0424f834d0c121472048ce430692024452e8fb281830b047c040918a7a134413883c10cda3d641a4858513aa3bac28e850f02d218242e19150800f000c80380031d36001a025c19b03a1001e025800719ea000c00e8e210bda395c85a91c1135e1dbc6ce90fb1c95012e0038003003a3d9c04881010096337405ec1f71c35024600180070c9e136c1a4801d0d863ffc080804b1ece0bd4091813d22ee4bc46768cef266232e203ec4db01c1001e0018007183a02f2025c3ad09b612ac1a4814b08a219f425f400789b6012c1a4864f0d86385c675801d1ffe0bd40918d49000e38f2025c4db003a0d2409e864f0d863ffc17a40079df61b7c3e28d928007000c0038e008007000c048807d000e38140d7804b01823e949228d310092445481f40c19a6636ec7d284d507de31b4853845d1af5012e02580071bf9012e0488003035e001c03e804b1a6201247a9848d1af20de48d1918b001604e2048c1af000e01f40488dfa815f3d4c6bb4091809237c40648d3080fb000c00381af00fa02447e78dfc812337ec7ec8c6b075634c41c090b30eda3a548b78a331af101f603e81af000e000c6fd8091015e37d46348d2f02920892057cdfb015e0ed498840af9fa231ba048c1af000e000c03e8dfb012231a405790b30eda3a546978b851ea64ef2057c38118d102466fd932306fa13c203ec1af000e381400184db1bf6027c7c880911bf901960a3846a8007001c66a807d035e012c0038e0500ca02bc0248c6b096e49f46bc8003018237f2001c0030091019603e804b035e001c0324003826a12dc1da925d253e0bdc2a3800280cb0ed40248d3102ba01947d28dfd026a2e3c8dd40c189aa0514098893e80fb01f40d7804b000e381410780c1041e335c26d84af14950306003807d035e012c7028f1918de00941a484db076a02a469a8e8f1afa04f487381bd01de05441c086d6812312bc4eb407d835e001c0258cd500fa3e94032407d876a252c6fe40739be237f41f1807280cb0ed499e8df080bf13cc779405d9f2a3bc2025c0071bf5005e0329158800f005c02e8e1d00fa012c00b805d000e024402f40bb89aa05ba048c0ad25da024203ec0071fa2017e0d7801700ba012c02f807d01b633146158105194d01f602f804b00ba001c00b81af015201f405d8c7d19d236446a392551cf502ee0a584d90ca20d240de84650d860c8c0bc407d81520ed405d8c7d19d2351c73d86df1d2a41ac79540798f1a060202fc04b035e005c003805d1c5631d466f82111e721b7c74a86e1036234f405481b7077a45bc26c8d87027e44bc7d0404b800e47fc02f81af00ba001c00b804b018202ac048811d194e331403e807919cd012e02e8007002e012c66e82110287052c074c0991441012e02f81af00ba001c00b804a818312dc024404b876a33748aa8bf31c42012c1bc830e812305c415f895880f30784795405f802e017470b404b820205340b1804b00f1017600381af00ba017c04880c1188e0df40748d2b248e1db474a814303aa4bb47b78d1a82870df478440e980ba017c0608d6b035e001c7e883b5039d03060488007035e050c07480910286017402f81af0182319425b8c3506f647aa060c37d007e4f94060414380ba017c04881af000e0ed47e881a90286142461a409180be01740d78007012235ac10d8d2b096e08c48ff8cb084630dec8f58d2a84370ed47c881cf9962050e01681ce812306bc003805d00be086c72a809109aa0ebc0a18f5681230244024421b843639520e7c37b039d086e1da8f9103b30dec0ec8cf08287050c0af817114f612dc6e941e1a31e47e20edc50b009103a605692ed01d1059610b80e4820b00fc9f04091896e1354082407b8002402a02fc1db00b9012e03d81650202135c8aa8033033e3f040b180210096017c15c8090829b040426b91551386058c12e40b589ae2b8202ece3f000e06bc02e81e1015a02d4692821b25da05c41a18d19024a0534498421b988600a46558211010e1b8c3ae8230816b01740f08007035e02d46f08c9324a21bb437087091cf633fc82492ed1b4d05de1d78eb6816b06bc02e81e1015a086c003805d23f20b442498651028a3cac05a82f5062605da0f0c00700ba50940f0421b82e20d0c4ac405d80ba001c10d8c93265a356a10dc21b04663f4465542339fa24cb461742319cf2310a10dc083041f02a405d405d800e06bc7c8805d19fe356c016919d0dce15f410884f30aa6086c31483df09ae) (ReplayFast.packedGroup 6 0x2f66fd8017802e001c02d80b500fa167205ac01d013d01f6019833b1e8a480c2bf807c813f0eb432684d906763c3c8db84ab01be3ffc228844f254a1b042fc91be80fb089c0a584d90ca20d2436085f9048a3baa00bd201013e386404f8cdd013e34ec00b809f016a01f470f901702021b7c3708ec500663a543b781991d4242d401e921680fb01f405ac09f1a76001c04f801700b60ee405e90170a7a3edc36f8d851d223d7c7a3409f813e33b400b809f000e02d42ce8033005a392493b84ed009502d604f8017003a24dc723409f813e005c05a801d0189031e25d8204818b16f40be40b5813e005c6548ab319e1021e1088079010d027e126801680fb16740034077926e353a00bd201002d016e2d1801d0b41007e2d685bb07ee450a00bcceb003e001c2ce8e17002e33ac00385a31f6e38fc016919d0dce1cb410880330a7a3d141068215058208dc0f681d109da123a00bc0070b46005c03e8cfa802f385c26d8349002e084471f4017a2b21b9c39680330a7a435c7a2820d042a08a411b805b03da3bac17081cc800f005c00381c5002e007401980070cfe3b1487584d1033241bc0e680fd0f5206fa00fc0331c76385c00e8ec51de606647a74017802e3e9400b8fd9000e01dc00f8cf11a9e027c72340779c7e007e00b8fd9002e3e940038077003e33546fe8d31013f12ec0fe40779bf6007e00b8077000e19fc04f801f0c5a03fc6a5821100562b9c34680f0813f005c003867f018a19fc04f801f803e068204fc383169202d45bb4077802e001c33f8077013e03162a080c50b5a196a062cbc50a82196c2d985b112a901de03b8006813f005c1c18b490202280c04f8b61016a2ddc1fd8421160a031c5ac40b58a3614842938b7516e2038c55b409f802e0e0c00380350cfe2ba41089203178a109c04f801f1ddd027e08084ad138603e421d8b77080a1a4c591833904cd02261dc83b5195d005e90080891c0202246f880170112027c5598ca4813f005c9b68d30812313cc7864089811238740448cf10112302c0488016813b45447a240919a9e0ee41bd8c0d07921dbc3708efb202e02640328e46811302440448cdc8123022400b80070422024470d84d126ce2b8425d81431c31024610884b5016a07ea044c017022224dc00bcdfb2402005a032c14b08a64cd416881b921ae0b1c29f81a304910176795815105a23db404e40179c7e33ac00b805d02964d9c032405d800e017403bc62d1c750176108926b0dce15f42a984f31c2d005e71f805d1c76005c0a58ceb00cb0844074401780ba38ec70b8ceb027e135c10884f3002d0176003805d0202001c032812301110196003862d0122117c080867f125e27a403b82ed00ca15e2048c45f0202001c02e862d01224ad421180770356065c08285c71b0e44ac53d4091827a001c080808988be01743168077026e01f666f81a519f101de22f867f13ea29940328a4d07c603142e38e2512c6337a032caf10bca479a02eccfb1c4e39843668470800f001c7ec805d000e02446a9809f0772388497c93391ca90176003809f00c9001e003805d00ee3a6c7878e4b19ea38842f6900c80ef01742a18c0b000e01f4048807700ba007466a8e031be200b493b84ed232901de003805d0a86302c03b807d87060ea401a837309ea272c269810113863fcc334863b0d7a1b0c304840f067e3e64252819f278101de048805d003a01dc66e80070b7a4bc488383df07c6464c67640778122017400e800700ee01f469d900d0996352a03ec10109a6053403e40778122001c02e801d1eee04041bc87270112032404c80850dbe3a54750803d0a6e00cc81880768193134c0a6407da2521dbc3b686e11d2a01f40b0907700020544042812306923baa03ece1f1b3601f48698e4881130dec69d405d80ba380402e8091000e3354702804f020202247d28dfd202e1b7c74880c91c0604741a480d11af103265f680c8811334c41dc92f91be10176003808900ba302c6788fa51c8e405c36f8e950dce1cb46a78e5509a2040402780c91ca6085c7509077007a1bfc0f682391daa07e481889f904560e741d193b480bb0224003805d19ea036c5d08ba30706040401a810907220e541cb86f5240640c4884410997460dcc0e9837081b72e84064cfb70cda0f041c184d10a7a042c7ac89d51e2608a41ca80c912bd01760488089000e013c0808fa500ba2ed46a98d4b202e036c36f811d069235447488d1701a34c247f4881f1daa231a02ecfa50422013c1dc81091c9600ac09b9017237a1b9c36f86e30dca4d9c2be8e910df23a9c6ce805d01a1042626883831f4a042493586e70dbe1e3474a81811c9219b429e810b1eb23c4c10a847f12bd04261dc8211009e00ac09b9017237a1b9c36f86e30dca15f43c68e910df23a9c02e80d102123edc5e980da821304740c08d9a81a3111c0598fe91e8e11d406680d106620a6c3a287010c3501761ef846700b9036e80b813709a204041c189c304220f043368fb706923ecc314864b02fe036c1ca895f13aa1bd4064c0c91fd5022604880890212387472a81391c8d04260848cf50422072a084c091028a001c044816f1c322fc469d926b0dce1e340c08e1f078219b47db93370e9a042429e816282df24dc048416393aa0322044c091011238741268cf08113117c04485f709e6)))) (q (q (q (ReplayFast.packedGroup 6 0x33a001c0670312019c07580e30012019c05480f1074e150c2ce80030cfe37fc1e18e030cbe07244f540e380ce34c403380090152038c078d0091c01038e1d3854319aa16745cc8105249a0dac024806b829649c2004c067001237f2033c06718e6019c0048c81038e3e340048067190201ac0248c41185a4764936912880d701ac8048c8480d704649248c870a564b345c48c2d189e00ac04c901f253e1b9c256857d07de0fd2033cf8d00ce00240358d3b007e38641d78f9f00924f8470d80e325d63612071c4e307be4362035c11900d63b04071810920c63b04024900908ba3662071c049248a0de41f7803901c635445db852b216a1dbc3ce91fd03b60fd42648d4c81c749141bc83ef007e4f940788e4f0992429c22e8d9a80d7352c7e480f880cf3e34035800919ba019c0538e1f01c63e5c69040e3820a387c0128dc7070218dc84a876f0eda07b43708e951e464dac09182151d8a0824129824f072e0e8c13f859880cf00240358cdd00ce038c6a283b90702135c08540e382320024035806719ba135c07186370ede1b8479182130131038e1c080e281fb3fb49b540e3a16a1dbc3708f2301c62ecc032809881c742d43b68e95004a0edc84a81ed26d608541a291dd04a213642cc406799ba34fc71886370ede1db43708e951e464dac10a849300cd02de94b8e5680d7002408c80e3020e01ac05b8d510c6e1dbc3708f231e2a03f404c40b7995201ae0358115016e402472940b7889a13243d28123016d04568048cf080d701ac22684c90f4a048c9e78f2280d733cc5d1852b221e18dc10a876f00d61e741f684c907e9041e6768d4b221e47d410a876f0dc23c8c2498074820b0e049c0912881c7002408c8f6501c6041c08281151aa214ac8f8811d0ede4164024411d87de2edc92484d7023a345a08acf6502320454727852b1f1e0de48f8812927020122094cc0907de492426b8d97023b0fd43d086e9203d045601f811527c2012208ac4d71f1e0de4085c34523b904160718105021340246a74105820e038c01f8109020a49248048e8f1b3104268048e4c820f038c0838ca9007e33cc5d18cef0a564f8402483ef2492135c65c916f0dda1e741fa4107819233c2082c20b0091038e7b28d4b1c8a443c8f882150eda081c74a82d122de3652004c00901c631aa081c03b22be1404206837281fb4d9c02440e3801237c407180eb81d234c2071c0e3001234c470182f31af224ec7008447070218dc887818d0ede08547f180110e12081c091811481c7002469880e319a903a67be910e818b00fc9e8404387720312020c03b1d8a13fc49c81d08013010c02080e9001231046278fc9138e0122074c97b00133e3496680e9185a321c0758c41189e321409784470a56405c36f8e9500123ec404d82c1267d03ae0758c2c81d34b3461680e901ef0b3c8de40e9a6ce03a2075cc87202e1b843b7861519122e242cb825681d34b34616894b1905032e4a58c9a8173054c06b40418086010405c40c98a6e00ec27f8ec513a208fc0e84057879e3c8a020c3b701d214ac02b80eb009247bc3ba878d26aa032465480cb009225ec5e8804081d703dc29583b708be3f2431b910f0eda08542498207197201d407540f79f9232a2074c11900ae03a402482cf01ee03e45db8ca90c6e1dbc3c190012036041a07cc0490702259a07bcd4f070203c6528863681d303a47e48ca9174600fc31b876d1d2a40048ab901b1f7503a67e48cf08173010c05c80e91f1a038c67940e99f1a3542071d3cf202d02e67e480b901c6012422e80de81c702e402480cb81e612f4059812d004e111c7a1876f0eee1e0c02c87090e3e1d8c23980cb1e8e06543898ed90ead037e6a880db803a353a05cc97b1ae212f401380f30206345a021cc730086478405c40d18a56111c1db91af22021dbc3b6835706aa1e0c7d884731d9218bc06d40b981a202e206dc62b2095034669d80c980920edc06491ee808304cc02040b981720fe205ec44127ad02e602180bd1f1a372c6a280b901930e0452840bd9f1a028c6a293d91d6e3f141dc803f1b1e0e5c0918fd281734cec6a240b781ee3c8a058c025070218dc84a876f2752345204fcfb10dbd010e7c680431856339c1db8ca7007e18dc3b7876d0e123a540589360808731cc021805781ee405a021cf8d18f604dc80b86df1a8a3a541dc936b042a082424982070a5203ac6c7404181e612f431b83810ede1dc43bb80590db61c7c838903300ae3a640ca83e50016010c02081f3060209ac0eb409d816600bc223812909163ed47ed818515310256875803305b2006405c92ff03a101f6223806e800f001c03e8007002e016c080838309b6270c01a833b0a7a082490185410af6089c114809d1f320ccc12280b70a01022e04582c1012901f62ce8e9b002d01ce03c926a802f005c039807d2402334a03ec073002e01f47c88cd480fb01f480380bd002e01cc1bd807d003a16f492b8cd680fb02f40398017240232945598cd880e7005c6f8800700b6005c6fd837b00fa007404f839f000e016c327801d013e0d240168083002e0cec1dc9129250a43543b784ed07be1b844ab810109b6450c042812305ea0be4775831b04da0a540b4807280fb001c2ce80171bf60dec02d853d00fa435c0648d371a6a4d1c68940c9a6da3802062c3b71a71) (ReplayFast.packedGroup 6 0x1b8479191c100e900a60118003045a4f8a012c0250046000c67291fb1a8500960118003045a007401280410046000c00e802919ce010e1c081f1004e1baa014c02323f6000a012c01d0046000c11680410046329c011801d1a8a008c00e8025000608b401486370ede26bc8e086e10b42021405a89de805314dc69f81f121ae02c2011c07b004600a40218c87190a014e0ac8f4480873104014c02900862544029804300f601dc8ff8ca880a7014c1be83031a95014e02b8fd100460df4014804300a6015c03391a7249e0222033c4d700520df40338d51050a32a41838211223a3cdc1ef935280cb0ebc0f4405780ae014c0148f6b234d015e02b8d4b09a2008c014837d1aa20f8c95384bb1aa6051c7ab8fb70cda257c9838d1680af014c021835f00ae05246564057995200a41be8e7b060e0844370919b223a1dbc23383cc80a7037c011c05300460594047405380ca3102011c08f076e015c02991630046469a029c0571ea60dec02980ad00fe023c03283b7216a1db474a80c318c2314c8c290988187023c85a876f076e118a056c0650ada01ec1a98c3d01aa3112047c0c300cb015c021822d00f60194056817706fa00a41db90d5216a1dc436d817309da4acc1f1931b1a4d01961be8029076e4354959930f07c63f446af405780ae0edc03d8c85267a30b202bc057076e01ec1be8043256642d43b786e100ca4c4465840659e2a036202bc07b00a6015c032808f186a0594613408f88be05ec1db802d011e030c108852b233a26fc74686e70dbe1e3474a8575106241da047c07b076e4cf4623406586fa4acc85a876f0eb6023c0659155256600a41be83b7060e2f0c032408f86fa42d43b7875b0dc24acc04780cb9cf232c2047d2b300520df41db8f23060e48a202bc07b00a6015c616808f00f6014c02b83b7005a3104043807b192e4d9c06540c380f63212047c07b00a6015c1db8c85190230b40708c4e80af0df401492b3216a1dbc37083b700ae0cf46564057a33a015a03dc01d011e321c03d80f9011e30b403d865925c603c203dc08f018601ec0478c411902030c1d8807f003a4b34223812d02ea4f1a07cc37b04ee49ca078c3f12169030e1bd808f018649d461840c386f642d43b786e1062e3bea047c0f10086023c06180f905d103c6021808f01e103e616d80f1803a33cc9598ca881c70c0c72440c381c60df400e8d5101863922071c04300520df41db92b321aa0f8c6a540dd8a6e033a061c95d2005023e1be808f238213844a3409183ba15041c9408f80860df400e808f01220cb41be83b9225203743b6822f1a210246014837d003a398c9e58d60811f0df485a876f0dc20c5c791407b9ea6313a029c05323c2014c021800300f64704061407b8006010c02980911f1a0dec03d802f01c501ee0a586591e1e090c1bd8f65011e03c43b7876d0eb613bc74a939f184e01ec61940f1a4e60f1c64e84b5194102460298f8d0121038e0098c2724f230d2048c0530086000c071809106f60d4c009808f186e063461a40e380a6010c001837b01c630dc8068c9881c7023c017927324ee1dbc27686e127be407c61890b11871035661d8c4701aa3122061cc2d077606cc009409198620eec64b408f9852316404c815680a731ac021c0530006010c048406da236469c7004043811e010c00e805300060d7c70285a100d9023e0018053003a010c071808f02e613b41be802921aa0f7c32692a52121010e04780530006030c4a2801d00520df486683df00864352061c01d00a6380c061808f00a6000c1be8cd5009234c42659381034e3812061c01d00a6380c04784cd089a0eb4029800306fa33547d686dc811f03c402980c3011e34d2078c05300060244029801d00060df402180290359038e1db83b51c29030e029800306fa37f48068cd4812338049e68d3080c7165c32687b309aa159c9698ab508fa139c1ff405380c647fc029408f80060ee4110406787823542029c06300060df40298067002600747b28091011e03c40718d2d0186491a071c37d01c6004a078c01d06fa3594071d27301871dbc32c84ee811f0074014837d25120d941b384ed0f66023c09080c32319023e939876f036a023a048c37d002600747b283ad00520f2486a876f07be1b841d08efa80a7018c001837d00ce004c00e80531aa20df41d6844d24e61dbc2648fac80a70df400983ad089a0d7c1dc803f126a3a1c04880a70992014c0248385030a26c2048c37d0772004c1d6844d099a3eb48a340679952019c001803f0772038c67840678122000c82780671f1a32ca048d30f0005019e9e6800280c73e34031806700060df407c809101e24c8c6b2409186fa03c40488d69247e077c696409180520df40828d2d097a0242082c0a320061d743b893291ada0ad41a784d31a3a03f609d90a081f3000c9f580638006019c95b802901f203f41108d6124ee13b401b8eb90a6e018a07ed2b70442357a07cd2b72621019e7c6806681d70124939876f0dc23062033c00300ce03ac9e5837d002635841dc893501f9030e0618f0a81d7019c0018d050b7a0cf2033c00300ce0df4939876f0dc23bec18b801280cf000c03380eb01e30edc19e40eb995a340c01f83b701c73fb449a809a80cf000c82785bd2621000e001806718d5000e03380031be1002629b8ec51d62)) (q (ReplayFast.packedGroup 6 0x3ae467680659e62000a029c597213d010e00284c11c4100960128d4f00a6010c032837b04010196029806523fe019c021405380a6000c116805880a7014c0128e0080a7010c5bf805280db054c81e405380a605ec0018043004a01948c1837b0606391a033c37b008600940ef8e4680a7010c0298b7f00a6000c03280a123be0122032c02519e1015626890e280a7009400180071b7d010e01280051c390096012804300a600b41b68f148087009402980550086019449b8d1e80cb00947d3805280ab001400183bb002d014e02180051a75010e01283b9267a0094021822d04220ee4001800700924974029800517e600cc04180ab0e1a00ac78a89bf060e0c3403c84b706f2388470f8e1b01ce1d32021c025000a010c6f8802d00d9010e00181f5000607fc01980250772001458f853f0086012499e83b9041a0b040028209042a043c86b8d848087000c01981ff000a2c7c29f8209043e40a42dc80a508c10096012804303262acc6a640438086006c001822d000e01248ff805500a5010e01280050006006c03a8065000e37dc6db93031bea34bc8dc876f0eda1c24021406580ca019a03ac003075e41d403a4067800600140248d3b1c32079403340439d2a1f0c05740258086009403d80771bfa352c0b2822301c901ee0018043000e009400280491c32337402ac00500a901de1bd8003000e0c0a03ac0051be101a61f1809c8087010c08f800280cf00144e38d8480cb000c01891c680a7001470c40438222006a012c44d004a0f0403280250036014c6544025a3fe0092020c0051c3d0096012800519e6335466e8165195100960019183003616f497c401b800a337200cc003000a3cc400b4005800a006c06d8018800b00940018041000e0124021800500363e946a540438082006c6984025800601040038049004a0eac00d870d00322edc1c18fa51fae352c1ef81330ee6353401cc26312790096654801b800601040128019003a3e94723803919e20ee400d4039804a006400e80030082001c0248c0d0e1a0eac1c18fa51fae39fc72383df0bd20fac09987730a7239340f189c71b3100960018041000e010c04180ab004a0ee43868019006a00e40338211000a30141c182a301ce25340a98d9480cf010400d8dfc808700940018041000e1c34021806708be0e0c7a984990315019e1d5802500060104003870d0032019c13193a523fe12640344067804a000c01a916300ce4bd47224043804a000c00c80ff0546010a034c3831279019e8b18f531fc6048c0344059800e0122021c9c7197101067c6801880733e94001401980063e9400c40058422001200dc003000e03da00cc01b0032000c6028007014a01341a2803503fe480c9be826f26c5006e00c8d4b1c9224ec00c8e47003637f401c807319d900e6602870d00060e0c0c5401b809230143868003006a41846768f150dc21dbc85a837903fe006a014c13d2731006600c8e9b0005006600c80258092000c011c5a9000d006600c80231c06354472983b9138e366c7a9925f19e5008e00c84bd0006008c7008d4f235e085c3b787750eda1b8402c872d1d2a41dc750803d0002002c8518cf102660e0c7eb83df019a03bc0c18f2703da08e2011c3b7003212f48d7852b0ede1dd43b687090f1a4d5401183ab004a3f8c9d281230086345a012c4bd235e1dbc3ce83ab0a56000c05f84ed0e72152c9d2862f0c5614ac25e91af0eda02f41db93ad0eea1e349aa8e95092e2f440e180ed0aea41dc283844302b61cfc3eb922080470edc00c80231a62497c654402382f6006405584bd076e16748de807f097a1ffc8808443088a46bc1db93ad0a561dd43c693550eda3a543b7879d19aa2e7c65c81c320ee0ddc283815b0b560b443a582c31339006600c80031aa21b648308cf280330064830800280330edc25e8019237a32a200cc3b7097a46f44e3817b0e1a000c01a8ba3197200648f2849324063bd2002d2050dc21dbc25e83cb070e0e240018035240a04d42a64003804600a4639802900060ee4620400380ee00a40018c8107de01d4002849b22764b62002c0750052000c64083a700ee019c62e40038046000c01c802917122e1c03b802504224974024807b095a12bc25d8c83191219b47db8c4f188200140a887ab2126257c020407ba37a00e203bc023000600e401282110052321c62082af0f36085c29290e080eb008c001802503ce00e2020c455008100e601480391859019e0148b89170e12dc2608c8319123de4226905d031e192202bc2d11e79010e1db852b0102098406881551eb500a60118003004a00a41088e7b0dc21dbc8fd8eaf0c6e08547a28d508083115c08140298052008c0018433195100a601c80231a7603a40144039858a008c5e080028053008c00180291a76010c70f402980720b1401440398046000c2198d508053008c001818703e20e048f690b4804b00946428025004624ec6394025804a00a47298381018a037a014c0230006009431b876d1d2a3f0c6a74025804a00a401c4025807240240124039803a008c0018c0b045a010402b8e1f181e00e427f9001191e04347f981172036168431d848480af06ec0118003216a1db474a8fc3127634ea020c01d0046000c0208cf323f6037a020c02515760de40118003008207c40139095195101061db83c90ede) (ReplayFast.packedGroup 6 0x134101401780ba126c151803900ba3e94029847907de0e9c00b812b029619140134053819a032c74780b48073009402e82c5002d009e7d4844f22bd005e0c3801d015e005c02f803900aa084401392050dbe3a5474880030086054c8e580c1012d009e01c8055002e017c013805d0086014c001815321e6023436f83871d2a3a44056809680ab00e400b805f1f1a01040a9812700a9005e0c3801d015e009c22c805f1f1a00e4047801b1faa084490286df1d2a005c7a481510006025c10a8056811f009c047805c80bf00e402e8fa50122061c02f801e812301747d280270072020c7c680ab003a006c0578019018a038414f84cf080a02dc97f8724807300e4048802481733fcc5cb915e8073009c02e8383018a009400c83ab007102de22c816c815b085479f8112811f0f04141801e80bf02e402140558f620e1c04640538246049c02983a720a1009e0c3802700be0a8c06f808f011201540158131007e0392047c3bd02623c5487f86df1d220352046d0ff0005017e013801d00be046c05682a301be35c477f82111f1a019202fc05d1f4a0e0c01a80270546037c02f805501ae023a02fc08302e2053c09880df126202ac414805d011a12cc3c48a0507be13741b885950722017c184408da09a014a013c02701760234027809181d60172046c0b7011a141404840bb8006009c02e80251fae0f7c05d8187003e00b4834800b1f96010a05dc97b00b9009e02e8027038e0172013cfa5016e02ec046802724da099202fc7671d2a25a4294805e81c3061c00f8fd5002d01a61a98fbc80bb007404080af00ba4cb4031cf8d00350176001805d0101017e1de815d0966110424a908480bb018c02e80af00be007a02ec0631f1a02bc00381871e2a1b9c36f857d1d2a006c1088eab07120e3429487ad00ba010a031cf8d004a03840578069000e018c27980e880d3007c1518069008503c6059812522f103b603f844702a60e3a070d1ff0049037e06f80e080d313cc0344009800e0022075cf8d177903a67a98d710a7a143410640e787160192072c7b1070e40f2071cf530081037606e907681bf054c06f404b807613fc025406180c21bb484c409f825e027c920409d813a021c72340e182be046a06fc15d00a903760a9804281b743ac16b80948003000495a40d580024af2068c00117ad033e0008e66819b00045c640cb80022f6a063c001182903160008bfc818700046ef40bf80022fea05dc001185d02de0008cc8816b000460b40b180022f9a057c0011c7d02b60008ddc81430004705409d8002381a048c00119ed023e0008e58811b000467c408980023232040c0011c2d01ee0008e2280f3000471240778002371203ac00117ed01c60008e2880cf00047044065800236ea031c0011bb1016e0008d8680ab00046d040538002367a024c00118a1010e0008d92808300046bd403180023902016c0011c7900960008cea803f000471d401b800237ea00cc0011801005e0008e42802b000462f4009800231b2002c0011a91000e63f800180060004012854301bd000e004801900360dec0018001009247cc6a5400386f6000c0198001004a001400b80a5020207fc0388053002a13b4236875d0ee24b046a584bb1aa5006600d8009003203aa004c009003e08b4012902f000600c403340098006007c11680070012006c0008cad033a328a00fc003004a007c82f80070012006c0008d35033a347a004c01b005a08b41bd800924e500b601280010006007c82f8d30803f0004654401b800a000469d40098ede1d6c0018033004a007429b90eb1d8a066438880cf039a08ac276829106c600241ef82e305c20e6a004c0250a86302c04880dc800300240418003006600942a18c0b003a000411680070156007c0208ec500aa066438884ed045604c414882752045000600d8009000200942a18c0b003a001470f8e0306f64c3472483ad00c602da00dc0090002000c01983b9004a00740028e1f1c060dec024802d03fe029403280531fea392472b80150976355a004c01b00860104001822d000e00041bd9425001101060128001003a0102021c0010006009400e801b20be380a00dc001004a00746794009804a0074071400180860004004802d00b5000603c800906f6010c00d81610002016e93b84ed00ab000c0198025003a012a00dc04319a9002600f83b900aa006c004807700ea01ea004c043004a0eb400180330a86302c00e90eb1d8a00240cc8711039a043411589af05c20a4405d805a8037006c03cc025205e010c001803300cf007402cd0eb1d8a0b840cc81cc8087019c02c801f008601dc03d8059077201e4012407b800a436c70c4043803e00942a18c0b075a018c0218059077247a203ccfed00e901de0bd8005149d01d63b7876d0dc23a543e4808480b30164033d2730eda3a541dc802500063b147ce821509da026c000927680b3000c012905f0035007e00f804880ab3fb4012401f803e015401280050006005c05281ff0066150c6058a9706f23fd45f99129007a0d2c3b6808d049d015601680050006005c05281ff00660ee454b83791fea4e0c942401f80060164001801f014a012200fc049004a3ae400181ff00a62a5c1bc800500663fd4033801b08be04042a18c0b00ea12b4063801f0696480c02a8fc680eb0ee41e24067804a))) (q (q (ReplayFast.packedGroup 5 0xc4006801d030d0036006811900363c5436f8e95077e004c76290eb042a087c160809b021e00f40018019008600cc04a8020801b005404080af09e60032011d3170081003678a86e70afa1b8c3ae8023001a02bc1a986e900de14ac02383bf0dbe3a5402286e50e3a3a443c6813100563bcc1b483e107ce4dec9aa8611006a00b40ae901d210a085410c80290daa124c068402d8c2202fc3b2802d272e112a01ac50704bd00b630887650e7e112c3a2830501e100a69aa865f097215c40c88507017e03d2011c3bf1e2a1b7c74a809b00464c5c02140138026005c00e80290dbe3a5401680f301863f0c032402d802a004c01486df1d2a00b437186db007e00ac836402d80a63f0c6f840298026007479c8f1501cd004e00980150101004e01f8017003a0dfc0098f8701860efc7f6804c804704c4015806c802b008c00a80170095008e0648015815e01540118029005a405c37186db0dbe3a5429583bf002a4f5401a93171cea000a01ac01d0106029c00b802b009200fc73a80f3042a01440f681ee802b007404190170dbe3a5437480a7077e04dc22f8015029e35c43ef807c805b0e0c01a802d03fe0074058822d023204dc01590170dc63e7490181cd0df249948848f9904d23dec0f5402d8a563c549ea86df008614ac05e8035045a046401680b51f3a480c2a0850124ca3e64940402d845a046400c8f9d0a82435c27c8397017100a6039801a802b005498b8e748047007c00e81871f4a000c01f926d1f0d007602a801d042e04641df8029042a15042498209040e14a41cb853f0582008c015801900863fcc747809f005a01ac00f402980523fb400e4029803a005c011803f0052033c03883bb20f20282014c215004600ac10b8119005200e49ee8e1c80730efc29583bb040e082416083970a7e00e403d809f05a2016a01cc07509ae0caa014c3bf0046013c01580831c0202a46f880391cf213cc1bf84d70eb646c47d0401d804601541df801d009a020200ec02300aa0efc73a86ed0dc200740578023202e00fc01589a1010a046404c9249013a0d140638493005200ec99a821d04da091202ac0170061014e02e8070803b00740188023077e39d437686e1202e007c01183bf1cea1bb43708f0f0046135c109846901323bec02d8e8f00f100e61df837f201a00e47078215074a40d2026c37f007300ac73a8a630dda1b843ad93951df5008e01c80030046020201cc003000e08b408c80a502023cc401c81ff1f9a0de4794801f0032010c1a586fa807307fc7e683792382004a00bc01d015e00e400b821100c5005e00b804d0072007c223808a809b0a8c0214027800e) (ReplayFast.packedGroup 3 0x54700806f001e004a00bc0af002b003400b8eb9205e00dc29b820921d60164170823d1ea1004e8b88040801b003401240038006006c00a801900060c2c00b84d10026032c0518147068a024c0de81c1072e05ac81480fa802b006426883e3005e04b405980a3028e0d140de81c102a203bc38340138146059c09d80150c32004c837895e800708b4003801908de000a00cc081001a00947e4802703110056051834f01f9004e09d90ed0551003600e800d002a004c37686e10032036403b4019a586004e0068055002600ac750803d0052031400180190066021c01080db015d00a602a800d003a03740c3400d802e)) (q (ReplayFast.packedGroup 2 0x34c03c4013802600567a98042802300447ef401380aa14ac1df818701da003c8b8400980aa0efc0048141028e0104032844701664e243878012801301541df807f205e3f8c7008df10a560d4c00a806500060024033803f00d241fc3798023013500567f18df106a601548178e010a560efc07680e28027) (q (ReplayFast.packedGroup 1 0x44001c4470a560efc030806f00161c3c9c44001802e002400980071ea6015400c804900060b1400080d300b5006602a8217088e0b1400187990112) (ReplayFast.packedGroup 0 0x1400091ff0019000600f800d000247840c38055002a005c001800f077e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29119 : (runProg 6 (evenMask 217) (s29119,get4 s29119 0) p29119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h52 h56 h71 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4036 u8 8) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1029 82),(R Z5038 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u108 Z2197 108),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3052,(R (R Z7657 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4356 u56 56) u86 86),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1382 91),Z5301,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2378,(R (R Z6850 u35 35) u99 99),Z2378,Z2378⟩,Z3265⟩,⟨⟨(R u108 Z609 108),Z4652,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1559 27),(R Z5613 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2587 82),Z7022,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3434⟩,⟨⟨Z781,(R (R Z4810 u8 8) u86 86),Z781,Z781⟩,⟨(R u52 Z1837 52),Z5966,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2842,Z7340,Z2842,Z2842⟩,Z3742⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4108 u56 56),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1178 85),(R (R Z5098 u56 56) u86 86),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2261 108),Z6656,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3143 121),(R (R Z7740 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z391,(R Z4456 u56 56),Z391,Z391⟩,⟨(R u27 Z1400 27),Z5379,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2429,Z6883,Z2429,Z2429⟩,Z3297⟩,⟨⟨(R Z670 u69 69),Z4708,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1597 91),(R Z5747 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2661 52),(R Z7072 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3477⟩,⟨⟨Z812,(R Z4847 u8 8),Z812,Z812⟩,⟨(R u101 Z1899 101),(R (R Z6066 u35 35) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7372 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4176 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1235,Z5152,Z1235,Z1235⟩,⟨(R u37 Z2278 37),(R (R (R Z6739 u35 35) u71 71) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,(R (R (R Z7774 u35 35) u99 99) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u10 Z471 10),Z4528,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1447,(R (R Z5450 u56 56) u86 86),Z1447,Z1447⟩,⟨Z2455,Z6931,Z2455,Z2455⟩,Z3313⟩,⟨⟨(R u94 Z705 94),(R Z4762 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1643 94),(R Z5779 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7132 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3589⟩,⟨⟨Z829,(R (R Z4872 u8 8) u56 56),Z829,Z829⟩,⟨(R u101 Z1998 101),(R Z6158 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2942 121),Z7432,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3864⟩⟩,⟨⟨⟨Z175,Z4252,Z175,Z175⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5184,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2332,Z6787,Z2332,Z2332⟩,⟨Z3232,(R Z7809 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z548 91),Z4588,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1532 94),(R (R Z5490 u56 56) u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u57 Z2490 57),Z6995,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩,⟨⟨Z747,(R (R Z4784 u8 8) u86 86),Z747,Z747⟩,⟨Z1726,(R Z5848 u56 56),Z1726,Z1726⟩,⟨Z2800,(R Z7161 u71 71),Z2800,Z2800⟩,Z3639⟩,⟨⟨(R u91 Z967 91),(R Z4892 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u10 Z2126 10),(R (R Z6314 u35 35) u99 99),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2976 121),(R Z7467 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R Z5073 u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R Z2222 u99 99),(R (R Z6584 u35 35) u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u108 Z3097 108),(R Z7662 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4384,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z5315 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R (R Z6855 u35 35) u99 99),Z2382,Z2382⟩,Z3271⟩,⟨⟨Z618,(R Z4660 u56 56),Z618,Z618⟩,⟨(R u27 Z1566 27),(R Z5676 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2601 52),Z7028,(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3443⟩,⟨⟨Z789,(R Z4816 u8 8),Z789,Z789⟩,⟨(R u37 Z1880 37),(R (R Z5996 u35 35) u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2855,Z7356,Z2855,Z2855⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1189 85),Z5104,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2265 108),Z6715,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3158,(R Z7746 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4472,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1404 27),Z5401,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2433,(R (R (R Z6892 u35 35) u71 71) u99 99),Z2433,Z2433⟩,Z3301⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨Z1626,Z5751,Z1626,Z1626⟩,⟨Z2700,(R Z7077 u71 71),Z2700,Z2700⟩,Z3540⟩,⟨⟨Z817,(R Z4856 u8 8),Z817,Z817⟩,⟨(R u101 Z1937 101),Z6080,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2924 57),Z7383,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4200,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1245,Z5156,Z1245,Z1245⟩,⟨(R u37 Z2291 37),(R Z6746 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3196,(R (R Z7785 u35 35) u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u10 Z478 10),(R Z4540 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5461 u86 86),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u108 Z2462 108),(R Z6938 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3317⟩,⟨⟨Z712,(R Z4767 u8 8),Z712,Z712⟩,⟨(R u94 Z1648 94),(R Z5784 u56 56),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2771,(R (R (R (R Z7137 u35 35) u71 71) u99 99) u104 104),Z2771,Z2771⟩,Z3595⟩,⟨⟨(R u82 Z925 82),(R Z4876 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6236,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7448,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3874⟩⟩,⟨⟨⟨Z184,Z4276,Z184,Z184⟩,⟨Z1307,Z5190,Z1307,Z1307⟩,⟨Z2342,Z6819,Z2342,Z2342⟩,⟨Z3240,Z7834,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z557 91),Z4604,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1539 94),(R (R Z5504 u56 56) u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2525 121),Z7000,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨Z757,(R Z4791 u8 8),Z757,Z757⟩,⟨(R Z1737 u38 38),Z5852,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2804 u86 86),(R Z7170 u71 71),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3666⟩,⟨⟨(R u91 Z982 91),(R (R Z4899 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2144 108),Z6328,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2980 121),Z7478,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z5078,Z1111,Z1111⟩,⟨(R u108 Z2253 108),(R (R Z6598 u35 35) u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3111 57),Z7676,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4416,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1391 91),(R Z5326 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R Z6861 u104 104),Z2401,Z2401⟩,Z3280⟩,⟨⟨Z640,Z4676,Z640,Z640⟩,⟨(R u91 Z1580 91),(R Z5703 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7053 u71 71),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3456⟩,⟨⟨(R Z799 u8 8),(R Z4839 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1889 101),Z6018,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2887,Z7361,Z2887,Z2887⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4144,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z5113,Z1203,Z1203⟩,⟨(R u108 Z2269 108),Z6725,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3180 u30 30),Z7757,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z406,Z4488,Z406,Z406⟩,⟨(R u91 Z1424 91),(R Z5408 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,(R Z6898 u71 71),Z2438,Z2438⟩,Z3305⟩,⟨⟨(R u10 Z682 10),(R Z4751 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1630 u30 30),(R Z5770 u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 Z2729 101),(R (R (R Z7109 u35 35) u71 71) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3564⟩,⟨⟨Z821,(R Z4861 u8 8),Z821,Z821⟩,⟨(R u101 Z1941 101),(R Z6130 u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),Z7390,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3841⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4220,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1249 u86 86),Z5163,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2310 101),(R Z6771 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3200 94),(R (R Z7790 u35 35) u99 99),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u10 Z484 10),Z4556,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z5469 u56 56) u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u108 Z2468 108),Z6945,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3337⟩,⟨⟨Z724,(R Z4774 u8 8),Z724,Z724⟩,⟨Z1657,(R Z5798 u56 56),Z1657,Z1657⟩,⟨(R Z2778 u38 38),(R (R (R Z7143 u35 35) u71 71) u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R Z4881 u8 8),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨(R u121 Z2093 121),(R (R Z6257 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),(R (R Z7456 u35 35) u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3880⟩⟩,⟨⟨⟨Z188,Z4296,Z188,Z188⟩,⟨(R u27 Z1363 27),(R (R Z5218 u56 56) u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u38 38),Z6827,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3251,Z7847,Z3251,Z3251⟩⟩,⟨⟨(R u10 Z567 10),Z4620,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5508 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u52 Z2552 52),(R (R Z7006 u35 35) u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3388⟩,⟨⟨(R Z772 u71 71),(R Z4798 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1760,(R Z5858 u56 56),Z1760,Z1760⟩,⟨(R Z2827 u56 56),(R (R Z7298 u35 35) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3691⟩,⟨⟨(R u52 Z1008 52),(R Z4903 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z2155 108),(R (R Z6534 u35 35) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7643 u35 35) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1168,Z5085,Z1168,Z1168⟩,⟨(R u108 Z2257 108),(R Z6619 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3136 121),(R (R Z7735 u35 35) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4440,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1395 27),Z5372,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,Z6872,Z2414,Z2414⟩,Z3293⟩,⟨⟨(R Z665 u69 69),Z4692,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1590 91),(R Z5734 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2651 52),(R (R Z7060 u71 71) u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3469⟩,⟨⟨Z806,(R Z4843 u8 8),Z806,Z806⟩,⟨(R u101 Z1894 101),Z6040,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7367 u35 35) u99 99),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5138,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z6730,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3184 u30 30),Z7762,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1428 91),(R Z5414 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2445,(R (R Z6923 u35 35) u99 99),Z2445,Z2445⟩,Z3309⟩,⟨⟨(R Z695 u30 30),(R Z4756 u8 8),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1635 94),Z5774,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 Z2738 101),(R Z7116 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩,⟨⟨Z825,(R Z4866 u8 8),Z825,Z825⟩,⟨(R u37 Z1962 37),(R (R Z6138 u71 71) u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2936 121),(R (R Z7425 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3860⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4236,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1253 u86 86),Z5180,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u101 Z2317 101),Z6777,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3204 94),(R Z7803 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u27 Z531 27),Z4572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),(R (R Z5477 u56 56) u86 86),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2477,Z6979,Z2477,Z2477⟩,Z3352⟩,⟨⟨Z729,(R (R Z4780 u8 8) u56 56),Z729,Z729⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5812 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2790,(R (R Z7150 u71 71) u104 104),Z2790,Z2790⟩,Z3632⟩,⟨⟨(R u27 Z941 27),(R Z4886 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R Z6262 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R Z7462 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3885⟩⟩,⟨⟨⟨Z192,Z4312,Z192,Z192⟩,⟨(R u91 Z1378 91),(R Z5281 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,Z6843,Z2367,Z2367⟩,Z3260⟩,⟨⟨Z596,(R Z4636 u56 56),Z596,Z596⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5555 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u82 Z2577 82),(R Z7011 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3415⟩,⟨⟨(R Z776 u71 71),(R (R Z4805 u8 8) u86 86),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1818,(R Z5870 u56 56),Z1818,Z1818⟩,⟨Z2837,(R (R Z7334 u35 35) u99 99),Z2837,Z2837⟩,Z3716⟩,⟨⟨(R u82 Z1018 82),(R Z4975 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7650,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4028 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4040 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R Z5052 u56 56),Z1032,Z1032⟩,⟨(R u108 Z2200 108),(R (R Z6578 u35 35) u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R Z3075 u44 44),(R (R Z7658 u35 35) u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z247,(R Z4360 u86 86),Z247,Z247⟩,⟨(R u91 Z1383 91),Z5302,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2379,(R (R Z6851 u35 35) u99 99),Z2379,Z2379⟩,Z3267⟩,⟨⟨(R u108 Z610 108),Z4656,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1560 27),Z5616,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u116 116),Z7024,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3437⟩,⟨⟨Z783,(R (R Z4811 u8 8) u86 86),Z783,Z783⟩,⟨(R u108 Z1859 108),Z5968,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,Z7341,Z2850,Z2850⟩,Z3743⟩⟩,⟨⟨⟨Z35,Z4112,Z35,Z35⟩,⟨Z1181,(R Z5099 u86 86),Z1181,Z1181⟩,⟨(R u108 Z2262 108),Z6664,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3144 121),(R Z7742 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z393,Z4460,Z393,Z393⟩,⟨(R u27 Z1401 27),Z5381,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2430,(R Z6886 u71 71),Z2430,Z2430⟩,Z3298⟩,⟨⟨Z671,(R Z4712 u56 56),Z671,Z671⟩,⟨(R u91 Z1598 91),(R Z5748 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2662 52),(R (R (R Z7073 u35 35) u71 71) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3483⟩,⟨⟨Z813,(R Z4849 u8 8),Z813,Z813⟩,⟨(R u101 Z1901 101),(R (R Z6068 u35 35) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7374 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4180,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,(R Z5153 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2281 37),(R (R Z6740 u71 71) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u94 Z3193 94),(R (R (R Z7775 u35 35) u99 99) u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u10 Z472 10),Z4532,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5451 u86 86),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R Z2458 u44 44),Z6934,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3314⟩,⟨⟨Z706,(R (R Z4764 u8 8) u56 56),Z706,Z706⟩,⟨(R u94 Z1644 94),Z5780,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2753,(R Z7134 u71 71),Z2753,Z2753⟩,Z3591⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z4873 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z6160 u71 71),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨(R u121 Z2943 121),(R (R Z7444 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3866⟩⟩,⟨⟨⟨Z176,(R Z4256 u86 86),Z176,Z176⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5187 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,Z6788,Z2335,Z2335⟩,⟨Z3233,(R Z7810 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1533 94),(R (R Z5495 u56 56) u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2511,Z6996,Z2511,Z2511⟩,Z3375⟩,⟨⟨Z751,(R Z4787 u8 8),Z751,Z751⟩,⟨(R Z1733 u38 38),(R Z5849 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2801 u86 86),(R Z7164 u71 71),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩,⟨⟨(R u91 Z971 91),(R Z4893 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u10 Z2135 10),(R (R Z6316 u35 35) u99 99),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2977 121),Z7474,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5074,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u108 Z2250 108),(R (R Z6590 u35 35) u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3100 u116 116),(R Z7665 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z4396,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1388 91),(R Z5318 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R Z6857 u104 104),Z2388,Z2388⟩,Z3274⟩,⟨⟨Z621,Z4664,Z621,Z621⟩,⟨(R u27 Z1570 27),(R Z5689 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2641 u99 99) u116 116),Z7029,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3445⟩,⟨⟨Z790,(R (R Z4822 u8 8) u56 56),Z790,Z790⟩,⟨(R u37 Z1881 37),(R Z5998 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2856,Z7357,Z2856,Z2856⟩,Z3750⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4124,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1199 u71 71),Z5105,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2266 108),Z6721,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3166,(R Z7747 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4476,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1421 91),Z5403,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,(R (R Z6893 u71 71) u104 104),Z2434,Z2434⟩,Z3302⟩,⟨⟨(R u10 Z676 10),Z4728,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1627 u30 30),Z5752,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u37 Z2703 37),(R Z7079 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩,⟨⟨Z818,(R Z4857 u8 8),Z818,Z818⟩,⟨(R u101 Z1938 101),Z6084,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2929 57),Z7385,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1246,Z5159,Z1246,Z1246⟩,⟨Z2299,Z6767,Z2299,Z2299⟩,⟨(R u94 Z3197 94),(R (R Z7786 u35 35) u99 99),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u10 Z480 10),Z4544,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5462 u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2464,Z6940,Z2464,Z2464⟩,Z3319⟩,⟨⟨(R u94 Z713 94),(R Z4768 u8 8),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1649,(R Z5785 u56 56),Z1649,Z1649⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7139 u35 35) u71 71) u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3596⟩,⟨⟨(R u82 Z929 82),(R Z4877 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6248,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2948 57),Z7451,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3875⟩⟩,⟨⟨⟨Z185,Z4280,Z185,Z185⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z5193 u86 86),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2345,(R (R Z6820 u35 35) u99 99),Z2345,Z2345⟩,⟨Z3241,Z7835,Z3241,Z3241⟩⟩,⟨⟨(R u91 Z558 91),(R Z4608 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1542 94),(R (R Z5505 u56 56) u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2537 u81 81),(R (R (R Z7001 u35 35) u99 99) u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3382⟩,⟨⟨Z760,(R Z4792 u8 8),Z760,Z760⟩,⟨Z1752,(R Z5853 u56 56),Z1752,Z1752⟩,⟨(R Z2805 u86 86),(R Z7171 u71 71),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3670⟩,⟨⟨(R Z985 u81 81),(R (R Z4900 u8 8) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u108 Z2145 108),Z6332,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),Z7481,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),Z5082,(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u108 Z2254 108),(R (R Z6600 u35 35) u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z3112 57),Z7677,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4428,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u91 Z1392 91),(R Z5359 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R Z6862 u104 104),Z2404,Z2404⟩,Z3283⟩,⟨⟨Z642,(R Z4680 u56 56),Z642,Z642⟩,⟨(R u91 Z1584 91),(R Z5713 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2646 u99 99),(R Z7056 u71 71),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3462⟩,⟨⟨(R Z801 u8 8),(R Z4840 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1890 101),Z6020,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2889,(R (R (R Z7362 u35 35) u99 99) u104 104),Z2889,Z2889⟩,Z3759⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4148,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1206,Z5117,Z1206,Z1206⟩,⟨(R u108 Z2270 108),Z6726,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3181 u30 30),Z7758,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4492,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1425 91),Z5409,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2439,(R Z6899 u71 71),Z2439,Z2439⟩,Z3306⟩,⟨⟨(R u10 Z684 10),(R Z4752 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1631,Z5771,Z1631,Z1631⟩,⟨(R u101 Z2732 101),(R (R Z7110 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3566⟩,⟨⟨Z822,(R Z4862 u8 8),Z822,Z822⟩,⟨Z1958,(R Z6132 u71 71),Z1958,Z1958⟩,⟨(R u121 Z2933 121),Z7395,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4224,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1250 u86 86),Z5164,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u101 Z2311 101),Z6773,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3201,(R (R Z7794 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u10 Z485 10),Z4560,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5471 u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2471,Z6972,Z2471,Z2471⟩,Z3339⟩,⟨⟨Z726,(R Z4776 u8 8),Z726,Z726⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5803 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7144 u35 35) u71 71) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3616⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4882 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u121 Z2096 121),(R (R Z6258 u35 35) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),(R (R Z7458 u35 35) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3881⟩⟩,⟨⟨⟨Z189,(R Z4300 u56 56),Z189,Z189⟩,⟨(R u27 Z1365 27),(R Z5219 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2353 u38 38),(R (R Z6839 u35 35) u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,Z7848,Z3257,Z3257⟩⟩,⟨⟨(R u10 Z576 10),Z4624,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u94 Z1549 94),(R Z5528 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 Z2553 52),(R (R Z7007 u35 35) u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3390⟩,⟨⟨Z773,(R (R Z4801 u8 8) u86 86),Z773,Z773⟩,⟨Z1761,(R Z5863 u56 56),Z1761,Z1761⟩,⟨(R Z2829 u56 56),(R Z7299 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3692⟩,⟨⟨(R u52 Z1009 52),Z4911,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u108 Z2157 108),(R (R Z6536 u35 35) u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),Z5086,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2258 108),(R Z6620 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3137 121),(R (R Z7736 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4444,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1397 27),Z5376,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2416,Z6875,Z2416,Z2416⟩,Z3294⟩,⟨⟨(R Z666 u69 69),(R Z4696 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1591 91),Z5735,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2655 52),(R Z7065 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3470⟩,⟨⟨Z808,(R Z4844 u8 8),Z808,Z808⟩,⟨(R u101 Z1895 101),Z6044,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2907 u116 116),(R (R Z7368 u35 35) u99 99),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3810⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4164,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1232,(R Z5144 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2274 108),(R Z6732 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3186,(R (R (R Z7770 u35 35) u99 99) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z455 u74 74),Z4516,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1429 91),Z5415,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R Z6924 u104 104),Z2449,Z2449⟩,Z3310⟩,⟨⟨Z699,(R Z4758 u8 8),Z699,Z699⟩,⟨(R u94 Z1636 94),(R Z5775 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u101 Z2740 101),(R (R (R Z7128 u35 35) u71 71) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩,⟨⟨Z826,(R Z4867 u8 8),Z826,Z826⟩,⟨(R u37 Z1972 37),(R Z6146 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2937 121),(R Z7426 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3861⟩⟩,⟨⟨⟨Z172,(R Z4240 u56 56),Z172,Z172⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5181,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z6778,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3205,(R Z7805 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z541 91),(R Z4576 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1527 94),(R Z5478 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2480 108),Z6980,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3353⟩,⟨⟨Z732,(R Z4781 u8 8),Z732,Z732⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5813 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2791,(R (R Z7151 u71 71) u104 104),Z2791,Z2791⟩,Z3633⟩,⟨⟨(R u27 Z945 27),(R Z4887 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2109 121),(R Z6264 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z7463 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3886⟩⟩,⟨⟨⟨Z193,(R Z4332 u86 86),Z193,Z193⟩,⟨(R u91 Z1379 91),(R Z5294 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z6846,Z2374,Z2374⟩,Z3262⟩,⟨⟨(R u108 Z598 108),Z4640,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1553,(R Z5568 u56 56),Z1553,Z1553⟩,⟨Z2584,(R Z7013 u104 104),Z2584,Z2584⟩,Z3417⟩,⟨⟨Z777,(R (R Z4806 u8 8) u86 86),Z777,Z777⟩,⟨(R u52 Z1830 52),(R Z5871 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2839,(R Z7335 u104 104),Z2839,Z2839⟩,Z3719⟩,⟨⟨Z1021,Z4981,Z1021,Z1021⟩,⟨(R Z2193 u44 44),(R (R (R Z6569 u35 35) u99 99) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7652 u35 35) u99 99) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4032 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1040 u116 116),Z5066,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2203 108),(R (R Z6580 u35 35) u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u108 Z3090 108),(R (R Z7659 u35 35) u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4372,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5307 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2380,(R (R Z6853 u35 35) u99 99),Z2380,Z2380⟩,Z3268⟩,⟨⟨(R u108 Z611 108),(R Z4657 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1564 27),(R Z5648 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z7025,Z2594,Z2594⟩,Z3439⟩,⟨⟨Z784,(R (R Z4812 u8 8) u86 86),Z784,Z784⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5990,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2853,(R (R Z7353 u35 35) u99 99),Z2853,Z2853⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1183,(R Z5100 u86 86),Z1183,Z1183⟩,⟨(R u108 Z2263 108),Z6688,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3150 121),(R Z7743 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z396,Z4464,Z396,Z396⟩,⟨(R u27 Z1402 27),(R Z5386 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2431,(R Z6889 u71 71),Z2431,Z2431⟩,Z3299⟩,⟨⟨(R u10 Z672 10),(R Z4716 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1606,(R Z5749 u56 56),Z1606,Z1606⟩,⟨(R u52 Z2663 52),(R (R Z7074 u71 71) u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3512⟩,⟨⟨Z814,(R Z4852 u8 8),Z814,Z814⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6070 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2915 57),(R Z7375 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4184,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1237,Z5154,Z1237,Z1237⟩,⟨(R u37 Z2284 37),(R Z6742 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u94 Z3194 94),(R (R Z7782 u35 35) u99 99),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u10 Z474 10),Z4536,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5453 u86 86),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2460 u44 44),Z6936,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3315⟩,⟨⟨(R u94 Z707 94),(R Z4765 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1646 94),Z5782,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2758,(R Z7135 u71 71),Z2758,Z2758⟩,Z3593⟩,⟨⟨(R u82 Z923 82),(R Z4874 u8 8),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6162 u71 71),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R Z7445 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3868⟩⟩,⟨⟨⟨Z178,Z4264,Z178,Z178⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,Z6790,Z2339,Z2339⟩,⟨Z3234,(R Z7811 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1536 94),(R (R Z5499 u56 56) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2516 121),Z6998,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨Z753,(R Z4789 u8 8),Z753,Z753⟩,⟨(R Z1734 u38 38),Z5850,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2802 u86 86),(R Z7165 u71 71),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3661⟩,⟨⟨(R u91 Z979 91),(R Z4896 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u10 Z2136 10),(R Z6318 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2978 121),Z7476,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4060,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z5076,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u108 Z2251 108),(R (R Z6592 u35 35) u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3105,Z7673,Z3105,Z3105⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z4408 u56 56),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z1389 91),(R (R Z5323 u56 56) u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,(R Z6858 u104 104),Z2389,Z2389⟩,Z3276⟩,⟨⟨Z622,Z4668,Z622,Z622⟩,⟨(R u27 Z1571 27),(R Z5698 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2642 u116 116),Z7030,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨Z793,(R Z4828 u8 8),Z793,Z793⟩,⟨(R u37 Z1885 37),(R Z6000 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2857,Z7359,Z2857,Z2857⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4128,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R Z5111 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2267 108),(R (R Z6722 u35 35) u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3172,Z7754,Z3172,Z3172⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4480,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1422 91),(R Z5404 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,(R Z6895 u71 71),Z2435,Z2435⟩,Z3303⟩,⟨⟨(R u10 Z678 10),Z4732,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1628 u30 30),(R Z5757 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u37 Z2706 37),(R Z7080 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3550⟩,⟨⟨Z819,(R Z4858 u8 8),Z819,Z819⟩,⟨(R u101 Z1939 101),(R Z6108 u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),Z7387,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4212,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1247,(R Z5161 u56 56),Z1247,Z1247⟩,⟨(R u101 Z2304 101),Z6769,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3198,(R (R Z7788 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u10 Z481 10),Z4548,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u94 Z1476 94),(R Z5463 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2465,Z6943,Z2465,Z2465⟩,Z3321⟩,⟨⟨(R u94 Z717 94),(R (R Z4769 u8 8) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1651,Z5787,Z1651,Z1651⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7140 u35 35) u71 71) u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3613⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R Z4879 u8 8) u56 56),(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6254,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R (R (R Z7453 u35 35) u99 99) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3876⟩⟩,⟨⟨⟨Z186,Z4288,Z186,Z186⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z5204 u56 56),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2348,(R Z6821 u104 104),Z2348,Z2348⟩,⟨Z3245,Z7836,Z3245,Z3245⟩⟩,⟨⟨Z560,Z4612,Z560,Z560⟩,⟨(R u94 Z1545 94),(R Z5506 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2541,(R (R Z7003 u35 35) u99 99),Z2541,Z2541⟩,Z3384⟩,⟨⟨Z766,(R Z4796 u8 8),Z766,Z766⟩,⟨Z1755,Z5854,Z1755,Z1755⟩,⟨Z2806,(R Z7172 u71 71),Z2806,Z2806⟩,Z3689⟩,⟨⟨Z989,(R Z4901 u8 8),Z989,Z989⟩,⟨Z2148,(R (R Z6458 u35 35) u99 99),Z2148,Z2148⟩,⟨(R u121 Z2982 121),Z7482,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨(R u108 Z2255 108),(R Z6608 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3118 57),Z7680,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4432,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u91 Z1393 91),Z5366,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6869,Z2406,Z2406⟩,Z3291⟩,⟨⟨Z643,Z4684,Z643,Z643⟩,⟨(R u91 Z1585 91),Z5714,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2649 52),(R Z7058 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3463⟩,⟨⟨(R Z803 u8 8),(R Z4841 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1891 101),(R Z6030 u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2894,(R (R Z7364 u35 35) u99 99),Z2894,Z2894⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1212,(R Z5134 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2271 108),Z6728,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3182 u30 30),Z7760,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4500 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1426 91),(R Z5412 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,Z6917,Z2443,Z2443⟩,Z3307⟩,⟨⟨Z686,(R (R Z4753 u8 8) u86 86),Z686,Z686⟩,⟨(R Z1632 u30 30),Z5772,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u101 Z2734 101),(R Z7112 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3570⟩,⟨⟨Z823,(R (R Z4864 u8 8) u56 56),Z823,Z823⟩,⟨(R u37 Z1960 37),(R (R (R Z6134 u35 35) u71 71) u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),Z7397,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4228,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1251 u86 86),(R Z5174 u56 56),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u101 Z2313 101),Z6774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3202 94),(R (R Z7795 u35 35) u99 99),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u27 Z518 27),Z4564,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1483 94),(R Z5472 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u108 Z2473 108),(R (R Z6973 u35 35) u99 99),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3341⟩,⟨⟨Z727,(R Z4777 u8 8),Z727,Z727⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5807 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2781,(R (R Z7146 u71 71) u104 104),Z2781,Z2781⟩,Z3619⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u86 86),(R Z4883 u8 8),(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R u121 Z2100 121),(R (R Z6260 u35 35) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R Z7459 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3882⟩⟩,⟨⟨⟨Z190,Z4304,Z190,Z190⟩,⟨(R u27 Z1372 27),(R Z5221 u86 86),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2354 u38 38),(R Z6840 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3258⟩,⟨⟨(R u10 Z577 10),Z4628,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5538 u56 56),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2573,(R (R Z7008 u35 35) u99 99),Z2573,Z2573⟩,Z3412⟩,⟨⟨(R Z774 u71 71),(R (R Z4803 u8 8) u86 86),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1762,(R Z5864 u56 56),Z1762,Z1762⟩,⟨(R Z2830 u56 56),Z7301,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3694⟩,⟨⟨(R Z1010 u18 18),(R Z4917 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z2160,(R Z6538 u104 104),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7646,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1175 85),Z5087,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2259 108),(R Z6626 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3138 121),(R (R Z7738 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4448,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1398 27),Z5377,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,Z6876,Z2418,Z2418⟩,Z3295⟩,⟨⟨(R Z668 u69 69),Z4700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1592 91),Z5736,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2656 52),(R Z7066 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3472⟩,⟨⟨Z809,(R (R Z4845 u8 8) u56 56),Z809,Z809⟩,⟨(R u101 Z1896 101),Z6062,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7369 u35 35) u99 99),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3811⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨Z1233,Z5148,Z1233,Z1233⟩,⟨(R u108 Z2275 108),(R Z6733 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3187,(R (R (R Z7771 u35 35) u99 99) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u10 Z463 10),Z4520,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1430 91),Z5417,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,Z6926,Z2450,Z2450⟩,Z3311⟩,⟨⟨(R u94 Z700 94),(R Z4759 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1640,Z5776,Z1640,Z1640⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7129 u71 71) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3577⟩,⟨⟨Z827,(R Z4869 u8 8),Z827,Z827⟩,⟨(R u37 Z1973 37),(R Z6150 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7428,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3862⟩⟩,⟨⟨⟨Z173,Z4244,Z173,Z173⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5182,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6784 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,(R Z7806 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z544 91),Z4580,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1529 94),(R Z5480 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2485 u104 104),(R (R Z6992 u35 35) u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3359⟩,⟨⟨Z733,(R Z4782 u8 8),Z733,Z733⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5819 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2793,(R Z7158 u71 71),Z2793,Z2793⟩,Z3635⟩,⟨⟨(R u27 Z947 27),(R Z4888 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2112,Z6276,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R Z7465 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4352 u86 86),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1380 91),(R Z5299 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2376,Z6847,Z2376,Z2376⟩,Z3263⟩,⟨⟨(R u108 Z600 108),Z4644,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1554 27),(R Z5582 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2585 82),(R Z7014 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3420⟩,⟨⟨Z778,(R (R Z4807 u8 8) u86 86),Z778,Z778⟩,⟨Z1831,Z5954,Z1831,Z1831⟩,⟨Z2840,Z7337,Z2840,Z2840⟩,Z3722⟩,⟨⟨(R u82 Z1026 82),Z4988,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R (R Z6570 u35 35) u99 99) u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7654 u35 35) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4033 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4048 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z5067,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨Z2209,(R (R Z6582 u35 35) u99 99),Z2209,Z2209⟩,⟨(R u108 Z3094 108),(R Z7661 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4380,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5308 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2381,(R (R Z6854 u35 35) u99 99),Z2381,Z2381⟩,Z3270⟩,⟨⟨(R Z612 u74 74),(R Z4659 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1565 27),Z5671,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2595 52),Z7026,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3441⟩,⟨⟨Z787,(R Z4814 u8 8),Z787,Z787⟩,⟨(R u37 Z1879 37),(R (R Z5994 u35 35) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2854,(R Z7354 u104 104),Z2854,Z2854⟩,Z3746⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4120,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 Z1187 85),(R Z5101 u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2264 108),(R Z6713 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3155,(R Z7745 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4468,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1403 27),(R Z5399 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2432,(R Z6891 u71 71),Z2432,Z2432⟩,Z3300⟩,⟨⟨Z673,(R Z4720 u56 56),Z673,Z673⟩,⟨Z1616,Z5750,Z1616,Z1616⟩,⟨(R u52 Z2667 52),(R Z7076 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3527⟩,⟨⟨Z815,(R (R Z4855 u8 8) u56 56),Z815,Z815⟩,⟨(R u101 Z1936 101),(R Z6072 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2917 57),(R Z7376 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4188,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1244,Z5155,Z1244,Z1244⟩,⟨(R u37 Z2285 37),(R Z6745 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,(R (R Z7784 u35 35) u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u10 Z475 10),(R Z4539 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1470 u30 30),(R (R Z5460 u56 56) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2461 u44 44),(R (R Z6937 u35 35) u99 99),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3316⟩,⟨⟨(R u94 Z711 94),(R Z4766 u8 8),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1647 94),(R Z5783 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2762,(R Z7136 u71 71),Z2762,Z2762⟩,Z3594⟩,⟨⟨(R u82 Z924 82),(R Z4875 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6166 u71 71),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2946,Z7447,Z2946,Z2946⟩,Z3873⟩⟩,⟨⟨⟨Z182,Z4272,Z182,Z182⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2341,Z6791,Z2341,Z2341⟩,⟨Z3239,(R Z7815 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z555 91),Z4600,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1538 94),(R (R Z5503 u56 56) u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2519 121),Z6999,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨Z754,(R Z4790 u8 8),Z754,Z754⟩,⟨(R Z1735 u38 38),Z5851,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2803 u86 86),(R Z7166 u71 71),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3663⟩,⟨⟨(R u91 Z980 91),(R (R Z4898 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u10 Z2137 10),(R Z6320 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2979 121),Z7477,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z3992 u8 8) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4072,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5077,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u108 Z2252 108),(R (R Z6596 u35 35) u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3106 57),Z7675,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4412,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5325 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R Z6860 u104 104),Z2392,Z2392⟩,Z3277⟩,⟨⟨Z639,Z4672,Z639,Z639⟩,⟨(R u27 Z1572 27),(R Z5702 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2644 u99 99) u116 116),Z7035,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3449⟩,⟨⟨Z796,(R (R Z4834 u8 8) u56 56),Z796,Z796⟩,⟨(R (R u37 Z1888 37) u38 38),Z6006,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2858,Z7360,Z2858,Z2858⟩,Z3757⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4140,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1202,Z5112,Z1202,Z1202⟩,⟨(R u108 Z2268 108),(R Z6723 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3175,Z7756,Z3175,Z3175⟩⟩,⟨⟨(R Z405 u104 104),Z4484,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1423 91),Z5405,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,(R Z6896 u71 71),Z2437,Z2437⟩,Z3304⟩,⟨⟨Z680,(R (R Z4747 u8 8) u56 56),Z680,Z680⟩,⟨(R Z1629 u30 30),Z5759,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u37 Z2708 37),(R Z7108 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3563⟩,⟨⟨Z820,(R Z4860 u8 8),Z820,Z820⟩,⟨(R u101 Z1940 101),(R Z6112 u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),Z7389,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3840⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨(R Z1248 u86 86),Z5162,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z2307 101),(R (R Z6770 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3199 94),(R (R Z7789 u35 35) u99 99),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u10 Z482 10),Z4552,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u94 Z1477 94),(R Z5465 u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u108 Z2467 108),Z6944,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3322⟩,⟨⟨(R Z719 u74 74),(R Z4772 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1652,Z5788,Z1652,Z1652⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7142 u35 35) u71 71) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3614⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z4880 u8 8),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u57 Z2067 57),Z6256,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R (R Z7455 u35 35) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3879⟩⟩,⟨⟨⟨Z187,Z4292,Z187,Z187⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z5213 u86 86),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R Z2350 u38 38),Z6823,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3247,Z7841,Z3247,Z3247⟩⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5507 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u52 Z2544 52),(R (R Z7004 u35 35) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3386⟩,⟨⟨(R Z771 u71 71),(R Z4797 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1759,(R Z5857 u56 56),Z1759,Z1759⟩,⟨Z2824,Z7297,Z2824,Z2824⟩,Z3690⟩,⟨⟨(R u52 Z999 52),(R Z4902 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2154 108),(R (R Z6533 u35 35) u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2998,Z7488,Z2998,Z2998⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R Z5084 u56 56),Z1158,Z1158⟩,⟨(R u108 Z2256 108),(R Z6612 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7733 u35 35) u99 99) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4436,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1394,Z5370,Z1394,Z1394⟩,⟨Z2411,Z6871,Z2411,Z2411⟩,Z3292⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R u91 Z1586 91),Z5716,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2650 52),(R (R (R Z7059 u35 35) u71 71) u99 99),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3465⟩,⟨⟨Z805,(R Z4842 u8 8),Z805,Z805⟩,⟨(R u101 Z1892 101),Z6038,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2900,(R (R Z7365 u35 35) u99 99),Z2900,Z2900⟩,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4156,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5135,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2272 108),Z6729,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3183 u30 30),Z7761,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1427 91),(R Z5413 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2444,Z6922,Z2444,Z2444⟩,Z3308⟩,⟨⟨(R u10 Z689 10),(R Z4754 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u94 Z1634 94),Z5773,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7115 u71 71),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3572⟩,⟨⟨Z824,(R Z4865 u8 8),Z824,Z824⟩,⟨(R u37 Z1961 37),(R (R (R Z6136 u35 35) u71 71) u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),Z7424,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4232,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1252,(R Z5179 u56 56),Z1252,Z1252⟩,⟨(R u101 Z2316 101),Z6776,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u94 Z3203 94),(R (R Z7796 u35 35) u99 99),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u27 Z522 27),Z4568,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1487 85),(R Z5473 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2474 108),Z6976,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3351⟩,⟨⟨Z728,(R Z4778 u8 8),Z728,Z728⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5811 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2784,(R (R Z7149 u71 71) u104 104),Z2784,Z2784⟩,Z3620⟩,⟨⟨Z936,(R (R Z4885 u8 8) u56 56),Z936,Z936⟩,⟨(R u121 Z2102 121),(R Z6261 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),(R (R Z7460 u35 35) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3883⟩⟩,⟨⟨⟨Z191,Z4308,Z191,Z191⟩,⟨(R u27 Z1377 27),(R Z5273 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2355 u38 38),Z6842,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3259⟩,⟨⟨(R Z590 u44 44),Z4632,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5550,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u82 Z2574 82),(R Z7010 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3413⟩,⟨⟨(R Z775 u71 71),(R (R Z4804 u8 8) u86 86),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1763,(R Z5869 u56 56),Z1763,Z1763⟩,⟨Z2834,Z7333,Z2834,Z2834⟩,Z3696⟩,⟨⟨(R u82 Z1016 82),(R (R Z4962 u56 56) u86 86),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z2168 u74 74),(R Z6540 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7647,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4107 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1176 85),(R Z5090 u86 86),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2260 108),(R Z6628 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3142 121),(R (R Z7739 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z390,Z4452,Z390,Z390⟩,⟨(R u27 Z1399 27),(R Z5378 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z6882,Z2427,Z2427⟩,Z3296⟩,⟨⟨(R Z669 u69 69),Z4704,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1596 91),Z5737,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2657 52),(R Z7070 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3475⟩,⟨⟨Z811,(R Z4846 u8 8),Z811,Z811⟩,⟨(R u101 Z1898 101),(R (R Z6065 u35 35) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2909 u104 104),(R Z7371 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1234,Z5151,Z1234,Z1234⟩,⟨Z2276,(R Z6738 u71 71),Z2276,Z2276⟩,⟨(R u94 Z3188 94),(R (R (R Z7773 u35 35) u99 99) u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u10 Z466 10),Z4524,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1446,(R Z5445 u86 86),Z1446,Z1446⟩,⟨Z2451,Z6930,Z2451,Z2451⟩,Z3312⟩,⟨⟨Z701,(R Z4761 u8 8),Z701,Z701⟩,⟨Z1642,Z5778,Z1642,Z1642⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7131 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3578⟩,⟨⟨Z828,(R Z4870 u8 8),Z828,Z828⟩,⟨(R u37 Z1974 37),(R Z6152 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7431,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3863⟩⟩,⟨⟨⟨Z174,Z4248,Z174,Z174⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5183 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R Z6785 u104 104),Z2329,Z2329⟩,⟨Z3219,(R Z7807 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z546 91),Z4584,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1530 94),(R Z5485 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2488,(R Z6993 u104 104),Z2488,Z2488⟩,Z3372⟩,⟨⟨Z739,(R Z4783 u8 8),Z739,Z739⟩,⟨Z1712,(R Z5847 u56 56),Z1712,Z1712⟩,⟨Z2796,(R Z7160 u71 71),Z2796,Z2796⟩,Z3637⟩,⟨⟨(R u27 Z954 27),(R Z4891 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2117,Z6284,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R Z7466 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4355 u56 56) u86 86),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1381 91),Z5300,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2377,(R (R (R Z6848 u35 35) u99 99) u104 104),Z2377,Z2377⟩,Z3264⟩,⟨⟨Z608,Z4648,Z608,Z608⟩,⟨(R u27 Z1558 27),Z5602,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2586 82),(R Z7015 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3432⟩,⟨⟨Z780,(R (R (R Z4809 u8 8) u56 56) u86 86),Z780,Z780⟩,⟨(R u52 Z1834 52),(R Z5958 u71 71),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2841,Z7338,Z2841,Z2841⟩,Z3739⟩,⟨⟨(R u82 Z1027 82),(R Z5017 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R (R Z6571 u35 35) u99 99) u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7655 u35 35) u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4035 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29119 ok29119)
