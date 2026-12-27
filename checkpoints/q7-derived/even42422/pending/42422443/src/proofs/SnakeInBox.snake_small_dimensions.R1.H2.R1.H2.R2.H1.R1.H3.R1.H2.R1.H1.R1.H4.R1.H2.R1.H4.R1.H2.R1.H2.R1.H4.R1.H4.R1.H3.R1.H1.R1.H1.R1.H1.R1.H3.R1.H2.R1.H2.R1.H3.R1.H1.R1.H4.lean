import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s18535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9127780360) (lf 57349) (lf 57349)) (node (lf 1062952877965025420) (lf 1153011673150914596) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 17181712544) (lf 3342667)) (node (node (lf 10403111059) (lf 12013387870) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 770128) (lf 2023575) (lf 2023575)) (lf 2023669) (lf 116558433779736)) (node (node (lf 4093878285) (lf 6936714439023520940044) (lf 4093878285) (lf 4093878285)) (lf 17114341567) (lf 114852675792886373586534460) (lf 1117002668952191000)) (node (node (lf 8412526040113556504708) (lf 1062934181703188506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839167513) (lf 3293453) (lf 8855401024664405458996))) (node (node (node (lf 89070240841860) (lf 9396215820) (lf 89070240841860) (lf 89070240841860)) (node (lf 62125695672361) (lf 990888681219424304) (lf 62125695672361) (lf 62125695672361)) (lf 13208400238163494748198) (lf 3211615)) (node (node (lf 10671546503) (lf 693629116787933192) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 15838576734) (lf 4094124059) (lf 4094124059)) (lf 8121131061) (lf 131953073193006)) (node (node (lf 1302559) (lf 76972122750988) (lf 1302559) (lf 1302559)) (lf 106115557105825) (lf 1153061709118619838) (lf 900818891990007836)) (node (node (lf 97318121824393) (lf 792721500045443104) (lf 97318121824393) (lf 97318121824393)) (lf 6107586587) (lf 3293473) (lf 9298167925027583557696))) (node (node (node (lf 2617319431) (lf 87968916832288) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564880040) (lf 103361475559484) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 138554573168868) (lf 3309935)) (node (node (lf 101165338640520) (lf 8117414143935113560072) (lf 101165338640520) (lf 101165338640520)) (lf 35738221977629) (lf 974935) (lf 138551351017536)) (node (node (lf 88521357631641) (lf 140746884644876) (lf 88521357631641) (lf 88521357631641)) (lf 15302557828) (lf 70926889525313) (lf 8855211861385427648542)) (node (node (lf 3288703013) (lf 1153009474127659040) (lf 3288703013) (lf 3288703013)) (lf 69825498701911) (lf 3440943) (lf 1144052857240010876))) (node (node (node (lf 7379454317793297612932) (lf 990895280101228604) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098979476296319140) (lf 14764703814) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 62129856946257) (lf 3539325)) (node (node (lf 2214830107) (lf 8707854069482969071624) (lf 2214830107) (lf 2214830107)) (lf 103915996946589) (lf 17114833147) (lf 139654083887216)) (node (node (lf 811043) (lf 96767358402586) (lf 811043) (lf 811043)) (lf 14295916691) (lf 3260675) (lf 9371954890327439704108)) (node (node (lf 33538124849165) (lf 8707655926492527198244) (lf 33538124849165) (lf 33538124849165)) (lf 53332689952801) (lf 3277117) (lf 9372063005305799114848)))) (node (node (node (node (lf 286727) (lf 98415418392584) (lf 286727) (lf 286727)) (node (lf 4228259887) (lf 11006623780) (lf 4228259887) (lf 4228259887)) (lf 1876069) (lf 3260753)) (node (node (lf 5704687645) (lf 2023534) (lf 5704687645) (lf 5704687645)) (node (lf 4362543145) (lf 15838576720) (lf 4362543145) (lf 4362543145)) (lf 2007219) (lf 136349643374616)) (node (node (lf 88521223397517) (lf 90169349013516) (lf 88521223397517) (lf 88521223397517)) (lf 17114325167) (lf 141304224522429) (lf 8265105198911463276568)) (node (node (lf 6912598055) (lf 990876587799576602) (lf 6912598055) (lf 6912598055)) (lf 8120967253) (lf 3227925) (lf 9372026952319524274228))) (node (node (node (lf 2483101701) (lf 806241100657721370) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333678124) (lf 96764405874736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 893035) (lf 3342687)) (node (node (lf 1677910025) (lf 720650712538939400) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 140753327095916) (lf 138001394393243) (lf 138001394393243)) (lf 16980582645) (lf 123157382692916)) (node (node (lf 105014166282395) (lf 1152998479011299340) (lf 105014166282395) (lf 105014166282395)) (lf 141300197695649) (lf 70927023841401) (lf 8855274910680699322396)) (node (node (lf 101716705222793) (lf 103364830920736) (lf 101716705222793) (lf 101716705222793)) (lf 12839492374438441861148) (lf 3227941) (lf 9372026958916594040896))) (node (node (node (lf 1122313) (lf 806241101328810020) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 12617236540) (lf 417827) (lf 417827)) (lf 1135039063399366828) (lf 3424627)) (node (node (lf 50031738707987) (lf 74772159971336) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311901) (lf 2023639) (lf 131955623329876)) (node (node (lf 123708011454623) (lf 8707583863400931000346) (lf 123708011454623) (lf 123708011454623)) (lf 1646728) (lf 70926084087873) (lf 8855247897879028072492)) (node (node (lf 4094009381) (lf 9445723845626832846880) (lf 4094009381) (lf 4094009381)) (lf 12913288357932669026390) (lf 3309873) (lf 9150593983432754987092))) (node (node (node (lf 147337511141389) (lf 2023494) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564857) (lf 129749620604998) (lf 1564857) (lf 1564857)) (lf 62129856716849) (lf 12080144436)) (node (node (lf 1946378253) (lf 129751499767816) (lf 1946378253) (lf 1946378253)) (lf 9298023808194401632412) (lf 2072701) (lf 6346382606463792283672)) (node (node (lf 29140078370853) (lf 8117414153830718210074) (lf 29140078370853) (lf 29140078370853)) (lf 958549) (lf 3547567) (lf 9298276000423524368428)) (node (node (lf 97318390243469) (lf 846766897281597476) (lf 97318390243469) (lf 97318390243469)) (lf 6510321697) (lf 3440961) (lf 9372081028500401651824)))) (node (node (node (node (lf 548899) (lf 806241099718197260) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 1062939679395774500) (lf 11879702695) (lf 11879702695)) (lf 1603345245797105700) (lf 3277145)) (node (node (lf 10182981059645284696068) (lf 630578719991365640) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12416622745) (lf 1153051255569743952) (lf 12416622745) (lf 12416622745)) (lf 2056419) (lf 98967321215016)) (node (node (lf 121506572230797) (lf 96766418878476) (lf 121506572230797) (lf 121506572230797)) (lf 70922862567473) (lf 9445872513899808129212) (lf 9371954879332323426328)) (node (node (lf 22542605918217) (lf 10335666202) (lf 22542605918217) (lf 22542605918217)) (lf 1549291054145634328) (lf 3162395) (lf 8265105220901695832128))) (node (node (node (lf 9463472261) (lf 98416626106394) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 990888682427482160) (lf 132503030849709) (lf 132503030849709)) (lf 13429788193594314408036) (lf 3178861)) (node (node (lf 204809) (lf 738665111048454152) (lf 204809) (lf 204809)) (lf 1126004372998078618) (lf 16980549845) (lf 131953878499386)) (node (node (lf 12819095707) (lf 1062926485121794060) (lf 12819095707) (lf 12819095707)) (lf 9445602264933595480224) (lf 70927023808609) (lf 8855401011470265925660)) (node (node (lf 828759099802173576) (lf 87967239028768) (lf 828759099802173576) (lf 828759099802173576)) (lf 123709890928797) (lf 3375401) (lf 1080981571735781462))) (node (node (node (lf 1188972292462395396) (lf 990890335318802468) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466531) (lf 140750105870396) (lf 1466531) (lf 1466531)) (lf 62129856897071) (lf 3424633)) (node (node (lf 10404369013426366930962) (lf 990866690986868744) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95507501207548606221221916) (lf 1153058410315284664) (lf 136353804124246)) (node (node (lf 864779649745649816) (lf 738675006653104154) (lf 864779649745649816) (lf 864779649745649816)) (lf 181426532859970) (lf 141303956250849) (lf 9150449846254446313516)) (node (node (lf 7315365933) (lf 1153009474127773728) (lf 7315365933) (lf 7315365933)) (lf 6510338141) (lf 3359031) (lf 8855464093750886432854))) (node (node (node (lf 11543879812) (lf 2023504) (lf 11543879812) (lf 11543879812)) (node (lf 1564851) (lf 901190) (lf 1564851) (lf 1564851)) (lf 70926083956785) (lf 86871619387416)) (node (node (lf 51129237069837) (lf 693631313126834188) (lf 51129237069837) (lf 51129237069837)) (lf 4362592303) (lf 70926889361469) (lf 900814493674995736)) (node (node (lf 88255274414894044026257412) (lf 990876586591436826) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1761367) (lf 3227913) (lf 8855274923874838855732)) (node (node (lf 130304007577741) (lf 11006427172) (lf 130304007577741) (lf 130304007577741)) (lf 8657838161) (lf 3227975) (lf 806234502379896840)))) (node (node (node (node (lf 1335429) (lf 76973800472588) (lf 1335429) (lf 1335429)) (node (lf 62125695688749) (lf 96763332050992) (lf 62125695688749) (lf 62125695688749)) (lf 16443547813) (lf 3277149)) (node (node (lf 10671562903) (lf 693629114774667272) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1153042459476607068) (lf 12416524441) (lf 12416524441)) (lf 1859763) (lf 105564659515436)) (node (node (lf 121508719763613) (lf 103363488743436) (lf 121508719763613) (lf 121508719763613)) (lf 106115691421857) (lf 69826438225983) (lf 6641602571436743295004)) (node (node (lf 10920724719606218145828) (lf 8117306070738196004896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8255152219) (lf 3293467) (lf 9298122889031309770816))) (node (node (node (lf 1155205) (lf 806234503990509600) (lf 1155205) (lf 1155205)) (node (lf 106114751766697) (lf 11812061232) (lf 106114751766697) (lf 106114751766697)) (lf 13429788193594314358828) (lf 3309933)) (node (node (lf 101715631349897) (lf 792708306576998408) (lf 101715631349897) (lf 101715631349897)) (lf 33539064504365) (lf 16443416757) (lf 123158187999296)) (node (node (lf 10625756950164884652056) (lf 990868891218182156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15369674953) (lf 70927023611969) (lf 9372026939125384740892)) (node (node (lf 1342130966965370924) (lf 87967239110688) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 123160135106716) (lf 3244331) (lf 1135039060915486832))) (node (node (node (lf 110512261243017) (lf 846775148047990832) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 129749620490310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 13503521126143666995246) (lf 3375485)) (node (node (lf 102265185861787) (lf 74774173319176) (lf 102265185861787) (lf 102265185861787)) (lf 139100906021037) (lf 8523849851) (lf 138553498501216)) (node (node (lf 1008911880453062808) (lf 792718201510559770) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 184725470445649) (lf 9482761497348356702400) (lf 8855392013067104190508)) (node (node (lf 59926672416805) (lf 792723699068698660) (lf 59926672416805) (lf 59926672416805)) (lf 6510338129) (lf 3440955) (lf 9150666047623862812768))) (node (node (node (lf 1204243) (lf 16577691740) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 14764703824) (lf 1564823) (lf 1564823)) (lf 140753663525040) (lf 98966247473176)) (node (node (lf 6241394717) (lf 720652911562194956) (lf 6241394717) (lf 6241394717)) (lf 8523341871) (lf 114852675792889672658419772) (lf 9297969744653746339864)) (node (node (lf 6641602578041397330052) (lf 84669777887258) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 135254360342678) (lf 3178765) (lf 8855301945472603127860)) (node (node (lf 130304812884109) (lf 90166262366244) (lf 130304812884109) (lf 130304812884109)) (lf 141302345474209) (lf 3195211) (lf 98415418146824))))) (node (node (node (node (node (lf 155653) (lf 16577003528) (lf 155653) (lf 155653)) (node (lf 1062952877763625100) (lf 120957285662756) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6913040483) (lf 3178833)) (node (node (lf 945853788618670227) (lf 15839158380) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361316282518) (lf 129749620605008) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2056437) (lf 117657945423896)) (node (node (lf 6241361933) (lf 738667309400621068) (lf 6241361933) (lf 6241361933)) (lf 12819325103) (lf 139105067180253) (lf 7896161310237346398232)) (node (node (lf 8412526040113757855876) (lf 84669777969178) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8120967255) (lf 3326221) (lf 9298167918430513791028))) (node (node (node (lf 1089541) (lf 16577036300) (lf 1089541) (lf 1089541)) (node (lf 62126769446957) (lf 96763332132912) (lf 62126769446957) (lf 62126769446957)) (lf 16510673122) (lf 3244383)) (node (node (lf 14429708439) (lf 6051252706886319079432) (lf 14429708439) (lf 14429708439)) (node (lf 8254890043) (lf 901214) (lf 8254890043) (lf 8254890043)) (lf 8389566565) (lf 102266661453876)) (node (node (lf 52229017165851) (lf 9395814412) (lf 52229017165851) (lf 52229017165851)) (lf 141300197728433) (lf 140754603131070) (lf 8855247889082935050268)) (node (node (lf 101716705222821) (lf 792721500716531744) (lf 101716705222821) (lf 101716705222821)) (lf 1810525) (lf 3326241) (lf 9371954901322555981888))) (node (node (node (lf 4764803079) (lf 12013797408) (lf 4764803079) (lf 4764803079)) (node (lf 1080969475564863656) (lf 12617121852) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 131957302001836) (lf 3342703)) (node (node (lf 828750302635278472) (lf 846751503045066760) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311925) (lf 2040055) (lf 139650862661696)) (node (node (lf 123705863954589) (lf 1062926485256241164) (lf 123705863954589) (lf 123705863954589)) (lf 1468229559387742274) (lf 70926621089889) (lf 9372026940224896368670)) (node (node (lf 4094042157) (lf 990879885260718112) (lf 4094042157) (lf 4094042157)) (lf 53332690001951) (lf 3178801) (lf 8265105231896812109908))) (node (node (node (lf 1155085) (lf 12617932860) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 1062970465587003462) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 62129856946225) (lf 3359103)) (node (node (lf 18143888236557) (lf 990866692194926600) (lf 18143888236557) (lf 18143888236557)) (lf 139100905906333) (lf 16980598971) (lf 138555109113976)) (node (node (lf 11208532131) (lf 8707655920994969059354) (lf 11208532131) (lf 11208532131)) (lf 14430134419) (lf 3293443) (lf 9150666019036560490540)) (node (node (lf 59927477723173) (lf 846766894597242916) (lf 59927477723173) (lf 59927477723173)) (lf 70925010329633) (lf 3309885) (lf 9372081019704308629600)))) (node (node (node (node (lf 548871) (lf 74774777544712) (lf 548871) (lf 548871)) (node (lf 7449485359) (lf 90167336222756) (lf 7449485359) (lf 7449485359)) (lf 59930162520101) (lf 3293521)) (node (node (lf 10182836931263069306884) (lf 17181892736) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639529) (lf 901200) (lf 8120639529) (lf 8120639529)) (lf 2056439) (lf 138548666662936)) (node (node (lf 103914654638235) (lf 792710504929165324) (lf 103914654638235) (lf 103914654638235)) (lf 17114325151) (lf 139104664527069) (lf 8855401009271242670104)) (node (node (lf 11745435815) (lf 10335535130) (lf 11745435815) (lf 11745435815)) (lf 6510256153) (lf 3277077) (lf 7896071256936496496698))) (node (node (node (lf 106501) (lf 846775146571595802) (lf 106501) (lf 106501)) (node (lf 11216124835161333661736) (lf 990888681353740336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 909419) (lf 3391845)) (node (node (lf 18143619768329) (lf 87970057289736) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221082) (lf 17180917870) (lf 855787295844221082) (lf 855787295844221082)) (lf 16712114405) (lf 131953475846196)) (node (node (lf 10805829783) (lf 990868890010124300) (lf 10805829783) (lf 10805829783)) (lf 141300197630113) (lf 70927023841393) (lf 900825489059872796)) (node (node (lf 6789194545579406164104) (lf 8707709967489032486944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12839492372788973043740) (lf 3260709) (lf 9298276011418640646208))) (node (node (node (lf 22541666164743) (lf 846775147242684452) (lf 22541666164743) (lf 22541666164743)) (node (lf 417811) (lf 103361475756092) (lf 417811) (lf 417811)) (lf 62129856929895) (lf 3539315)) (node (node (lf 10404224882845128286226) (lf 74773099495432) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661785629) (lf 2039929) (lf 136353669906516)) (node (node (lf 106113677893785) (lf 6493992588950267789338) (lf 106113677893785) (lf 106113677893785)) (lf 745539) (lf 141304358969569) (lf 9297969755648862617644)) (node (node (lf 3020201997) (lf 10738188320) (lf 3020201997) (lf 3020201997)) (lf 12913153249393756520478) (lf 3375413) (lf 9372026969911710318676))) (node (node (node (lf 1206988891270258692) (lf 129754385449030) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 7382745158) (lf 1515687) (lf 1515687)) (lf 70926084186193) (lf 16107044931)) (node (node (lf 4093878299) (lf 9127706632) (lf 4093878299) (lf 4093878299)) (lf 9298010295745849426076) (lf 68727732019293) (lf 6641530511643681980440)) (node (node (lf 55528894308389) (lf 103364428267546) (lf 55528894308389) (lf 55528894308389)) (lf 14832804051) (lf 3383707) (lf 9372062976718496792620)) (node (node (lf 130304007577765) (lf 90165322760228) (lf 130304007577765) (lf 130304007577765)) (lf 70925010313297) (lf 3547567) (lf 806221308240166920)))) (node (node (node (node (lf 9518817198302440767492) (lf 846775145632071692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12819243183) (lf 103365904662576) (lf 12819243183) (lf 12819243183)) (lf 15906676963) (lf 3178845)) (node (node (lf 10182981059645553131524) (lf 76974940848136) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12953526441) (lf 140746079191120) (lf 12953526441) (lf 12953526441)) (lf 2056403) (lf 105564391079976)) (node (node (lf 121508719730843) (lf 8707655913298387664908) (lf 121508719730843) (lf 121508719730843)) (lf 70922862567457) (lf 9335178535360133824700) (lf 9150666008041444212760)) (node (node (lf 26940786663433) (lf 140747824168986) (lf 26940786663433) (lf 26940786663433)) (lf 1549304248956256280) (lf 3195163) (lf 8486466149786613104704))) (node (node (node (lf 11074084997) (lf 84670381948954) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783081) (lf 11811930160) (lf 106114751783081) (lf 106114751783081)) (lf 13429734148749317144620) (lf 3195245)) (node (node (lf 31338296188937) (lf 8117306057544056471560) (lf 31338296188937) (lf 31338296188937)) (lf 1548349) (lf 16980549813) (lf 138550948364346)) (node (node (lf 855771900802187414) (lf 76973196574732) (lf 855771900802187414) (lf 855771900802187414)) (lf 9445602264933327044768) (lf 70927023808577) (lf 8855464061865049227292)) (node (node (lf 828759099802157192) (lf 10737991712) (lf 828759099802157192) (lf 828759099802157192)) (lf 139103322218653) (lf 3424553) (lf 1117010368754810966))) (node (node (node (lf 9740061028098481635332) (lf 12013830180) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466515) (lf 120952453726278) (lf 1466515) (lf 1466515)) (lf 69826572574767) (lf 3449251)) (node (node (lf 87421711769747) (lf 74773099577352) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899516968988) (lf 1153058410315284664) (lf 125359358771296)) (node (node (lf 1008894837821505688) (lf 8117306067439661121562) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 184725470445649) (lf 141303956119745) (lf 9298023798844391161900)) (node (node (lf 7315234829) (lf 129753110380576) (lf 7315234829) (lf 7315234829)) (lf 53332690051153) (lf 3408183) (lf 9150666042126304673878))) (node (node (node (lf 11544002701) (lf 129754385449040) (lf 11544002701) (lf 11544002701)) (node (lf 1466535) (lf 17180917830) (lf 1466535) (lf 1466535)) (lf 141303419347121) (lf 92369177608216)) (node (node (lf 51131384569883) (lf 693631313797922828) (lf 51131384569883) (lf 51131384569883)) (lf 4362592287) (lf 68727329366109) (lf 8264916047727113371672)) (node (node (lf 125905692565667) (lf 84668704145434) (lf 125905692565667) (lf 125905692565667)) (lf 6376054855) (lf 3260681) (lf 9297996781644673400884)) (node (node (lf 103915460010125) (lf 1062939679261245476) (lf 103915460010125) (lf 103915460010125)) (lf 6510223393) (lf 3260743) (lf 806241099449761800)))) (node (node (node (node (lf 1204359) (lf 98415686696972) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 11811733552) (lf 35737416622121) (lf 35737416622121)) (lf 1099008066820260004) (lf 3293533)) (node (node (lf 14429659287) (lf 8117261021547782684680) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 129757136912476) (lf 16711622825) (lf 16711622825)) (lf 1728691) (lf 13423181868)) (node (node (lf 121508719730829) (lf 846753703142064140) (lf 121508719730829) (lf 121508719730829)) (lf 141300197744829) (lf 115457138711704186634747966) (lf 7084324429206577840156)) (node (node (lf 10920724715757726105608) (lf 738678306127511584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6241869851) (lf 3326235) (lf 9371909865326282195008))) (node (node (node (lf 1351813) (lf 98417028677664) (lf 1351813) (lf 1351813)) (node (lf 132503030833321) (lf 140749300564016) (lf 132503030833321) (lf 132503030833321)) (lf 132507057823917) (lf 3342701)) (node (node (lf 828750302635278472) (lf 8117360100739585015816) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064504349) (lf 991351) (lf 125357211287616)) (node (node (lf 87046201075363972919820312) (lf 9396011020) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 14228717700) (lf 70926889590897) (lf 9298275991627431346204)) (node (node (lf 1342130966965354530) (lf 10738073632) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 138553499295900) (lf 3260715) (lf 1144046260170244208))) (node (node (node (lf 756688309476966532) (lf 98418102419504) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103916265447589) (lf 7382630470) (lf 103916265447589) (lf 103916265447589)) (lf 13503584177088541573166) (lf 3391869)) (node (node (lf 102265051635858) (lf 1152996279988125704) (lf 102265051635858) (lf 102265051635858)) (lf 106115557138605) (lf 8389615707) (lf 139653010145376)) (node (node (lf 1335331) (lf 792718202181648410) (lf 1335331) (lf 1335331)) (lf 184725470445649) (lf 3162371) (lf 8855401020266358947884)) (node (node (lf 33538393350157) (lf 792723699739787300) (lf 33538393350157) (lf 33538393350157)) (lf 8657838175) (lf 3522875) (lf 9298240000213807661152))) (node (node (node (lf 188435) (lf 770099) (lf 188435) (lf 188435)) (node (lf 2023615) (lf 1062970465587003472) (lf 2023615) (lf 2023615)) (lf 17181843632) (lf 102264782405656)) (node (node (lf 33537319477261) (lf 87970325725196) (lf 33537319477261) (lf 33537319477261)) (lf 12953575611) (lf 114852675792889672658288700) (lf 7896071238244798824472)) (node (node (lf 8412526040113757855906) (lf 990876586591518746) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 16510541974) (lf 3195149) (lf 9298023803242437673012)) (node (node (lf 846773498580074636) (lf 11006509092) (lf 846773498580074636) (lf 846773498580074636)) (lf 17181712604) (lf 3244363) (lf 990890333439754248))))) (node (node (node (node (node (lf 286725) (lf 1062947927477813256) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 8707854084876131860516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15504023779) (lf 3211601)) (node (node (lf 3557007385) (lf 16577822828) (lf 3557007385) (lf 3557007385)) (node (lf 4362543157) (lf 7382745168) (lf 4362543157) (lf 4362543157)) (lf 2007267) (lf 123155503644696)) (node (node (lf 6241624093) (lf 738667310071709708) (lf 6241624093) (lf 6241624093)) (lf 12819325087) (lf 141304224653533) (lf 8265096191712208519192)) (node (node (lf 3154452519) (lf 120956614574106) (lf 3154452519) (lf 3154452519)) (lf 6510272537) (lf 3178773) (lf 9150666023434607001652))) (node (node (node (lf 872488965) (lf 98415686828044) (lf 872488965) (lf 872488965)) (node (lf 62126769446953) (lf 11811815472) (lf 62126769446953) (lf 62126769446953)) (lf 135255434215590) (lf 3277151)) (node (node (lf 14429642887) (lf 6493974564656153624584) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 129749754937438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389566517) (lf 105565196386356)) (node (node (lf 88521357615255) (lf 1062926485121712140) (lf 88521357615255) (lf 88521357615255)) (lf 141300197728417) (lf 140204511772862) (lf 9150395794262824747036)) (node (node (lf 97318121808009) (lf 96767761055776) (lf 97318121808009) (lf 97318121808009)) (lf 12839492374438441861204) (lf 3178789) (lf 9150666030031676768320))) (node (node (node (lf 1122439) (lf 16577200160) (lf 1122439) (lf 1122439)) (node (lf 434227) (lf 120958896275516) (lf 434227) (lf 434227)) (lf 138554573168812) (lf 3359091)) (node (node (lf 101165808427144) (lf 103363220307976) (lf 101165808427144) (lf 101165808427144)) (lf 35738221912093) (lf 2089207) (lf 16107765872)) (node (node (lf 106113677910169) (lf 720660608143589402) (lf 106113677910169) (lf 106113677910169)) (lf 1468220762288046086) (lf 70926621089857) (lf 8265105207707556298792)) (node (node (lf 3288702989) (lf 120957017227296) (lf 3288702989) (lf 3288702989)) (lf 52232909938719) (lf 3211569) (lf 8855401042256591503444))) (node (node (node (lf 147336437276676) (lf 1062952878165819452) (lf 147336437276676) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 120953661784134) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70926084202577) (lf 3383707)) (node (node (lf 33537319477275) (lf 9127575560) (lf 33537319477275) (lf 33537319477275)) (lf 7084401006900703232156) (lf 17114816699) (lf 139654620758136)) (node (node (lf 1017911383462019235) (lf 792718204194914330) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1744981) (lf 3318163) (lf 9298239971626505338924)) (node (node (lf 59926403915789) (lf 8117414159328276348964) (lf 59926403915789) (lf 59926403915789)) (lf 6510321745) (lf 3350935) (lf 9298276037806919712880)))) (node (node (node (node (lf 286739) (lf 806229005090111500) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 129753378816036) (lf 7449600047) (lf 7449600047)) (lf 64328745918501) (lf 3342673)) (node (node (lf 10182981046451145162756) (lf 6051162634893771505672) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12953526453) (lf 17180917840) (lf 12953526453) (lf 12953526453)) (lf 2023651) (lf 139648178307096)) (node (node (lf 121506840682651) (lf 792710505600253964) (lf 121506840682651) (lf 121506840682651)) (lf 35738356162593) (lf 139104127525053) (lf 9150548914451132366872)) (node (node (lf 8486285992611741450374) (lf 84669778083866) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8120868889) (lf 3293461) (lf 7896161332227578953792))) (node (node (node (lf 2483134469) (lf 98416626024474) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 120958090969136) (lf 97318524526761) (lf 97318524526761)) (lf 1941613) (lf 3424613)) (node (node (lf 2214797321) (lf 8707583853505326350344) (lf 2214797321) (lf 2214797321)) (lf 1126004373065261234) (lf 16712114389) (lf 138550545711156)) (node (node (lf 12819112095) (lf 76972122832908) (lf 12819112095) (lf 12819112095)) (lf 7121298999747529801888) (lf 70927023841345) (lf 8855301932278463594524)) (node (node (lf 828759099802173604) (lf 87966299504672) (lf 828759099802173604) (lf 828759099802173604)) (lf 12839492374438441811996) (lf 3309861) (lf 9372062987713613070400))) (node (node (node (lf 9740061028098481635332) (lf 98417297113124) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482931) (lf 129754989428796) (lf 1482931) (lf 1482931)) (lf 69826572574827) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 9127378952) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 13872528070710259515448) (lf 123159664394326)) (node (node (lf 123708011454621) (lf 6936714446720102334490) (lf 123708011454621) (lf 123708011454621)) (lf 876611) (lf 141304358772929) (lf 8855274919476792344620)) (node (node (lf 7315234853) (lf 1062937480238186528) (lf 7315234853) (lf 7315234853)) (lf 12913288357932668993566) (lf 3391797) (lf 9150593984532266614870))) (node (node (node (lf 94568470126724) (lf 120958292295760) (lf 94568470126724) (lf 94568470126724)) (node (lf 1515671) (lf 140746079060038) (lf 1515671) (lf 1515671)) (lf 70926084186161) (lf 1080962874132160564)) (node (node (lf 6241361947) (lf 1062924286232985608) (lf 6241361947) (lf 6241361947)) (lf 9298023808193998979228) (lf 70926889492573) (lf 8264843990133075312664)) (node (node (lf 88253503491431971867082756) (lf 846761399723458586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16443482325) (lf 3178761) (lf 9372080991117006307372)) (node (node (lf 103915728511117) (lf 990882084149575716) (lf 103915728511117) (lf 103915728511117)) (lf 53332555735073) (lf 3162439) (lf 806229004821676040)))) (node (node (node (node (lf 1106053) (lf 76970511982604) (lf 1106053) (lf 1106053)) (node (lf 104465417232550) (lf 96762392526896) (lf 104465417232550) (lf 104465417232550)) (lf 16443613413) (lf 3195229)) (node (node (lf 10182981059645553180676) (lf 6051225685288554807304) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12953526425) (lf 14764720220) (lf 12953526425) (lf 12953526425)) (lf 2056371) (lf 131952670539816)) (node (node (lf 103914654638221) (lf 792710507613519884) (lf 103914654638221) (lf 103914654638221)) (lf 70922862469153) (lf 9445872510601273245884) (lf 9298239960631389061144)) (node (node (lf 26940786647049) (lf 6936714450018637217824) (lf 26940786647049) (lf 26940786647049)) (lf 6376104027) (lf 3244315) (lf 8855401031261475225664))) (node (node (node (lf 1122437) (lf 16577151002) (lf 1122437) (lf 1122437)) (node (lf 132503030849705) (lf 96764405989424) (lf 132503030849705) (lf 132503030849705)) (lf 13429788193594314407980) (lf 3244397)) (node (node (lf 2214797321) (lf 90169080578056) (lf 2214797321) (lf 2214797321)) (lf 35738222026805) (lf 16443547861) (lf 116561118134336)) (node (node (lf 1318945) (lf 1152998479011381260) (lf 1318945) (lf 1318945)) (lf 9445602263833815416992) (lf 70927023743073) (lf 9150666010240467468316)) (node (node (lf 1342104577880981538) (lf 87968312770592) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 139103053717661) (lf 3162411) (lf 1117015866312949856))) (node (node (node (lf 1188972293469052932) (lf 16577232932) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1482805) (lf 6308888646) (lf 1482805) (lf 1482805)) (lf 69826438324327) (lf 3187075)) (node (node (lf 837756402579759250) (lf 9127460872) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 136905708437688) (lf 131956428636256)) (node (node (lf 1008911880453079196) (lf 90170288537626) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 22549364817) (lf 141303419248833) (lf 9371810775139363586092)) (node (node (lf 33538393350181) (lf 10738319392) (lf 33538393350181) (lf 33538393350181)) (lf 70925010329693) (lf 3424567) (lf 9298239994716249522262))) (node (node (node (lf 1433759) (lf 14764703795) (lf 1433759) (lf 1433759)) (node (lf 1466519) (lf 129749754937414) (lf 1466519) (lf 1466519)) (lf 17181843692) (lf 94568200896536)) (node (node (lf 2214830093) (lf 84671790792716) (lf 2214830093) (lf 2214830093)) (lf 8523358271) (lf 68726792364093) (lf 8855211858086892765208)) (node (node (lf 125905692598437) (lf 10335338522) (lf 125905692598437) (lf 125905692598437)) (lf 16510542034) (lf 3293449) (lf 7896071253637961613364)) (node (node (lf 130304812884133) (lf 90167336026148) (lf 130304812884133) (lf 130304812884133)) (lf 8657838113) (lf 3342663) (lf 846775145363636232)))) (node (node (node (node (lf 1335431) (lf 9395658764) (lf 1335431) (lf 1335431)) (node (lf 62125695688745) (lf 1062946276331012144) (lf 62125695688745) (lf 62125695688745)) (lf 61029808365639) (lf 3342685)) (node (node (lf 10671546515) (lf 84671522357256) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 14764851292) (lf 16711622809) (lf 16711622809)) (lf 9224480056518695862450) (lf 126455380754476)) (node (node (lf 846764701413228684) (lf 76971183226892) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115691323553) (lf 115457138711704186634616894) (lf 8855211860285916020764)) (node (node (lf 10920724719606218145800) (lf 90170691190816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6376087635) (lf 3211553) (lf 8855446067257749012544))) (node (node (node (lf 1105927) (lf 87966299349024) (lf 1105927) (lf 1105927)) (node (lf 864788446912544936) (lf 990895278289109052) (lf 864788446912544936) (lf 864788446912544936)) (lf 139104396091565) (lf 3211631)) (node (node (lf 87971199107208) (lf 96766150443016) (lf 87971199107208) (lf 87971199107208)) (lf 68723570860085) (lf 1040503) (lf 131954281152576)) (node (node (lf 10625756967207516225564) (lf 129751768203276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 15302459524) (lf 70926889590849) (lf 9372062967922403770396)) (node (node (lf 1342130966965370914) (lf 1062937480238071840) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 138553297895580) (lf 3309867) (lf 1135043458961997944))) (node (node (node (lf 900803497552822404) (lf 12013928496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846777897163571364) (lf 140746078945350) (lf 846777897163571364) (lf 846777897163571364)) (lf 1974385) (lf 3416479)) (node (node (lf 102265185853586) (lf 990866691121184776) (lf 102265185853586) (lf 102265185853586)) (lf 106115557073053) (lf 8389615675) (lf 136355548954736)) (node (node (lf 303139) (lf 8117360110635189665818) (lf 303139) (lf 303139)) (lf 184725470445649) (lf 3195139) (lf 8855446056262632734764)) (node (node (lf 59927477755949) (lf 8117360116132747804708) (lf 59927477755949) (lf 59927477755949)) (lf 6510338081) (lf 3178813) (lf 9372026976508780085344))) (node (node (node (lf 221203) (lf 974942) (lf 221203) (lf 221203)) (node (lf 1368215) (lf 120953661784144) (lf 1368215) (lf 1368215)) (lf 1007733) (lf 105563317338136)) (node (node (lf 51129505521677) (lf 720652913575460876) (lf 51129505521677) (lf 51129505521677)) (lf 12953575599) (lf 114852675792889672121417788) (lf 963880281621315608)) (node (node (lf 8412490009117514285188) (lf 84668704227354) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510272597) (lf 3244301) (lf 8855392017465150701620)) (node (node (lf 1062952877965025444) (lf 1062939679261327396) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15101296800) (lf 3260747) (lf 9127223304))))) (node (node (node (node (node (lf 155655) (lf 74774173081608) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 990882085357715492) (lf 1433647) (lf 1433647)) (lf 15369789603) (lf 3244369)) (node (node (lf 5704687641) (lf 1466478) (lf 5704687641) (lf 5704687641)) (node (lf 8120639541) (lf 140746079060048) (lf 8120639541) (lf 8120639541)) (lf 2007251) (lf 131951596797976)) (node (node (lf 51131384569869) (lf 738667311011233804) (lf 51131384569869) (lf 51131384569869)) (lf 17114325179) (lf 141304224653501) (lf 9150539907251877609496)) (node (node (lf 6912548903) (lf 8707854079378573721626) (lf 6912548903) (lf 6912548903)) (lf 8120885273) (lf 3195157) (lf 9298239976024551850036))) (node (node (node (lf 73733) (lf 806234503587856410) (lf 73733) (lf 73733)) (node (lf 11216124826914795126824) (lf 1062946276331094064) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7449976939) (lf 3318163)) (node (node (lf 1253401) (lf 6936696422425988169736) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 15838593132) (lf 105016045559963) (lf 105016045559963)) (lf 7852564533) (lf 117659824472116)) (node (node (lf 10805829787) (lf 76973196492812) (lf 10805829787) (lf 10805829787)) (lf 106115288670369) (lf 2105473) (lf 9297969746852769595420)) (node (node (lf 101716168319113) (lf 846764695573987360) (lf 101716168319113) (lf 101716168319113)) (lf 12839366271999406669852) (lf 3195173) (lf 9298239982621621616704))) (node (node (node (lf 10134560903) (lf 1062947929088426016) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 990895279497248828) (lf 483379) (lf 483379)) (lf 138554371768492) (lf 3391859)) (node (node (lf 1269787) (lf 846751504118808584) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 2023655) (lf 117661971955796)) (node (node (lf 123705863954585) (lf 87971265249306) (lf 123705863954585) (lf 123705863954585)) (lf 1468229558381068294) (lf 70926620958785) (lf 7084360466799689891884)) (node (node (lf 7315267629) (lf 8707854082677108604960) (lf 7315267629) (lf 7315267629)) (lf 69825364418591) (lf 3244337) (lf 9150548947436481200212))) (node (node (node (lf 147337511018500) (lf 12013256774) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515699) (lf 770118) (lf 1515699) (lf 1515699)) (lf 70926084202545) (lf 11274838056)) (node (node (lf 51129505521691) (lf 74774173433864) (lf 51129505521691) (lf 51129505521691)) (lf 9298023808194401697948) (lf 139654890217658) (lf 139654889193596)) (node (node (lf 1351717) (lf 846761397039104026) (lf 1351717) (lf 1351717)) (lf 761941) (lf 3326211) (lf 9372026947921477763116)) (node (node (lf 103915728511141) (lf 103365099356196) (lf 103915728511141) (lf 103915728511141)) (lf 8657838173) (lf 3375425) (lf 9372063014101892137072)))) (node (node (node (node (lf 548883) (lf 806234502648332300) (lf 548883) (lf 548883)) (node (lf 11142328850567662002214) (lf 11006754852) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 13134604257418382426148) (lf 3227993)) (node (node (lf 10182981059645553180690) (lf 630578719320277000) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12416622761) (lf 129749754937424) (lf 12416622761) (lf 12416622761)) (lf 2023635) (lf 131951999451166)) (node (node (lf 103914386186381) (lf 792710506539778060) (lf 103914386186381) (lf 103914386186381)) (lf 35738221944865) (lf 9445872513900345131196) (lf 9150593950447406153752)) (node (node (lf 1384489) (lf 129752707727386) (lf 1384489) (lf 1384489)) (lf 8120967193) (lf 3326229) (lf 8855392024062220468288))) (node (node (node (lf 303109) (lf 84667764465690) (lf 303109) (lf 303109)) (node (lf 106114751783085) (lf 8707854091473201627184) (lf 106114751783085) (lf 106114751783085)) (lf 68726792429613) (lf 3408231)) (node (node (lf 270361) (lf 720650714552205320) (lf 270361) (lf 270361)) (lf 1126003273486450842) (lf 16980549861) (lf 105565599039546)) (node (node (lf 10671579287) (lf 9395896332) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595545776) (lf 70927023808625) (lf 1135017067730141212)) (node (node (lf 792726454291169416) (lf 990879885126320160) (lf 792726454291169416) (lf 792726454291169416)) (lf 139103322218709) (lf 3326245) (lf 1008923977697722454))) (node (node (node (lf 1188963496369373188) (lf 98417297195044) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1532083) (lf 12617367612) (lf 1532083) (lf 1532083)) (lf 69826572574823) (lf 3408249)) (node (node (lf 10404369013426501156891) (lf 74774173237256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570745373) (lf 140754200477940) (lf 131955757547606)) (node (node (lf 123708011454617) (lf 738675005982015514) (lf 123708011454617) (lf 123708011454617)) (lf 876635) (lf 141304224751809) (lf 8855301941074556616748)) (node (node (lf 4094009357) (lf 87968312967200) (lf 4094009357) (lf 4094009357)) (lf 1843297) (lf 3522869) (lf 9371954913417183887446))) (node (node (node (lf 10470137988) (lf 1466448) (lf 10470137988) (lf 10470137988)) (node (lf 2023609) (lf 15838576710) (lf 2023609) (lf 2023609)) (lf 62129722499121) (lf 85772107743256)) (node (node (lf 33537051025421) (lf 6493947545257412608012) (lf 33537051025421) (lf 33537051025421)) (lf 4362592315) (lf 70926889492541) (lf 6641602569237720039448)) (node (node (lf 88255274378863047984037892) (lf 84667764621338) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 134155184283858) (lf 3211529) (lf 8265105211006091182126)) (node (node (lf 130304812916909) (lf 90166262284324) (lf 130304812916909) (lf 130304812916909)) (lf 70925010313249) (lf 3211591) (lf 806232303356608520)))) (node (node (node (node (lf 1204357) (lf 98415686500364) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 990888681219342384) (lf 1450033) (lf 1450033)) (lf 15906676901) (lf 3244381)) (node (node (lf 10268893331) (lf 6936669400828223897608) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 120953661800540) (lf 16711688377) (lf 16711688377)) (lf 1859795) (lf 98967589650476)) (node (node (lf 121506840682637) (lf 846753700457709580) (lf 121506840682637) (lf 121506840682637)) (lf 96718788228421268019740704) (lf 70927023726687) (lf 8855193845887406506012)) (node (node (lf 31338833158153) (lf 738678305187987488) (lf 31338833158153) (lf 31338833158153)) (lf 6241869907) (lf 3277083) (lf 9150548936441364922432))) (node (node (node (lf 11074117765) (lf 98416626352154) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 129754184122416) (lf 132504104607919) (lf 132504104607919)) (lf 13429788191944845590572) (lf 3260781)) (node (node (lf 88520954929289) (lf 738665113061720072) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311931) (lf 16443547829) (lf 117660629778496)) (node (node (lf 35736342749209) (lf 120955675049996) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 70927023743041) (lf 9298239962830412316700)) (node (node (lf 1342130966160048162) (lf 990879885126402080) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 138553499295956) (lf 3195179) (lf 1117024662405972080))) (node (node (node (lf 110511187370117) (lf 1062947929356861476) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094074917) (lf 655430) (lf 4094074917) (lf 4094074917)) (lf 69826438291503) (lf 3219847)) (node (node (lf 86871888846994) (lf 1062924286098538504) (lf 86871888846994) (lf 86871888846994)) (lf 103916399599773) (lf 140754200477880) (lf 136354475212896)) (node (node (lf 1008911880453079192) (lf 738675008666370074) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 22549495889) (lf 9482770506747171700928) (lf 1080973873275338796)) (node (node (lf 26941055082509) (lf 140748226822176) (lf 26941055082509) (lf 26941055082509)) (lf 53332690051105) (lf 3359035) (lf 9372026971011221946454))) (node (node (node (lf 11678236806) (lf 14764925020) (lf 11678236806) (lf 11678236806)) (node (lf 1564839) (lf 120952588042320) (lf 1564839) (lf 1564839)) (lf 16175169712) (lf 95667712540696)) (node (node (lf 4093911069) (lf 6051252709085342334988) (lf 4093911069) (lf 4093911069)) (lf 4228341807) (lf 114852675792889672658419804) (lf 8855247886883911794712)) (node (node (lf 125906229469349) (lf 1062934181703106586) (lf 125906229469349) (lf 125906229469349)) (lf 135254360342678) (lf 3326217) (lf 8265006135112823734324)) (node (node (lf 130303739076749) (lf 990882084149657636) (lf 130303739076749) (lf 130303739076749)) (lf 70925010214945) (lf 3162443) (lf 98415418064904)))) (node (node (node (node (lf 1335443) (lf 12013633548) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 96764405792816) (lf 62126769446959) (lf 62126769446959)) (lf 13208400242012121219110) (lf 3162463)) (node (node (lf 14429642899) (lf 8707556831907562078216) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1062970465721352284) (lf 1531963) (lf 1531963)) (lf 8389599349) (lf 131952938975276)) (node (node (lf 990895282853224602) (lf 990868890010042380) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115557171361) (lf 140754603163894) (lf 9297933718055750565916)) (node (node (lf 92919941079177) (lf 8707601881097975398432) (lf 92919941079177) (lf 92919941079177)) (lf 6376087579) (lf 3277089) (lf 9150593972437638709312))) (node (node (node (lf 1543577607) (lf 98417028759584) (lf 1543577607) (lf 1543577607)) (node (lf 1080969475564880044) (lf 12617039932) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 139104127590573) (lf 3285391)) (node (node (lf 101165808427158) (lf 792708308590264328) (lf 101165808427158) (lf 101165808427158)) (lf 33539064438813) (lf 974951) (lf 136352327729216)) (node (node (lf 10625756967207516209176) (lf 9396142092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 125358554284164) (lf 70926889525345) (lf 9372080982320913285148)) (node (node (lf 1417261) (lf 87968312852512) (lf 1417261) (lf 1417261)) (lf 1135030266232471708) (lf 3326251) (lf 1144050658216755320))) (node (node (node (lf 900812293645844612) (lf 103366106071100) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675520925874) (lf 120952588042310) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 70926084202605) (lf 3441021)) (node (node (lf 1286173) (lf 120955406614536) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 8523833435) (lf 138554572243056)) (node (node (lf 319523) (lf 792718203121172506) (lf 319523) (lf 319523)) (lf 14430150867) (lf 3227907) (lf 9150593961442522431532)) (node (node (lf 59926672416781) (lf 96768029491236) (lf 59926672416781) (lf 59926672416781)) (lf 70925010329681) (lf 3195197) (lf 9298276029010826690656))) (node (node (node (lf 679955) (lf 2023518) (lf 679955) (lf 679955)) (node (lf 2023591) (lf 1153042459476590672) (lf 2023591) (lf 2023591)) (lf 111830139851395718072385586) (lf 13423018008)) (node (node (lf 51131384602653) (lf 6493992581253686394892) (lf 51131384602653) (lf 51131384602653)) (lf 12953575583) (lf 114852565098911132447113276) (lf 1008916277895102488)) (node (node (lf 8412526037914533249156) (lf 10335420442) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8120885333) (lf 3260685) (lf 8265105214304626065460)) (node (node (lf 1062946280693858444) (lf 90167336108068) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 140752589652128) (lf 3293515) (lf 12013600776))))))
set_option maxRecDepth 524288 in
private def p18535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf456fc20700ed2ab655681b6959f184c1d34aad8b7e1802381c1bf0e1d187e30f862e8cbb10d432dc34f0751195e08180688cab0e6c5a046538066069402d464d804a0192325c39f0a3919260ef8b168c8f077c315463f83a62c5a316cb650c5700ac0334627834206a4141451d80562b7a0d9c4c5036513361c78702897b12fc5564421897e108220fc4bf083d12ee25d84cc868f12f428e4343866e0d0a12cc337068d09161228258868b0cdc1a245eb849e2cd22edc5eb0bb517e632985f88bcb194c316455f8bca157a2dfc5e50b7d16be2f285ae8b3717942cd458f8bca163a2b3c6570acd157632b855c8b4f195c2d3461f8cba191a308c65d0cb5183e32e862a8bc7189c2f145ff8c7e1842229c64d08a517f6326860e8be319342f845618caa15821bbc65506ed17ee32a861e88ff192c23f45f98c9211fa1a8c5fd06a117de2fd83508acf17e41a845638bfe0d422b0c5f706a1004e2b080128abb1574009455f8ace004a2adc5630025114e2af801286ef156c00942f985f2114a1b1c36306ed2b362618ace8e0f130c566452589861c1a28fc4c50a3d0ac612782b0855f093c1574523898a149226ac4c309a9133e26184ce898f1314291408384a6020a12fc24d04bd109626384248847131c211416584a205921bac4c906e90dee264837a8c4b18fc3124adf81d201f456f806a883300ec1b6841906810c9e05c81a900b50636108818c863b049c06b81550036020418e832700ee084414146418c4e19025bbc34906792dd628b845a96e7109c22d4b7183a601aa561c0271585045e08b8b3296df02c4306804f0aef17942bb45838b06179430683568af701942bd86570ade2b0e058804e8ba713d41d4426580862c420c1c04316b105ee132847f1586174a00cc183003205ea5b6c12f05052dae00680d096d3002402646158aca16622c9c6570b2517a62f486148b3b167409f4b678ade2d9632b857a958f009c5634b6380862d860138b5896bf00ec19e4b5d89ea10d25adc36701192d6605a804e91430a8445045918b22023432a858496af0404082892a8c8f191c23f4b4f969e03425aac4f514f12d4e00e817c96a302d433e4b4f801a06ea5a6c367074d2bde04c8af696970e9c5a4cb210c0918ce31986570c092d1e2b785878cae161a5a2c27906592d0e057808c8b1319342c44b4180fa034259fc18b04292cf60588055804e0152156c24f05592cee30685a38bca168a56ec4c915b904f6187813c9673071c21a4b3780fa022a59ac4e305592cce018806e9663042403745df8cae177a577c0530b6b2bbc2da4b2f852a0cb2596c3d507512cae10381b69653003456245e18c7e1782593c5e50b05167e31f859e964b17141144b238b6a19542e14b218cae18521bcc4c906f12c7e1f9835c963b0fc41ae4b1b8b061794306835c9633045c0374b17804a019a58ac35d045617243054b1384aa05fa588c02500a12b8e0718ae315f1165e31f8596961f2c0c0334b0d83ce08f2585c435156601a2584c435160f148430d4b0584a609440104b03956610d2580c3e507e6270a57fc4e90869172631385c895fb18341aa4afb95f62bf41ec83e515312bf657d8a7f07a22a1a57dc3db07e20f9c53b4af9805603d40324af780be017414c80be95eb04ac096828295e700d419e4639805601ac55984328a43189c31c4377813e0dda28dc4c5060e1482229c4d9097a14ac229851a95e30934148825e8557093c1554aef8caa15b2300c60106a12bb60338aeb86aa2ba62c185e50c190aae18282aa8ae319342b845d58986175226bc4c309ad2b9e149805a95cb195c3194665813202fa152c2470549198e3328662829b05341984ae38af219542c88ae180fa033256fc0cd156a15e256ec35f06f1175e01580648ba319942eb44d1898613422e7c47108da119c54744d38986134a0ccc19904ca17442d845698ad2173a328c4c509c2147a322c6530ca1098e12682628b9b173432745e98cae16722b5c56b0c8a11fa2e6c65d0b99148627285208b6717a432985b295b712dc13049e1849e2782130c24d04c12ac60e581cd122527862728ab091ff27840e988fe8b17074c2148434812f025c060418d82c6063228ac63f0b150976126825c8a23145424185108e13130c2558706895f12bc28984918922106a2f3c24f05550a6e261829a896312c4289449385e20c5c13285d10bcd0cd62618708818b120c249836e817b031413680bc86630cd4134833085370a6c25684d495b31e8c3ee85450fc11f963d287e50a5a1f9a56bc11715ab00e40374ad383ee00dc0384ad184ee0cba2eac29709ad170601c833c841f083c13285c10ca61752387c03900e106ce0d982790a451c360f48070836713141bb84930a3d06be0d7826b03651c1e14d84d48e0b1c14383870d06fa1c3a567c29d09ad1c2614e84d48e0b1c0c384837f0e091c0e1c183890e052b3625584ce959719542da46198afe16f631f86188acb15942de45ad8c4e16b22dbc6570b6d2b260ca8ac780860142562c42b041606da269c4a909a52b0e32e86468bdb19542f64ac18b4e195c2b74abf88c610ca55ec4290865174633285d09577069402f4ab9815a04e255bc5b50caa15e205bc0b705052ad632a8590956718e431385808b5319342d44ab1860e0ac2557c295029602fa556c403083d) (ReplayFast.packedGroup 6 0x5de14784b702ee09822d8c6630b610c0e18185e6995f14342224add814a2b72656c3f3195711a41ae4ca981ea01a2653c4ad066903461cd82a101a218546214ca581fa01a2651c227051208a2650c11b1929327e1f28358993b05745624bc7805a2f1a5d5cbab0c09326e0338b650c0a31720acc33502b1325601b8c9499330fb41ac4c97806e07cc0384c9583e601b2621c42b18852f460218bd106ad324e148825c992302bc09c4141808a2ccc0a08076991f01f42c385930bbe022c09bc0cb026e0b42646c39b01a12d4e1b986cc802b00545a94c8b88b2190e2df8642880b10142114c8980a62d1c0454bd1983e014257ac35717a2181a1a6c0450352068457a807686970d2c007834d01a20a84643c599190b15940dd4c83822a07b403640d1854203cc06841258102049406b4c81822a01b263fcb1b0b6531f61e9835a8843100c2104c7b85be144263cc46106b10d4621481d105420d442b185970aca03440068c4498ef07e4039422b861e08aa63ac0ff07ae174e1ca85d298e703ec03544bd838e11bc21483590c6610ca0c4c189097931c6021825898df077c0334c67862a319a636c3a9170f2e1c30e4c5f87e602d462f835c98d7141c224420f841e06ea151c02b0b0601920bdc2a302f531a601c834098cf0fd409f4c658b3e318e304835498c32bac03246eb84ae1baa62fcc1f00a90de604d8378986330c40274c5d88d20d5a5ffc3f306a924061f083548f9b00d41a047c983c201aa3dac30b098d1ece08d806c8f5f0f641aa42f180fa00ac17880d08e03046417443bf823214241df46ff8b2e182204fc09f0041097e0bf848504bd0bc62cb857f00d5067625c8260830b0bc410d818503391bf637e87af0dfe0e0c38047af870e0e143da46fd8f5e1bf41c787b28927086c0c284928f8f0f641ad47c383be07640ee89008e0b12845ff44cd8ad219821c5c705099a0e2c1c283810f910e2e3e3838b0f9913361c684cd070e1f0a30cc3670c31316e213856098b311bc1ac4619820616cc30c83a698af18141ab4c55872a159a629c3e506a931461b98390989f00c45fa4c4d823607b40394b03960601aa625c10d01ad02861cd80a098930d9c5bf4c4780ee084405b4c45885206ea2d9c02b020601920cec2890339066e0c3819a862f131c28f8269090613420cec19d0b660c5a621c20b03710cfe1ca856285371c2414d833e988311bc1ab4b2d872a2cb261fc02d03ca019a61ec5170fb906260af8189036d0c76086831c987704341dc4bd397a618125acc3f318622d6261cc02501fa019261bc025185530d60138c3387e6060c618cc1f06a930be2b88ac2985b010c5614b93839605745c94345805603a403e80650af215f42f68589068a0df41c2808c97e32dfc1ca8bf096272c4c0484c2b80ce30965b28c250c0a0d52612c0430af215f42f68571184930a60ae855c96df009c5b74c2781620232612c04f070a0d12611c3ed06a916be2d7863a9843180c1a94c1f8aee183260ec3ed15f9306e28283b697b7105c5ed416f82ba05ba60cc5f10c0d2d265a483ac982f10cc3198356982b0d5c574806698270e6c2b34bd1804e2f42316c62d0c0930461b28390981f2e2c06842f786921702107c2f7041d303621485608bef17c42fb4c0b8852159a604c429038e06da603c429036d0c1606d830501ad30160188bf6980700340db4c0189da0fbc1d64bff850e12ea5fec27d04292fee0468007009d2fe603e8bde97ef044403746118c2213e25fac1f100e12fce2ff85f2893b104c20a849c97e316f41a84bef835e19ca5cfc593173d2bde57b805c86fb0df41a24bed86920cea5f5c11115a91ec61b987b08027165c009470d80721c32051c0a306f52afe2138abe959f0e6c5ef83d7156a2b3a5f4c39f0ac12f9e071839f02460f2c31086230b2617c4066800706892f962c7861c97c70c0c1564be1808a194a55dc033008a2aea5eac00701192dee0c1804306e62dea571c02517aa060a2edc123073e2b8a23fc2a50bb611fa5efc123073e03325eec42b036d2db60988b6c97b707ac00c4bd980f202325b3cb6703052d0e1b38b4297af01f404645eb80f20372182c3050bd52f562b78bd396ca2be25e8c57116b12f3e2b2855a979b07dc01b806c979714542bf4bc98b1216525e3c1d700cd2f1614981ac97870fe41dd4bc1896e098a5dfc473177b14142224bbb84aa024200ec035082e07ac0d28341003205f425c801d00b602e412f4bb98be2185a5dbc37306892ed60e2842b162e2c9c3004bb383ae040c5cb4bb18856159a5d7c01f02f92eb620b8b5e96232c5c5b38b1097572d945d4c1c500cd2e9e0e2806a881f18bc307840e974b0c0c2f54ae181d22b822bdc043004a040c2bd4ba38076105c5bb4ba184ee06b25cfc62107952e760228141025a04ac5cdc62700b52e662828440972f00b40ae806b172b2adc5624b9386ee2e3a5c8c1f10e1d2e3e2bc806a8a4700ec20b834089cb09540494307860e13942914b8d806201c25c5c59706a12bc625c8af097130e6c06840b7817202da5bfc39516fd2e1e5938064970b18942f940a180fa03b4066409d813a02840104b83831e089a5c0c15d036d2dfe1e883a696fb0ddc2b68050896b12d420d455f885205742af860096f715b42f6834496f30e442fe8616966b18042df855f036e)) (q (ReplayFast.packedGroup 6 0x2d02120c04519f202dc10882409b2b095c0b84bff96ca36525e9cbd317fd18ce3198d708c470f74066c37302460f2c1cf80e50c42188c2c985f11b3603321a6c03104ea0a041a6822d00e136f649d88fb171623d26ddc5bd1891362e0198d8a9b73072448b4db7852e0e2a6dac465128130f6263894108ca30f20f3c93b03ce24fa6d9c93b17f223ea6bac15702a2110c1e780df08ba35d26c0c1271b0135ce06f8c4880af015c6b94241808a01dc0a2824083cf10ac0f34d8d83de363211fc1ef08e608fa6d8c1cb10a514966a7812702ae0fec6d780dd0906138c18385250aad36be06e80d702160ab26d6c1cb10a936362398d8c9b5714346b54da98856359a6d3c9bb13f62a2c67980f5156f01ac55b8bdc9b4b2a244dd89fb01ea2dc455b8d289b27074c6c94d9183a6364254cc3ed1531368e1f78a768e3f0b0c38f4da1808a01dc120829581320a5405f4d9f907203f442840cf820203a444b40cb8196033c0068d7d869e06ea329c1a5002a006432982551af936761cd83aa9b0726ec6bd8a4313f6360c54643b986ca0ee2670c119064207bc28682ed13a205dc6704d8384ae360a6cdc007176d012e0b680070096022a6ccc1cf14851c861618720965b13c45964d978a2e1f3a635c1ef18d536563028bfe929b072c4a64d93839627ca6c8c1cb13f9363e28684469b1b0c8c1214d8b849a09440bc4d8983a635a26c3c2a1188a00340654d8597a6330a11fc323047d360e18982d2999b33340b74d81821605425c7ca8114f233c40838b8e863b0fe418e47ff8a4e1ffc54541e7873e2ab20d1c1e7034535fe3058cc2961b0c845864d3389da34da401cd330b011ffe22f8a8c8507200c3ff82829afb029c04a4d7b8202290a6bcc101149d35de22f842709de2c3a6bacb1b00d534de22f8d369adf0c846b74ae995d201aa6b9cb05016d10d62138461086935c62138461086535be0f382429adb0a840778b6b171d35ae08983ba9ad3118460a4d6781d22fa45c74b13801a056c5894cc987ae33226b2c10d01b1358e0868d009ac3040c2768b029abf295c4dd8ae311a935762318a8a9ab70c5409f425b84b60a0a6acc1d713e53556074898e990300dc6404b319aaa2cc26abc0b101da0232583c2a118851166213845888732c1c21c4d55802e049c08480d69aa730645db4c8183e632026a8c20b085605745564d4f824e312a0d3c0330172069a6a6c0e5015a2cde12b8b369a970c444e04bdf8b262f7a6a4c2a70505351e2138566883f172420f4d45861e34460578d109a870c042634aff822201b457f83bc99db03941508cec95ff06fc57f4d4184ae05b259cc429167134fe187841e9a7b063c0bf440f8326103a69dc0e5027d34e62b28b809a6f109c21a465d83ba13d407f865c883f082c0e18228881f100c207841e9a6b02fc02d4c2187ca0e6c6104bfd84f22ff2699c5210871174e1ca85d2981f0e7c6074d31823607f2697c27d04d602fa696c4090b6134ae1b983ca827b048c09e4d29885207345c04d27873603cc1a84d2588c228e2691c46b147534862348aa69a1310ac684413d81ca04f268fc1dd16b92af61b180208b63071c55e419b8b62066a073c39b01cd16be2d784368bd304fc2f483ac9a3b082c22d44e589ca0602073c0e7074d346e04c808101ad31d665c861318e934661cd8c9918b6180a68bc111077934565f486029a27043c0fe4d1181ee04fa2c8c0ad17f2038403e85909a1f070c07282a11886185467643cb82460e7c1e54b8b873e2e2c5fc4b0998ea13d45844d0d8a2e1ea2685c11301b1342610584589a0f01140198b04975f005c5d74d0581f6041c4db4d0386420bb2680c12701b1262668080ef020e2622680c96d01e2291a67fc465163933f60e589f099f7072c0e789e899f3084c096807699ef08d41a649d183de143422443eb87a60fac4e84cf583de32ba5eec15d17b933ce0e589fa99e30e542158560996b02b45b080070115068e0d18cb499df0e6c1ca897c99db0e7c09180ce99d7094c12780da95330f841fb8a98834f069c02d435b87c20d6a674c60518f9339e2df860c996f2c6c0324cb584b60062249c28909252e4e0168b92972f194465b40d183860342178c0e905e12b3e0738ace8a9f07145cb4287850e153a659c53b19690d2e008834a98e7009463942f585ea32ca1dfc3f9077d1956076865499cb00e419d419d852206721b1c4c906c5338e21581ba8dcf1b94361853d0dcd3386190824299bf04341dd4cdd8a1a335266dc46308b133661ca83ca99af02b40454cd582260ef2669c1f900e133461ee83730795329664c8ae919491bfe48086ff17f1333e0fe870e9843316c6104ccd8b5216e2665c3d306a933261ca83a88ad715ac32c84fa97f303845fc4cc783ee111a662cafd0aee163c5fd4bd781c22f5a267c4ad099d330e23083568ae7074c61b40538ae6014a65cc337197133060218bb6997f0e9c631c5bd18c532f601380b117f532ee1f28aeb0b652b06560816c86bf0d7c1ba4cb9872a15822e6c1d700d5153e2a785cd0e09303e150842b181d174e1e98c5b0c26174a65bc4c70a360c0417444bb851612ea65ac49f0975153e250824489a7153c14b84d2895312a426743098612131a659c52d068f13641a34cb18a1a07bc1764b6b95962ad40dc81b5069e2daa2f3c5090775) (ReplayFast.packedGroup 6 0x5740e5899100fa03a41cf864b00d604842c0857f00ee2cd42d685bd042210a405b805b031e08b4119816f02a2055c20483cf068235d41b283b1074e2a7a1a6c39f173e2b820c2c02b066e0114542898303960904074806b0c9629f42bc812117d201dc2148185151d0976066825d139e2f4c542425d819a09744ea4323881205ba18ec1ef1b562efc200425d8efe2a2a120c1030cae08fe6dd857e819b0114066823b806a2c12101c51707b60dcc1e641a9805a1f22069c3fd16a5033602280cd19f2034c0a0c0310352050402d41a9808a33e41a68626834318545a04185808a33e410880b71736016c095822d046608d40a881a902ad0516101844481a7034c49189f1005a0334022814514ce33f44ba842b0c9603a4090806b00ee16041038d38828b00d409d40d3819a0cdc06989fb141200d41ec813b06aa25542158d1481a7034c02280cd19f200d409d81a1028a01dc1038211016e016c119823502a2037c0c241a9876611120c2c1850352072c49e893b085601f419b8c0f17d224643098ce1189224da101c50707f506a60e588f4830b00bc19b8185156e06a20f3c34308961f1a0d4c15d03cd061655b88f4828b011467c813b026a0124090812b01462e743138b9b016e09040a28147042208f40df8185154224ec4c5843d0a3a0eec1cd8a94830b061429383df0a2e11d42638acd0fc21e8c21e853d0fc50686066803502760cdc4978a8112fe33cc0168da881a7033401a813b01a6255448489fb01d2118415140d3819a00d409d80d31246295c533897503ca00b423087c701d22ba2069c3370342118406941a1866e01140668cf9006a034c0d08077040e084405b805b0466055c1e783530c0a16dc69441a1819a00d409d833701a610b40228cf9026a0124090812b0146189c5cd80b7048205140a3821108ea08f429381bf04060acc213802f030a21f449d887b131603a428e86391606136c1d0839b081a102c2b5418587b20dcc3c88745030a1dba09dc04519f2049c03b8211016e2e6c02d8081046608d429240d3884e03344978a8103a600b46b3897f188e290c6bb8b8f063a2a32066c0cd0276313c02289fb141a2674213846115aa1c3c06f81bf03da279c1f980af06b218143068ae50b6e168c21a81391a220adc0908adf0371033609d80cd189e29bc52b842708c21c3c0df81ed136628fc0578a6716122984602897500fa2fe45e48dc2819b04ec38781ed15aa037c62780d31512274c5268aa107e60cdc066898f180a2a6c67886131891034e213813b066e034c4dd846113961f1c302860318aa2fa44e28c05128d034e09d870f03da06fc0188045064601dc04c805b031e06a40d0823b04ba2db405180d308c22a04521862312fd034e0ae80d3149202bc12b86f681a708fc30285930b4e00bc5fc816d04ae25aa04ccad50062199404c826b04d204cc60280d30042059424b8485080e0dbc1a0432383da00c40228207045a08c402d809b19260c8c2308a811486095c1b986a6864734a42b2860b047e2c7c540423f86b6290c1b982570f0104ee11f8909047e248c399813b047e24bc0df893d11f60c8c49d83e1052b011449d8077006a23ec14a8373035206845b688f51b660f2c2cd8628864706fc0e48919042723ec022821307e600d449d8373064608d449d88fb07e6111467a850707fa30f2191c93b1b1a016c4a084c70802026c6cb423f847e2bac4fd823f839604ee1918909064604ec39985f1127a248c01a88fb008a24ec1f080770bc60d4c22e8db5047e246406688f5026204bc3138da100b5178e49d837311f602bc09086050c06161c2f685fb176e336400389371b86178c0f789188be324f4491842b040e2e042b2860b0b7217f42f8858911f60fcc1a98db511f602bc1f98337127636f41b9833f176e0e4449b800706ca14146e18cd512310c8e09d832315d72f4c4ce432382760c8c4d98a670eff2be4379c3e115d50c8e399813b064600d40228077024200b437989d313960f641b9864b128e04c4097862706f6016c14a86651b420a440f784731352100412b877e8647081c0168af713a610ac5c085650b02182c0358cff01be04044eb89a908e6141c0f78d8d18d60c8c0bb82ec95ef00b4379cbff00cd04ee49789fb0e6604ea2f1caf7052a2efc02c84010de504ee544804519162a0403b8121137603d4016803500d6192c2c0857f12fe15942f1859f026204bc313805b052a029c6d081ef07ba05746718473148604ec15b8d82991700b41038da6982310ac6458bdc8e671ccc0e681d312110a5602d829504791cce399890913f600ac6b44733982206a40d08427008a1ccc2308dc712460cdc6de8b6d00ee08b411a869e8e6730440d481a1084e10b4022892f14ae2a0401683371ace25fc5b68077040e1cca608c035008a016c05384271b8a368422e8c111b4a23ec491893b07e61f1c1b986050c0e2b942fe8d71072210241b287cc982324bc4dd8a57150200b407a837307ba01ac31c857d081217f460887cc9b8b10b4103873308c2371c6e288fa9b8f11846d2c02d18291cce497802d1b491c5e399871702d61c8a0a0c0b7042205026e1c02f01ee370a6e2c3f317ba339c1a94dc384ae022a04dc09b06f5311e190804519f2049c6238d809b8305746714dbf873e03ac6cdc2a1190f057421581c9190e))) (q (q (ReplayFast.packedGroup 6 0x33a2109c25f0052010c5b082130ade31342c38ad50e1e04440f8898f1a9a293212fcb91141905c602b814700f605bc12f827b04fe1c3c0f6834902e109fe6268ad501be04440e6802f118a227412b82a1191e1814661427b84be015c45a425f88c2020a109c04316c215bc2b685710bda181c6388c23042610ac12f8451163d097e2db815d0e0606da109cb91140905c619b80570e1e17040df84091ae218c431a85a9005e05740b88257118233c4461413783da1c3a041c04315e901ee09b807b028e0cdc56a870f01be07c40f68a43151229e40418a80826f01ec0b7814700ae04dc0a38c4d148605bc19b8043004e2b543878111037e27ec0a0897e80f705bc0a3833700ae22a441e8841132e010c013842b02ba2b5401c870f01be06fc0f881ed137a290c12b8141128a2fdc4dc89b7072a13d462d8aad0abe18c42d285dd00f634cc0b6849305a505060ae8140826f22c409b8ad482df1c340a3c147125e051c02b8d5e828f05bc02b821304be224c0218b610ae2181c6118cc3028e24dc49e89410a0a07ac20b84730891097e47d821397a6084a12ec0251865084e0b7805704262e8c456823380563622109c025042636244e9421382de068e02b8ba282df015c0b781a3132e22c457189048347015c0d188a317a622320d1caeb11ee009c5bd890682df05bc0d182110426072c47d4213842623ea116cac3183e330a109c029185508460148c32841b11445ee41a3834626ea0dec0e900fa2e4a0d1c16f034624bc05a8057017a06f40f7834919e61bc20dec029148607845b38c72834724bc01481830ade03d45b28d9100d505be0b7818d80ae224a0b7c16f17a6061602b88aa82f70f9458d865682df015c46a4157853e04842f5414787ee11941ae414586e6330428b85f30c4a0f220a0c07d0542114c2dc8dc082630724098413781be31340888a431132072412b807d054237042dc85bb0b12165c2f081371b8504ee34b8c930ce9020e27a808282630a846e0412f866e0e54095c5f7198103360f6810f00e502de3748c930e3101fe12b815d005e16342c285ad0aca0ddc0b8816d1a52338c03f807b081610340c88197041a05ea050c105013313d41d6408399e2184c66440578132222404c80830e1a24fc050805701322f4c4ea40a19516026604c8869013202dc4428083034a028404c848f0916120413d852303d6105c00e836f175e0c842868d4f05621c0205bc08301321c3441180b708c2109c19b80a1013221fc3e386050c0616dc62a85ed17d221e45db88351ac6002414f81d319c502de4388098814302641378281010602fc5f040998132015e0418be1008a069c67c81a500662aec02b818d0422058c2028423161a097a04cc08301321c3447d80830e1a026449180b701061c34022823b014202640d28be1127a0fcc29181eb17b60a541098af0816f020c386809912460cdc0508461084e020c3868045047602645f080a7103a20841f983530c0a182c30186070b6e351c32085ed0bfa02dc14a820708b2116c20e893b09be0cdc2138b8b06e60e745db8519072200241b481bd180e17e40e885d9054902de230808306a6181c2fe860515ca1c345f080a7037e35c420487cd06ca0e441b9893a81430264041870d125d026604c80b713650266050808317c2069404c80b71396029c4e9852317b60dcc1ec836515e20e446c685ff13ae182467f40b797a6028204cc0cd0142272c0e98461084e0cdc0418be1008a0f643e3802b013218146b38b7115ca251c06f81011ae2346c05b89a8819b361405040b78812068c05f40a194ae2a040418045066e26ec1b983dd17ce25fc01580f5014206fc0e981cf1512290c2918417063a0d9453c865319e21612050c3dd1952026621585810af202642b285ed02422edc03b80091655026621583730b0215e42b285ed0bf62edc1a183cd0012115c0db40838132222404c808310460264434809910fe0264050887107b20dcc42a8337098a130c6d6842b02ba02dc1a98cff08ba118444588850656155c0668505068621e462a85ee819b10ac26284c908a2113c55687cf072a0fe443c40b78856181430185b718aa2fa46718879106a0a7c6b140a1810602640508822810700d40228099091e1234240827f0502313c20d816518d200841b78c0501050286050887f0131028604c88550142026442281cb005a1bcc03340a190e20266022823b013203345384099819a028404c893f008a33e40a04099819a2a8c0668a0f0142033404c8337026210a44ea8b8b1321026605b80a1019a02640df81cd03921c3c48d88fd12860f840578373063a24e407c836716f2312204cc0cd008a0cdc04c8077040e04ac0978131954e313c49f412f82ba10a45568395153904ae602893e813303340228035026204bc313805b013224fa05bc0cd1515028612e8045006a33e409d80cd014227fc505895707b20dcc1a6812100ee081c10880b700b633dc116823302a2055c09581d319f6284408c8144825700ac1208d6d140e04644f440a18056011467c8035027603340c2816f131a072c074806b0b0215e42be85ad0aca2ad42c480a100ee081c1088d6d1a5202dc5258aa500b60c840f78d75031e0c8a050c07d008a33e40908b9d025602845cd8a97014e051c1dc808c82df033401a804519f204ec0c2802b066e) (ReplayFast.packedGroup 6 0x14dc3f042598a6a15243d640f18a8a150c29787a280cb03c4032425387de356a128c59b0b7e2d3a11dc1d3028d08360e9862a80270574150802f00fa0d2c0098654837b00145624181822a31da0bfc2570d550356127824d03da0b92067c109166500f61398267030205fc0f581b080470834011888304b209441298021007a08ec043848904e6099c24d824f051203540d584930a4606040df836f1ac62c443fb87ed019e0d141a640d5851209641288253004200f411d8087049a05fc333869104ba2c443f882570fea03540de87ec8513096411d827304e2099c13a818f02fe09741448c3705050a2622c885a82ff0944126841702fd09661288253004200f411d808704b20a2456b8b310896114456a8851104e1fc406f82a100fa2e246178594851309641288253004208ec13382750fd6205c407852315ba0304058868306e6206a12cc267047609cc0b381ab04a2094c010803d010e093414487eb102e20440148195066e0144348856f04ae204c06a825910190a26133827302ce06ac043824d1662334c14483b9032a0bac348825710bd0bae19b82ea85132164144882885d700a4126869100a215bc12b882b04b301f4614420d8046220c24c827305d609642128323005a072c34e80670b022d942b28605041a0d5a191cb91103d09665c88259103d0836106888684b306fc175802d00ce15f42b8825104a6008401e805704b22b0c3fb4259805a019c2bc85ed0b02159402b8259182a3094106880885d72e4402b82eb037e07ac40787f1186e2132175c18110a50b9619082e4809700240254023804600d4133827304e209d414140d5849e094c093810b01a9008e0118039103d0b4e59182268513093c12683a6804700ec6d8802284bb07140e588488047008c0338b650c0a0d5412e83d910cd09760118c2a810f0a24169823b100a211c043825d10d50b4e191808703be18b4620832285130a245b28605087a0d5a144c0870512130c4218323042e01a45e3840f01be038c16982eb03ea209a21ec32308d2221a207c0870512130c191821700d22f1c06f8d9f03ea0baa043c087103d0a2626482891086130c043881701f601a45b286051202219a144c323010e085c26281fb1a0e0c8c42184c9061e021c10b84c503f6059c1388267065a093c126848d0d4a1abc21f843d0d761af425382bb064611a40438825098601a42bc857d0bda15c41918469085a085c1448265081e31c2264c23b0fea217c0438813004a30cc42144c590c60c8c42184c3042e09c4133832d061e1a62261c0870646130c0e281c31025130e043832309860704249880e898707141914493807607d40c04457882e07ea228cad319a6212a211c03119a50bae1388267049e093417282eb0a0e0cca043c087192e108c02280870e1e07e422883231072215c3f8846f01062132228c08706461c3c0fc84510fde211c0ca802908de2f4441d445184ea099c05d832304e6085c0d582710506065405a8672810f108c0228323042e115c38781fd010e1fd44328429038e11bc421803904a2093460b8c410812181c0bf8571031e015405a87f4810f115c1918843042e09c4133832d092a122413a824d061e114456a86a5091a144c1da86b50176021c33e448d849e0934245c6a50d5e0af436044598fee065442644578646210c10b827104ce0cb44318323061e115c225885288af0c8c225821704e609c4133827508a206ac3498195050511460228422889700e40fb8180886b2f3c622442380722c12203c365081231a21ebc15d005e365208fc1ed023d0606128824d082e06021e6c1a51b150c8e191884286d30d5460c8cc086472174191836887970d2433f43b9849e09343f687f10fea0e9e12b82a10d450da6440807b10cd0c8e42e827104ea0c8c0998369024620dc03d882c86d30da402b826704ea02ec056867086d3015c404807b0fed0c8e42e83690646332c3028b2101f231221b4c057049e094c67580dd01be044409083e1069a1fac05681390b3e1824480434d80563182191c85d00ae1fec1f0826704ea02b405d83fd0d090bce0888cea8477011411d42d3822633aa158c0af0cf10a561f986b880db07e403642898fe611a4404422d956a32320cccab31ae1026607f809880831424521400b80f6015c144800b1b0a223a01fc03b17d9002e03d82891b0a009c0568815103211842138057042e24841f0835b0c0a181c57285870b2615c42fe8bf911e202f41168055000e002c62a891f007e03dc48b80410a4e142466a836501220e4c0b482868083248449484010a2e35ac3288710807f11841ad822d007e010405686070ae2015430685a30c0a161c57283e1004e32d40b48198851301ec52b428181ae044c521427b94fe0f5c543416982d605a46b84199827e04e414482f3033105c60068b5a82df14843058c9e828f00946b4414183ca35a203dc057028e05c413d807b172222b203dc14700f605bc0b8827b05021c3c0148043066e06fc0f881ed135610ac0ae81411292273456a8111138e0f4c1ca8c55155a17bc3028c7108a20d4a140cb91133d09ee0b88057115601ec0b88147066e010c13d8029039a2b5401c870f01be07b44d48141128e2fdc4e2827f8ba6272a13dc16f02e22672109c40905ed05c60b7807b028e05c410980570e1e07c4474425f98aa)) (q (ReplayFast.packedGroup 6 0x19e3ec87db0a7a1e7200cc01901d2019c44e417787f2179a0acc4ad02b1019e03381768937074c60a406780ae019a11ecb1b178d019e11e806701d200ac4c7846f03be3052225c707099e0d0211ec0e912c101d61ec81d315d9019e074810112d6037c07480f5128e01d4015806684672d9430287ae80cf08cc0df806716ca18143d7898a8467112c23d8cae803300640bbc0e912fd01d608180e91309006607480190206261200cc0e9132213440df810101d203d44a3849b016200ac03180df00ea08cc4b186bb07b20d5430286070b0e15c45618055000e063c00c86a480eb01d401581771b1229320bbc1bf016200ac2258a5119fe181430385870ae22b0c02a8007031e00644a64075837e02c419085130a1a340c0bb823d1b1e0ef403a8417033a0542289c02b1b12263a0bbc18f02ee01544e8857108ba183a268c0e9132202c401580670afa15c402a818f16ca181408080e9093635a467f896b12c235546c68992893712644c840198a46105c1b28bbb003112660158518892b12543a985290ea11256299852d0ed112263b687550a7a1daa169c1c105a511566a78127003601da226c3d3072a32fa1e6cce718b90f266608bb916fd0bce5a5835285a7082c608429785a6178a141c6050b6e178a13ac42903a22d7208fc70f023e2b520dec1c5037a2ea2122c29709a1029625282c30489027e052809e84e719442224271979a105c29183b5198d099e3878d3115a9079e1b9834f07b2079c31283c9089a11543e38c190685079e1b985f30c12079a0a2c3db0289093e213812e849b10ac300408790ba015c043410987361862043c85d04e609c4133827510de0a0c043802500463624443406580ca15f406ac589017701f43384087810e207c01c84950912093c12680bb1722035456b870d00de174c521886d0a26213c08484f504ae20c41508772817700e42ee80570e1e1fe43868bf5037e07b442785d31486057401480bb10620a8462285b90b12353205dca430ba61fe42ee84950912099c13a824d05e621b428980bb09ea02b412b86f8810f021c386881e807b1bc437484990e0600f42e98499079a074c40743cd893207342e9403d807a174c24c870d03a6207a01ec499037e0f3401e44998d6621bc21686f10c5e015c443849904e609c413382750935126624c848903d200e420d8b768c5f1bc43878057110e09cc138826704ea21bc24dc283028e207a043c023085a021c24c84890936207a307c60706ad100e201862f0c1e1042378c86f004610b423b449b8936106c6348ad706dd1ba621686b28dcf160429085b08d67008c43746ad822a2b522aec02b18290ad635682b50d6503262ae80c918891aee074895e8d5f14ac39e46a782421a5a352c8ef0396252a34ec9ff039624ca34cc48f06dd058e01981628cab071c32a42ff80561a6217ec2ff05fa1a5a0b1c19f02c51a6608185b31796025234bc04500ed1a4e1ec8b008d230414521467f839e35b20bec2fb0a7614a439c416382c605f217dc7370e7614bc39f411d81ba0472156c2fb055919c601383671aad00de01b806e8ccf011402d464f80862dba310c5b71816082c0088c08841b2d94106461587ca318c1d6461187da2d2461144a189421c14308864e809b00a402644918b2616dc6c34451854233b40ae86151889048e1ee839f024634ac2288621000e2f7a241c483092109765908ae504b91996214812e818701240614633804a2dea2d4ccc1177231222cdc07d0736009c2cd422d845a1612280cc390afa16242b880ad01ea0d9c2d444fd88120d863198c78859f03e420742cd808630c206dc36101b50b262be82c58ae216242d442c185820b1416782cb0ef50b161608753059a1d1a160c2c505920b043a5447d89fa11f4280465d8a6e1f8a32dc54d098d195655888fe8ca70cdc0218b7c8c9700a4564462d832a0da201ec03b007918a609a807a8c4f11ac3ff45f988de35722fbc46f1a4117d62378d248be311bc6914591804e16421f5c3ed07d517ae19b8bb08bc7070464e40d5822a03522f0c47318d50a2e1458cb28bbb021c41f45d3804621ca2dfc027191116a60138bfa8b4b15f42b8858917aa01322cdc3670b2e2f946ab459787ca2d322bbcad501be103a2afc025184a19322a4c3d91491123602183d9091914962138cda8a3b0cdc62d435986b20d945a5451988d2071460a440f804e0f94058840e89bf125c20d44c9862a2942242c497090a0dba262c1df1ab1130e0e982408353041c0d444a78dce13143f284a70985131629785370a561eaa253c5450a66129a261c52f0a521e9a253c53d0fd1124e1ee8c9086d30da44fd423f8b66040c11f4459808633042fa857715850da650483691406332c249890908b22b52249ca0906d2280c1ca83d90c3111663028b2106d2280c6b98a0886d328241b4895507b211644ce8ad712120d36074834c891b354c1aa445994120da437f895488a32edc5c28cd086d30da42288a0907b2015c4ef8c05121200ac5d5835888a311441b4c8b514120f641b489f088a3015c4ef8469141d112e2828bc2887b08b4309442583f21eca207c36719890ee621384631a3d0d160e2806886470fb42378c990c0a2c84572865c85d7009403542e5821e3252144c2a116d61774168425d8cb610da12cc1c11aa103c607882590f3e) (q (ReplayFast.packedGroup 6 0x17ac302428395a62a9a108c1fd0e1a2a745168461030a2a541ad860b192e172469f8a4483fb2b4c54d40058b0e16dc39f8005162507e61f983550c0a2c8404c86070bfa03e40578c01072e0a1c1c9418980a206141b4893f050601ec48840a39a8a2462028c05101460624216807b04cd06260c2842d03fa08440fc8188845710b4104c21704cd06261f9803906aa18142db8189117e1c3c0f681bf17ee231c0ae8429114206ea0c4c8e707e60d5430185ed0c0a201c405818883fb06141f983550c0e15c45b188b703f3015c13340a380a2028c1b4840b04ce015c39d413788d20c3c2cb835c814706141b481370a0a1c3c0f881f9081607f46028b33041208ac220841504c60a241b980a308d2284c311896081471b3c051837b17fa1a5a144ca49146611a40bf422b87e607e40f881bf08ba10ec1ae8c690c160db41af83b10b92098c35486cd0da605ac1b98a49045628ca124c257061e082c1444209954626443118a4e83fb07c40df88eb069222f401c84690d3504de0c2870f03e207e41988401026d061e2648a3b0626284a09bc1371476284c1fb83130d7104de264829481670bf416d40ab88de1ba2028c4a1026e06140fe82d307da0da4410881d00a2224c02b82091221014641083ed066e010c611870500521814301860712220b342db85ed0ae201ec05980ab18e201440c3824885a7128409b8936819305740e684290b6e03242b341fd894224f409bc2d3030a07f409b83690646015c5998d1317190c8e191833700ae258435d8a3886470fb4237832306850826191820885a707f409b818506d2015c51b85f700ae28dc64c86050b6e178c55341fd826e06143878b331536015c516846f10ee21d41b4833703fa0acc08782d705c60b741708a9d08ee261435886df0d56096416986bd09ba12941d0841d062a15aa1cec3f3097904de1ce818506d2102c47483ed085204dc63a88e4826f20043fe88c5041204dc45e4209866e11bc62c82090c09102e108818484930924107439d86d2061410888de872f0fb41b380af15fa163c047434398b2181430185ed0b6e076419b815d188a091c10484bf09820d0a104c5b715ca07640ae84290b622ce46948c0b188a304c205840d09d608241cb847e83130dcc1a1833718160e742db8ae508de076419b84bd167210a460581890816103426d861e8e8b0c3c69d473f8416302239dc07b11d9184603d8a9e894312845c8807b127d165e30685a31a2112860c2873b066e06141b48c230c06128451c8cf114651286611860d0b46181c2fe86050b0e2c841f6842d01f20d9c0578597011e18441c982530732095c250473d84ae023a39dc369153a28b4141c2831959107e187841e89930c3c264473782ba169e2d3856e8e0b308c60f864a8d8b238c23488ba89cf0aa42734185830a177e02b85de8abb0f645764185830a2694382855c8d370cf434d843b0d8906160c288fa8e6711bc2aec1c50ab91a9e1f589c88b7718140decb650b6e06f21ebc42903920f5a1bbc6051642174a13fc46f02dd06161bb818504fd05be0b78274875311bc6058c5685a30e541e983a884ff2b5401c82d104fe26844da846f0b7626bc5fb811b128e269c2cd85650c161f1c4d845bb88de1cdc310860518fa26c21e6c5e30b7616f42e943518696349a13fcad501be00e413f8bf70236251c19b89a906a20e7c4e5427f934a0cdc56a80df13aa0f3408789c504fe26a21e6c46f066e251c61089c4867f081c35342d180722b5419f8bf70236251c1e68045134a275423489d304162b5406f870f037e00e456982d10b722b2c2c485c3044e063c02d83691352029c0178b36879b0ddc45288af114e0f342cd433f936627544d2833f15a6274a19fc42b066e1ccc2f18565138a0cfc4e547338e6626622efc3771155169e2d38d4085a3178c2cd899484370a840ae86050c06169c2ef8b6b02da086c1684737872a26c2399c42b066e11a462e825f0c0a16dc2f1899a8e4f178c2d7c5651afd0f5e2d783d68e4b185c2c4808e8e3f10ac1cd82a104a2093238cc4170891083e0ae81cd0852083c694471180862dbc1ab470593aa11a44d243cb88d2092a1bbc049052f02f405883ca8497082c0ca81c1052d0926124824b06ed0a3e25c828e83c713d40f1444d94a60f4452a409586ce1132047c0950006023a380c02b003201aa266c2c309991566192855889f309b45a244cd894a029426684f88df30a4c16d817517411bde150895a8de717dc378c5f5146d1ba623089148cb70cd402d459b83862c1a0bbc11902ed093619b824c860303b42cd407f8602196a025c1cd00fd0006000804a8d77118468c46b380563582352c0f9168519c60138cd6828300b40a0400b826a002a317c0291a99189619b8d46851f0a3c130441f883e182a142c26b15a1029614280a48c1f11bc24a46098972098a300c00d02d9179e0ae81950ca517765f98390887323cc076892a85831c94391853b0e4d02de21c8a5105821c6c38f80b68ba70e6c07685968b0711a43e345138a26160c3b0852f0ebd160e29a85430ed5144e3b187670a621d7225ac36903d62a22242cce5090a12d20a5c14b165d0b6e149823906590a3614682db065912562c18068891333342f14439892a12220f1c39b01e6078c21c83a889a307d422444ad82b634f2074c1f51b1d) (ReplayFast.packedGroup 6 0xcc5b28605146617d43e340338bae0012011c0150106001200ec0150e66001200ac057002a007451b401580ae005404a80050312105c00e8023020203d400c8a13030a0ddc23d83568047062420b8005054611742328b991475007604a84990009005601181890066001407e80df032206940f58bdb082e148c25c801502c60dbc24780f50032061406d8125003a0c9c6a4419181fa0254002802b0206146451640fd8092001407e8cbb052903f604a8005054611a40c8409580ae0252055ccbb0009025655380ab0312001404a8d788157062400280ab1472105c0e2849508ba11c45cc8aaa8157001419f8189000a02ac0e280fd030a07f406f89890a46049c34b8d01018a2f8a0fec069164e0b3457e40fd83fa03f407d8a4683fb01a45938c1d153902ae0c48095882e07d404a84428153071424a40a38202125204ac0a9088d014621882c71a21001614180511222084405180511986182c2e4860515ca02540558189007634b41a08365015e082c0e38b83000904de1f981368147062404a813500a2028c03d80571746250a051c051014624fc23489108147014449e8051122206240fe8417012a014449d83e106ba18342d180e901450d5e28684d0812b014404a893e83cf042c15480d8812b02540c281e70507014402b837d1125079e23b828300a21bcc49d81e706e623d436783631a9d0a0e0288337127a24dc230828306ad025604a804907432e8c0c44095812a06120d9c42b1a39025604a805703fa014449f8911127611a40d941fd80a224ec02883a103fa24fa1d0c051126d0dde1fc8daa831306241bb837d80a2123449d418d87f61b520c4c18906ee01440c64305802e0c121bbc369039600b45768189186e0f641a1c05711c9079e19b83d903ce34541aa42cd953a0f4c551418980a206241668910867f32ec51842cd831228cc1b4802d0457072c2ae420f84ae04ea0c4c18906d2075c0168c9b03120da40eb802d0aba2a8a0c4c20f06d20624028821108d21c9c49e893b03670dcc1ec822b128211ec28b86cf03661b82115c3f90a0a1b341af83b684370dcc367421180a224fa107c36900a224dc02883e506aa18142db85e3127d07f60f383e506aa32e43014191997628b2069cbd3030903260ff8756812b0144449408383be183a028c08317d60142041c06301a62cc4028c21b0e1a01440c8896080a3032461a805101921c3409a820e80a3032409a809500c6020c65080508107064450980c904221bfc070808303a20a8451a8cc30c0a07f43014083917e1184041421d82ba10d2108c0c9026a018c0c4870d019204d4031818903222b4c51b40c9819206120c8c0950192087423783570c1a168c0c8818500c60624650821112d5064610e846f019206141ab86050b2602545fc822b194229240c2846f0321087610e821b15a6263a123c11b166508760648185012a086c5698ca1149a02bc1f98c650e89086e064820f80c601420c8c0af07e62c7c59d874481932b5c04ac063012a034a054c50708f50256054870f012a03240f48a2c819303241b440a9812a26140c8846f06ae180c30280a90e1e06fc56a811501be0cdc2148be914920a840fec491067e2daa0c8c095019206420cbc3d7145d06460fe8368819302544c280a900ae02545168ad5022a0254522802f0e1e06fc56a80df012a095c10d8a950b062a72054c039043a0d0c10b8c830e1e1c340df836915aa037c04a802f06ee010c054896904ae2b0c058856f0ada0b342c385ed06fa023a054c043005e0cdc03e815d019210d4329855b0ade181412382a1032e06442b2804f19862184054820e86ef226c460815d054231142d788e28687087404a837712ba0d0c44d4377843a025419b8377068628b21bbc8bb07520e7c46e43438c9e310210ec039012a0cdc10e8c8317ea1c3c3868a4d130e23840df8a050086009c03e82a102ba0a24143c55b069e321210ec039012a08744ae898711360a1c4b4834315a6254a1a1c1c3004e05741a1421d812a2a6c01c8095050e0ddc10e83a107af2b4c4ee43a180720a1c10e8ad313ca30b42b785b70b36281a10ec027008601f419b815d0bce08721bbc8bb118203ac0e18ad3116600bc12b821b0d8a0d5a10ec55b142615941508289039235f204ac095023e025402b80950072320c386821d15aa037c1d08377081e22521d0c40f112d0dde01c8377043a0e8456a80df09ea0f5c204834106ca18521d0cad501be103c44f43779722025213fc2130b61025604a806301a60ddc10e8ad3190225ac13f898e872f0414207439387da061204ac09506ef08744b04287822a01b204ac21d050e2ccc06f809513150a1e10e806301a60a1c2bb8894850f00bc356870f037e2274143896b0e6e192a1a1c1950b4e192a191c4b718d108761bb8c52836b0574017807d0542323412b85990b5a15940b6821d03690b6e0178c2885a71ab4667429580ae237a144c0eb00fa057415084530b2a2d02143c62d12c103ce079871e84230fcc6a24083810622f20fcc4070131034e0c48337030a07e410883ed01a624fc63c82838c0633c449d40d3830a08441f6818903f224fc49d839500f6034c141891281a7148c1af80d285070a1c6554211831224dc0fcc18504220a0c0b3836703f10a0e0c2821107da1c341418ad3146e2a846558395050f))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c1c28763194e1bd2020c7d10eb610bc0ef81dd0faa010449a43a982360adc1db83a914b90ede1ea828d008e086a1d4c17704010ade1ea828d008e0ada1b8c2b706e2077c0ee893502ee290a1b8c3390812086c52e891d07f230ec1db84e910061c0215bc2b7038e1a7a15bc1bf04360ea448e4047806a0d7c1bd804706820a9e1af8371038e106c248428d87aa076415382b705190e461b98a5686170fe4284855885fb1d6437a83810eb50ade1af87cc854f017408d833901360dd40ec83d5054e2a3452b83bf06e608143ad42a787aa026c1ba8415054e076411c428194ae0dcc38587d3071a1f1204dc48709bd01761ea805d01360a02153c44906e61f1202ec03500b90a3621a8a5685031ec452b4239848229e2094c129054e110a08dc3d50502046c1a48ce506ca26ec46a839114ad046e2fc811a82970bf40a5411b850200e41ea823906be2b54387848d0d9e0ed41d8811b17ee1b5452183c307821a3c37089e10616103414682b6847300e46348ad50e1e1b240df848d0236290c11c86bd061e0e2c1b9841b0d9d08e611c84f9155e199a246c3fd091a1b52247c23f14f112361ee83d1136d0a0649783d5050226ec52b863311a90a061ea848d091e24bc2fc835f03be0d9410d838b07ba18ac01580f5015e15e42be857f156a16242cf8bf9011a124c6a2896f00f20484140441b86ea121c24b84950835123e49785f9006a0d04204848e892b026c1bd826d013e13540b98763071a1bd2248c7590f8a05cc55e448f80561b9c637448d87aa29e411f892e872333041b985f30bfe0e42245c0bd0d090e961ca83d109ea0e921c8c0b507ba0e4223fc0bb17ca3122238c0f70dd5116e1b989ea80bb011402e4415882a294a224c367125510d61b981ff0eb510c60ce828f00c107660ec81df1209105648e84c504810f565408355800a299a0b7c16f14910c5e05e80b10d0d0b2e23782c787fa1a4c36a4273815a1a1a122c4630495019e03382bf086107ae28b824480cf149c033865107b610d41aa4067972207ac28b8067048b0f6c18b4067848a149c033424583d6145c293824515f60c5a122c1eb0a2e0a0c2168a79125e0e541ea824503de12d41658a42848b149c1398449058e1f8c20a853b048a1f820f5c1eb08630f6c36a41eb8a4e07ac033c3b7099e0f6c0338d4308b507ae141893314fa10c41ca847103de07ac52189ff059700b416544718a4e09cc22482c7082e1054122869d0a2511964fa825714810d5e29387db062e0d5c29485d50fb10a0e229851705050c5e29387dd1a861944238428388ca149c14186510dc10a0e2328527062e1b846a18282862f0c5c3704001805200021abc52706ae11c618b806688b71b6c29586d8858f0b1c32e87a088a7001453841bd841607140de8b2480e7044403940ef83b603bc03585810aca166a065c0ef039e0a8433f806b040e16042bc86970aca2ad409080ca88a3069c14443a184160e82223ccef073e25ea1f6c5e3120504b62638309025a1a5a197c52703190a2617e832e8003095c0e4839f05120a840758b410b3200042ca43a18856178c321845a859713c41d042bf87da111c51242bb875e148a15cc2b90e3a1d2415d874c85730ae416582bf0ee10ae639482b90e450a1e299874e81e303c414384510a8e14e43f34451850e03c43d485310f49111e2338a8a8887042c06c443589a60cfa218ca7d07aa2a1220ecafb07f60a1a055c73501561cb2206c6b10dbe0af4355440b8f6e1eec29487b887ef07ac38c43ed88e2119451c43df87be1b7a1f5c4cf0a450f7e35e82c30d550cfe1ef833f0dba14c437043df8db61b5c29786d4847308e437c42c78a820b1a05bc2ed016d0f5e216865482fb132c0be41cd839a11421d4c24114a50e860838c6c871706144d6437d8032247c07688f0859b0b3450981c5122d0b360e181cf121509ee13d837d0742368c4dc40bf817e0e2a141c2cd050615042a286e285071afc29d86c084f70a0c13d89c087430f8c1ea89b686fb0fdc1f583df13850dbe36e86e10a521b7a1abc7dd0fb614b43ce43558d721b5429b86da867f150c29a86e485e7152452142b78d7a1ac415b86de85470a8c17985450a6e1b92193cb5714850bce36e85330dc10b3636f86dd0a7a1af2033c067059a1f7c2a287a0859b150429f853b0f3d0b1e295853f0f450ad639787210e550a8e35e86bf0a5e1b0a14ac48b056a0adc16186a2850f03c456c87d90a661e72141ca990d4d084618783e1162900062d685890001075e0eb8aec841b3634384855683fb03dc24941a5834a27640e189e2834b07240e08a128323064448181cf13c506460e58db8831307ec224409384ae040404940fd80fa03f20c3c395020a0bca07ec43d0ba5036e13184b9082a1f32055c5330e71024e3008092812b00bc0ae82a103920a2403e82868047098c25c850b0779007600e8a42802b005446a401d830e352c4d140158c5a2892002c005002a15cc00a800500462b8c0c28095015600740808a4d02ee2a9c2328aa8815702ac54d40958e22005200ec01d002b025400a80db06aa330c1ec88e681b7181404a820d0009025600a802311d1020e20b8356804700541d0401d8abe001200ac057003a008c00a80050056040c08080f51426061451681770be2126a019c58904aa023a011c023002a) (ReplayFast.packedGroup 6 0x314042847b07f211dc2828cdf022e117407e80a3124e248447880cf81d6033a07ec00501e7289452180c5010a11ec1fc84770a0a337c08b892f00322a04545897f019f166c1cf81a0818b021422e80c5144a03f40678b8d037e03cc51640fd945a284c0c3890f039e05ea062c08508ee117408a8ad5019e2b4c5c680df01b610ec63480c5055e046c07e8a49025a291207ec0fd0287001453040fd825a001407e8972825b0f4c1ca81e28237290c53c838313060e9c4ff4115810a045408d89191976291208dc45d0146046c05181871275046e002891e822b290c4978a8103b608e2051c1db0145032612b8101011502e629082748157145c1d04085810a286c0028a25010b02e402281a7010a045429383eb025a0afc05582a301060a2205cc0b9022a0a0c15f8527000a02ac1f889ef022e08f40ac40b9810a045429382bf017203240418a430622011422886bc8193021405c8035022a149c22582bf008a04b419f836f05461434142814f178a016a05cc115057e149c055cafb0319022630285b707d902160448085023502265448085859602140558117022a149c640851115aa11b405c86df09da022205cc46d0a4e290c27783110f4e053453c83e70fb502ae05c80ab02a502e651280ab815613a408a846d006a149c225812d06dd02ae0558115006a149c225812d0172056423681df03b21b7a05cc085008a069c08a8527025a00d42258289054502ae08a80c9006a149c042844b015613a42778a4302320eec022812d094e0c640a7814900b61a5c0cf82148157050c08a80c9010a05cc4978527025a011401a844b017211b40ef819d075e0d0415386dd01560b7c0a782fc8157149c0968119015606d416c82059ac600620ecc69f05be0a8a0cec3850eb905ce08a80350a4e112c0a180b9079e04b407882df038e144a0a1c085019200d408a8527089611b436f84190a1e13842718a43062224bc0228d63034e0a2407883b300321cb2064c0c902a62894064c1150a4e032423683f10319032608a80c909da29e2064c11508da149c05c84a9038e2bec1fd875d18f604b420e40b988da1b7a042c2d301090226235800506b1021604289110112021415b8115011202142358005187e2d9430287c7143102265128085811205640424089810a04541b48bc716ca18142368b1c810b24bc1b4811508da0a1c53c80850172076408c803501920d0404d8adb06f2295c54083730f021f1404487308193045423680c9050e29e4042805903b2046419c819d0e2e00640938a81028605ca0ecc46d0465021601a81150a4e0a1c53c844b08da076408c80850a4e112c1a0809b06ea0a045404085806a11b452b804500b60d7c540828f06e61c2c3c080850e6107660ec846d1486081427786f50ec61d941c7838d0eba0ebc3ac40c983b2045423680c8870b0b7c078428783b204542368287125d0d6636f84ef14790a1e1f386b3069e18620dac2870ecd065e1f28c7e82ff01f421e83aa822b06d41858359006201c40df8b33022a037c08b80cf085a05fc50980f3032e28ac518895d073e366a0d0c2a1034103ce5098385143603cc4b0438581fa25920bfc30b036a0d645998115022e2b4c06d8391070a11a40028a3d02fe27b21c8c03115a62ccc08a80db00e206fc06f80cf07220ea400289e3079a259a1d4c46907820ea41db834b0cda095c4a7418787ca061a1e0c469066e10ac079825f13150e465998115019e0e4452743b78856082c12c8aad13de253c0068c0e87530e6c1ca89728723001407e8978870b001453241b586160d64599811501be045c56980cf148606d45148a2313b6256c37b8447190d06d6185835916660454521803100e206fc08b8ad3019e036c0da8a7907070dc44bf41b594fa260c4ff81b502fd0dc603e80d086b30d640ac892f06b30c2c1ac8383070a0dc451d4385800a0e145358a6d177a00ac0df8c9a870b00145398a7100560fe428283d908d232dc66f801887070d640028a67000a08fc530435986b20c2c5468371813e2ef422b8b9886b3123c5404329805a1732185c0410597054c51242b7800a27620a9c0051435025e1fc810d024e353c0a981550652025a0c3c367030d0a36034857f0b3e0f746a24233840a1f0c34f417387ae07fc3a0414387ae07fc0908c4b1aca05cc28d8767078e050a0b9c12118960fe43ae83c302870d8c3ad413d84aa19c202ec233162d010602e804102370014537405d80820f540b9811b00ba091c08b818508de0d6c30685a3000a0f845998b8d180a1b540df83b118d210241b08a41027a25e202ec0410596046c1ea804105a611bc163803915aa1c3c02e814284ff120434c414388de19ac36783d918b21b5430281430d1e0f14605421b8c5a317a0b9c04107aa05cc08d41e386b231a20b9c46f07b231643028ae504fd046e020811b02b30014491411b8e66010204fc3f902320c941858159077d010654483d50082235422c8a56808f095c4fb40418bf200d408d83d500822b540678117022a1c3c52181bf008e017410d8a5306a225ba02ec35f06f631a40b9809e808f011c0f18c69018a12c41c8805c83c7290c20484af00ba116c1b98a53089a078c4b7405d94862d543ea404786be0dd404d8c688083046c1ea805d051a011c1b882b70f9a0ea4020837314ba24741fc81df0eba)) (q (ReplayFast.packedGroup 6 0xc01e818500a2284a08bc08901a6000c062847701221f34599830b07620fc41da8356822b000c01e818515f2242a079c0c50112099c069c0c50197000c01e818517a6248a062c057000502260028a61000a29c400280890006015c01e81850122031406580d2818b000c06280570122022401e80350e1e2b540428ad501be000c01e83fd0e1e0e4c0c282c70d7210ec0968a49061e2862069c003012200f41c98185121603cc48b40c58006015c048803d0726000c02b84770189022600280030112015c048803d072631fa044c003006a02240698cd31245034e0018057007a0e4c4918ad5192e043c4ec89f3129e32ac1cd80d28113000c01a811519a6000c0b380570111045600180570de6000c02b803d07260d4c30285b70bc6286a044c003007a0e4c48580891955017602e83fa81e7107c65540cb859a3292048c4691435000e001800501220f64465406d88ee0c2a001c0050122233c001806d18b218143058ae50b6e1904036800308de178c05c40918122000c002806d08de248c0ef802518290316197830a812300140488ad707160314650845300da0bdc204800500a228fa062c0910006001456b838b00da11bc10d409180da00142298091018a2cc43568a61019625d2062c003000a0e2c0b3806d08de29840628c98812301b42168003042e11dc237809081a7188430240c58c0a182c57285b70c8202e62d88b3909461cfc684815f012b100c210406d800a233403680b9012a03146508a4d0006001456b8185026e29d2062c00300da02e41048094817301b40018005124a126453a4095800a01b453180b9000a0b3c18080948173001403689251976298a04ac97716620612036c003000a01b405c80c500722b4c21289f5004e2904232819503aa0252062c0b900da000c01c8ad3084a18b40028217034a11a456b81850496278c10889ee817300145388003174603ca036c00500da299405c80c5000a1ab41cb8a4080db01b456980b880db02e40018469000a01b412589ec80db00e400283cb081e041406f806d13c502e65d18003000a034c5358a6513ea249c1e980b881a7000c234800501a60f2c4f689ef0b7631f2079c00508d21264069c24b120502e601281d68123085c31681af0d2901be5b2864880bb07bc08a850708e608342f0401b82222fdc18283ba8007006c45e80b9003601bc0018ad30de211dc01c8b19062d000e00280391632287c00289d9030a00e40018a1d084a284c04380bd00b9000e21380b50052001401c84611986000c302860715ca161c2b8805502d219c404880e106ca2bfc4ac40b9803602e4002890b143e08ec5d18a1c8173006c002890b004a00144ec822b143102560ae8ac1167901be00d806f1459006e00d80b880a3109c23083f318f20d84302860d15ca168c028405d84ae0ac200dc05d00de1c3c01c870d172207b400d8a4d012a2b5c5fb8185000a27cc53a807512ed02565c8870f03da29343868a63140a0cdc0218611166202544c3401b80362b5c14b408784c60db4191401b95aa037c38781ed037e1c340698185000a29944f684610b5e021c00d8a5f02420f84079835a81a71c341b48b310e1e07b4043c00514ca28f44b885af026101d6317858d0aca04c202ec06f010e050c0ac80d300ba2e8c00283550f5e18145b28b170c9a06fc0c880df0a1a0c84681811705d10176002802500ba29d403a8a6a80bb00141a4805d16be102408d87af0c0a2d9431f8a6e8237001453481d302350176002805d13e6364c0a3405d800a05046c9805c828300140a08a68825f0b6c2f7412b86e61772092c00b127d046e0cc8b16822f006466e82a906da0dac130826f093a363a08ac307172e141c17440eb80fa03ac12b85be80df01bc45e806f022a001408b830112b1045e59880c4822b001465d890a8007000c0038b5880df01bc05cc005119902a605c861a80df01bc05440f38c1a168c55c406f81e6045438781bf022e01bc19b8115024a03ca037c11516621c3c0f681bf00de03ca08accbb02360452092c6ad08c2109c12f816e822f0e4c109836080df00e403780df022e29240518972822f11841e984fd025903ce1d181170e1a2e441a480f2822f045c65d811b885604bc49d4117822a2e4453741159976248a06ec42b025d006e2158b811b82081c14f807700360372079c4850b8102a605482cf13a903161678184815332ec07980a9127e2cc4180898c8153045438786ad16622b540df80df018a0cdc180839512da303427a80a8818b03144bc41158cca249a059c337016503f61a5800081e732ec0028927172229d2065c0a3147d03161a88a40813303e43928098816710a409540a98c260b42051c1d106a1021602280b30296016a01ec0cb01461ab40ac80cb0146021423d845d08ee00f40548377005600640028a1907b232da054c085007a032c22e8005032e285a01ec08508f6028c0bb80cb000a021423b847b01461ab401e845d01e603141be80a881e7001407983d914cd03ce0028c7f047a27b2065c0a30d5a24bc51280a3010a11ec0bb8a81038a08e2062c17702160c942838523082e07d413f816305da04a4092825a81470314042847b07f211dc2828cdf0146284c08b89110056032c4b040a381e60314042847b07f211dc2828cdf022e028c002891712ce0bcc1a640a381e6) (ReplayFast.packedGroup 6 0x71c1cd8337005a158a032c28901e6057c1cd833704b100b610584630a4217242b28abf044e2b1420484ac80230044014803d005a0a0c0a181df018900b6012802d0126097a01dc58900f2085a016c14b005a059c01282b30076031c032842708c6077c3248b0f0b0213cc27585210aca2afc1058c09037a310c0b082ef054a10442f285d880cb08fc13a403b80760094032402d805a04dc13081e5020d00b6012802d058603ac324819501620d9c08185a4805b00b401dc20b03be19242c08521157e19042e48427004a118c58784f30af6089c0c98195012a1492016cbb30501004601480110302032a008c03d00220834058836702060b242d94011805200440168359004a024a016c1f5082e148c01d8365020600ac215820b038a195c2c0857d0aca16240db800d02b61392008c011026e0d64016809381620d9c081800f03c5004601e80111766046a008c1c5162e16042b285e300220502014c02901420ac405d8093055e0b0c59880a30349024e15880bb007a024c06d835904c22cc40588367004e109c0c8839b062d024e158815909ea0ee431b85bd01260a5c5988367020a0c12049c2b1077218d42c48631159607740494159854e2cc41b881a6817702ec0a5c23f042102ee05d826103a6041e12081e281770ac4083803d038a02ec141842709ea118c58540bb962e160429083b9048209d2014c02901760cfa098c5870b6e300c04640bb95a60ac401e80bb04b6052c0ed82f3162e15f42b885890a460d9465e40bb856200f405d814303b6031612082128177148c1b28025020e02c40e782c900d5024e1b38ac5001a0782014c2b1007a00a4106825f041203ac04982af1662069403e822d0175024e0ca81a90b0215f42d6858906ce024a014c2b102e20994158803d005208f412d814b02b22cc40ca8043018a0672014c2b1007a00a414b814316620dc40cc4029856200a41808b310262065c0c880430162065457785e28603036c0af819501620d9c5638b47060104c609880d50b71099608a80f3026e2cc41b881a082e30ac401e817106de096c0a58159032a178c2da826486df06a42c085650bc60d642bd815282e3073c01e8115026e046c083802500d216042be85650b122b140588170802307140128395176a2ea40088b9486db043c599435187de0d421aec35d05950d8612b878280271c3c35681bf00260ac21aec45d08da0c2a1adc45902d108e627784f50471019603281a686b300f40a1425d807a084a0fccb2109ea07e412e425385420ac209cc36701f20fa4057861905fe16cc09c83990afe059c2cf85bd04a604fc26683ac86ab0ff4342835387ba0fa41194351862a13b42f4434f8586084407582b1039a06920abc25706d100161f48157085231d4002814082af0fa4002816882730a0407a802b015e0fa42d986190b0215f42bf834f0aca16242cf81cb02ba1a9409c81570375083e057820e80432f64010434d8a9e0da2168c2b105a21f22054cbc104c612e46344089815202221a5cb8716fd0cfe56980ca865f02ec0cf43278c6e16f4044404188ba173c02041e1820a085a025c04b011d02e623180b8810b0b74042409383c2024a10bc027184d010610b8040812700ac04943238986084a18cc23f07a9003e62486130c2e003c678431789ea04141d586130c2e1584007c589001e0232095ccc106ce02c41e8812a860b36740cc430185e61cf415842fd89d234da064c02d0191044608882b108e2098c25984b91a2d011e05784708007000c02342f380060c9a00ac00300290076001801c85db000c67742e9800610e216fc0030d210b6e001869c85b3000c6cc42d1800635ea167c0031a090b360018832858f000c41742c380062a3a15bc00315150ac60018a42855f000c49942a7800624c2151c003137d0a5e0018890851f000c47c4289800623ca143c00312690a160018a888507000c46b4281800627f213fc00314b109d60018a8284df000c5484267800626f2130c003144d097e0018a2884b7000c510423d800624aa11dc00314f508e60018a7e8467000c53b422b800624b210dc0031371084e00188d28423000c542420d80062362104c00314f907be0018a9283c7000c51141d98006268a0ebc00312fd06d600189c0835f000c4db41a7800626020d2c003130506860018950833f000c4be419d800625ea0ccc0031131065e001896e8323000c4ad418d800623520c3c00315190616001887082f7000c52d4173800629520b7c003119105a600189ea82c7000c52b415f800624720acc00314a5054e0018a14829b000c52e414b800623420a4c00311b5051e00188a88287000c45c4141800627e209bc00313b504b60018a008237000c45841178006265a08ac00313ed03ce001890481d7000c4ff40db80062432069c0031375032e001892e818b02c407540a1800629e204cc003007a268a048c3f902a902261b380a080a30034352400586ce095c05780988007114c0028051018a024404480d301962b4c001803d030a0fcc1ae86050c1a2d942d1811517a6351448b40cb8006022402880c50196034c06d803d030a024401a83f316662e3404280f3087610fc1ef8a3e81e7000c04487cd076a0ec435486d90d720b0c51f40d3800600d421280ca80a329bc04480f301a6328400180c5007a061408b8409073a))) (q (q (ReplayFast.packedGroup 6 0x32a029c1c500c901060c6803b8076003c02980710082032c07d80d507a901c602b82ca808300746028b3315a603dc1d883b5018e015c23b830b00820fd41ab405380ae04dc0298c05034203ac687814080a7015c09b80f301f603540a0404d839e070c06d403b801e04d401d801d00ae01346028b3300620ed403880850566059c00e8609052a0aac1818696809b015c02682b302ce07ec1598167041d00ee09a803b00a500be0e4815d005e0acc09a82d10b0215f42bf85650b12167c0dd8dc303fa0a7c03c8121023a0362029c053028607540b382b3026a02bc05e811104ae07ec09d4053841a06640728053028607541244053826a00ea026c1cb03aa036a003c25701ee00bc0ea8195015a001c047816d0a2a00240294007815a16ac2d685150aea370c003804c81ab076c14640bf8afe167c1fa8d108157119c055409d885218e2030c0db038e0a9a02cc035053612ac19a8060803b003c00e805904da015c01e8279066600d4225805708f600f4263840101e2061a02cc527003a09f401a87cd00ae01b4291841300b2059404e869680b3015c5fe401d80ae016400e8527183601b200ec0350896015c02c801d06f609a401e80be80b3015c01e805908010266133827f04ea048c0d34059803a149c1348277006a015c01e804500da148c0d68d34803b00d402b803d00b202642938331003a11ec22582bf0f1e100402b803d0a4e0cc400e87a507121e7204cc16306f6061c02c8057007a026406982b100ae0c3c1654099806a1f3402b803d008a026407085230a0a101406a80e3165e2b9c19640e385620f541b987950f26038c2a5879b089e0ada071c7990aae0c1c3c580e3057a324c3ba40d58aaa154406a40e38f2e1bec1c6878c81c3015c036409980ae00f4022809901aa1c24255865a81332cbc6db832c80b3015c01e80590132061c2848cd502650266123805701960b2c02b82470f9a102401e82b701a6058c070828519ba148c1b480990a9d038609081df157e18c42fd820307a9037604c8019051d026607080190511016e02b80db0322026407180c680b3015c01e837b006a0cec3e680450d2e016402d8d2f0429035635a86bf06fe1ada063c0570322078c04c812302a501663848059018e1b1c368838d0d05031e06386cb070e1a02063c38106fe1a22062c00b02f502ee10d800b0421024e38a85290e2501a62338d0c8027109c009406583a60982009c45f16e9004601e820c801f0284008800f1722004c59885df0e1a0334158800500970b0c03d827e8027004400780650022003c5c880570bbe1ab438682b105be004c27a80690332069416382cd032e06840588367066e010c12b804a80d30e6c1b3817e80270a0c0d3827f0502010c0094065826a047a007c00f002101761478125054d003e0078051007614042ef4051855e01ec0af403b80ae083403d816e8067086c108862902e5003e02b800f00ca00cc093803b054e0abc14b822b049e057a01dc05100760b0c26182108077040c1b3802503ce01745b8857d025200ec6d7403380ae00cc14b828905d211fc115403380ae00cc028c323050500ce08182ed006609d40b9832f0b0a1474108403386ce31241e4861701aa065a007c0650642003c093810b0065003e065810300ae003c106821302de0d9c2158050801f003c10885a902f5003e176800f065e05cc2c7824c801f0094007406580ae0ac4032829702be04ac1154065839e09041ea400f86ce02c4007405d84ea037413f403380ba0552016c1cf039203ca008c011014100a60ed8c7280230044014802d03b20fa41b380f9015e00cc0328191021e2ccc05e83fd0dd9019603e8acf03c500ce0ec803301b5014619b8bf080670d9c01580f90696078a016c0110052024c032836d005a052c157402d80220314014809301a601940768463006a031c1f480490566071c1b380f9015e0d44028820b00d203cc01983ad189213ac016808f0b1a17243208227194634240cd8106805b082c231842704aa00b42d0813f061a02942e585d10cc60a941a381b90c8606ca019c61b0c2e00cc01640698416118c213802f0bc604c42dc8acb0b8a16243188227011e05ac2194051818a034c03280ed0056077c32385810afa15942c480511589019601480c50126034c1f4806516661c3c171847700820ff41ab830a80cb034c1f48065055e04240d24065818a024c06980bb006a03e40e38367015e019414480a305fe09540344065815e0d9c01a83e90736039c30c86170066019205dc3e9034e042415340938176024a076c139054d024e06280290546099c0a38463012603b44a382e5020903b61518147004e02c41b380ed001e086a049c28f047e086a032c09300c9041e231822905ea2dca034c069005a1602082c24b022d03160148319018a108c06540ff8a9e05a2062c0d3017702f405783548147153c0d04029859602ec01482b101460fa406282b1015e0a1418780ff07d207740fc859c818b0a9c15783270771028e13380a30c6e0d9c2de83a5043502ee16580290562034c1f4830f0176032c5c6803116662b4c04283fd0152055c3bb40bb81a602f40578ba3002a2fba051c2a30772099a014c029047e078a014c2b103b60b3c034857f0b3e034c1f48d448023028401480110d5a032a04ac4590455024e213828902be) (ReplayFast.packedGroup 6 0xafa00ac001002901860008b3e80bb00045fe4057800211ea028c00108ed012e00084788067000410a402f80020cc2016c001059500960008200804700040fd401f800206c200dc0010355000e1cd8002802f000400382d2801700040ff40058a56024a000c3d5002e0e7c00f800b001e00040028057031a008c075801b02d233040a285ef025a00642c984731682027c129402387aa005c02b818d02c601f419b8043025e330200fc1a30017002c1ea4017800a075a005c057031a007c0058023002e0e2a005c2850002074c011800b00fa015c0c680b10002001400c817b001e0e7c14280250e020bc42c0857d053e14842c4821701160d9412a803f02d20324158832102320efc17382fd0299002e011800b0509008e0028057031a065c00fccc10bde2d9400282850002015c0c6802500e1005e2ed8000802705f417d86af0e69002e1cf805701660632000c0130e1a00140eb800b0026005c01c8b1919060ac400f800500ae063456a870f01be06fc054800105da000e27a84290542094431d861d086e101c1d540018466045400186690001007e0028057031a069c13a82810476072407e40178e1a012c01980050bbe1c3c0f682b1069e01ec00b401b81d601ec0b440178716065c0e681688027057c02b818d045633042f7800505120e7c19b800b18160a9a005c0070195001600d80130036002c1588057000a003c22a8d63021a2e8c5d280230692007c222822f02020ad2002c057031a0094002800b005a005c17982b105b201ac2c0857f0a4216f402e8187010e00ba00bc01b005a11d4005805708aa358c6a78309174a005c1a4844b00c2061a00dc005001600b402b818701a6063406582b106260b6405f8c72800b002c158802d000e2cc438781e917d602a428883ff04f6006c11c878300060014069401b84de0a0411d84f106c1002e00d800b019a014200dc00b00272cc4065400b80c600b400781130026049c00d84750016023c043840107b607ac03982a28037004c093831d001d004e007811301ae0d8c0408079005a342c28d829f00c6015c0c6801b064211546c0820701820a4414c8cb108ea35bc12181bf0025006e01684011b56006a043c62705090176137823b165a09d2017c2390b15004e012805d066e010c0178087011a004c10e8140811b08740964087850210ac0ae8bcf0371004e28b845f00261d0c3eb863d078a189202ec17b029a05cc13f81690026190c694401f88aa08c411a8d4f003e005c093810d046e0544040805701820a440bc829d014e00b46b1851b1a060b6405b402f858603ac16d821c8037177c0168057031a1004019801b005e18cc02e400b805a06d400581ee80c3102c03087c10a5e1ef2030c52b0a761efa005c00b04dd011e1a981af07a2086a016c00f011a021c02b818d017a024404c847300c200b41d88cf50c1200cc158804706b502665f580570122021c0c6805d011e18cc017c0c5009500b6046800708e6337403082b1005a14141de80df19ba02342398061000e032c1588057012202bc043818d004a0bac2be8571030600cc0b4802f085605ea048c08701a501ce02b818d016a017405e8072811f02ec13a408d810e015c0c685df006602d41ee848a810f049c195800f021a024200dcc4d00350216343867d044a19ca03ac02101a501ce07a86ec80c30aec1fb405380a60182038c01916e1016e0a48021007a06d202cc02b01dd00f602b803c80830d0c12e403b809202f2003c00f0076001c602807308760bda003c00f04e20194159800f010e02141b28ad7172201c40208049017a016c02c8075000d01c60078ad700ca0a8c08b89471b7e086a01dc00f15ae019403880490076034a038c0650566003c038808d03ee021c042836515ae2e4405e80d30082016c02c808f000f001c12f408f801e01c4042808d03ee019456b80bd0566021c1b2805b00b201d603a8040811b003c0428ad5076a1112042c039003a2fb2038cbeb001d019601c8cd30561016e01081a1015a095c00381c90dde07c40c84059804216440a0402180ca03d4010806500e206341a280af00ae15fc2cf8c6700d9008603280f500b6003c02082b11b560f3c0c6807100ca00741b280af005600840e2806b042215f40bd85fd18a100860c2818d00820ac402d800f1b561434038801d06d600d40108ceb00ca011409a840100b20ce420b849d08620aa4273854d05cd01660208059056101c6038818c80b7063402b806500c600741b2813501ba016c0c8807d015e00ac0468585156a2fe40f1405b831a04d4032806301ba02bc02d818d010a0194057801d026a018c06e8365175a00ac0eb836917ae2f2c1944085831a019400e800f026a018c06e804105620ce4042808f02f603a407f408f80820ac402c81a50246084202cc0e9069900860c6801d00420ce4032818d01be0104158800f0226016400e8365015e00ac042808f17ae14542bf8ba6811f044c06f81a501d2028a042c0af00b700ac00e836500ae014c03585810afa15942c48bd7011a2ca40d2405980c6016a010c18d15e6063400e806501be0104158800f02260ec40428063008a04d401a8bad0826016402d835f0dfa34bc015801d06ca01140e280af00d615f40b2858900410216579805700a6102409a82cb013217e404e4065831a0104158800f048e)) (q (ReplayFast.packedGroup 5 0x81200bc02d050e08ac15780ab01e5003600b8001000a00b415980650a1a32bc22081f50e0e1024253800d00b5005e0008119000a143428d8b97098e0b9c0fa844104d22b6a006c28703de04b4316802b007d0016000817701a60014000802d004201ec05a803b001a1a1c0fa82230ce90036016802100f602d401d80850d0e087c33b80330316006a002c001064a034c000832505660194010831b0a4e00b4286842d074602d401d868b0d0e11f432f86590c8a198c0068dab01ba19bc16e867504320884002400d8aa61534344868d05160be4002c67300c219da000c42d07460004002813500420034293801f016a00ec34586870046154c2a686890d1a127c26c84f70cbe1964322866309760be433986770526005a011c135004200ec05a802d000e0ac460d868506ca0f7411580f5059200a200fc005005a0ac4187807a801b001409a802d05620c3c017807a800b0ac4003800d0002007c5d680731782034c065836907f2040412b81870e0e0b041d88004803f007c00680230562000420b83391782034c002c02d07f2061c031831106d2095c3be87790f0a1e1c018814f071a0012018c77900fe1e22011c01f0e0e0fe4069401f80021102006c001005a001c15880d3056e032c66f805903ad00060008505030e019c1ea40018a0a061c28185050a3e0ecc1d7850b000e0ac4000852304c6008c00682ad00c60ae2006c02d05620c4400681010e35005e0c5801e801b0ac40168311055e01a4115400980622c62001c0090006005c06940038012000c56b80d28007003402a8009000606bc02380890115000e0068b310d5a0ac401b80df01420154001819f07a20222006c009005a099c3568b3115ae0ac40d3823b00fa03441614009850a008405a8081004200b40298009010e0ada004c2b70042063c01c802d08c600245b0856f0aea161c2db85c90e7e34fc006815b056207cc64a817901be04f2004c02d00122b1456585c31a7e022e64b82b0810300840298081011600b412282b68117008401680eb010f118c1058027044e17142e385b70ae22da439f4081804218b4016407b804204d401d8b5080a71c0c029407982ea002a024c021051d00ce13582690065007e024801e8037012400d405f80be063201ac035031900c6018818c808b01140c6406b8bc602e200ac0490029000e0e88002807f0704244400589d2001200ec01d007d00f601e809680bf011402f40558bf200b200ac02700d615f42b882c500aa0d94291801480df01e4142404d80de15ba000c0010099014e000805280db0004036407980020d72008c001002101ce000818880e3000418540638002) (q (ReplayFast.packedGroup 4 0x9415982e305ba0b5c170868b0cfa19ec33c84a509ba02942b4866109f613fc293846d00961a1a005c0010015002600280d3000e0014001803b016219bc07a80ca80070004001400595ae00b40038001004e02c4002800900861164027804d04e90026003800104fe05ec32485810a4219042b2806a800f00d4000805100ea001c1a0835f000201bc03885270082011400880090f6a0c2403b40098a2e1f5c1b98162800f001c03a800100de0ce400e848301360dd4028806d0012149c22540098a4e0104008851f0a2e1f9c3eb837f0f95001e03a800100de002419e805f000e01e40298756800f0144000c013000e032c01680010162034c07a800c8003004c00380cb005a000402b850507f2337c0588019001b003400a4013800201d4020801100ae00f401681770562033c0eb400d800e07140654005812a057a000c005030e00041598065000a0034009802d038a005c1518021062a03d405682eb0afe167c09f83e30421005e016800105660194002800d00260714233801b002e008200dc00d01a5005e016820b04961a8434f803300ba07d40618273022d004e0168287055e0a3c0248467041602b4350868700660174061400d800a00041598065001a020c00b400d800a061c002800d1a86000408c850d063e135c0098caf05aa) (ReplayFast.packedGroup 1 0x1e00140038001007602c400180530ce9000e0038003000a02c4000803b005a0e8c004800b02ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18535 : (runProg 6 (evenMask 217) (s18535,get4 s18535 0) p18535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6015 u52 52) u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u85 85),(R Z7545 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R (R (R Z2486 u104 104) u108 108) u111 111),Z3670⟩,⟨⟨(R u65 Z443 65),(R (R Z6682 u111 111) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),(R (R (R (R Z7808 u52 52) u104 104) u111 111) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2930 121),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u10 Z688 10),Z6948,(R u10 Z688 10),(R u10 Z688 10)⟩,(R u91 Z1586 91),Z3184,(R Z5018 u36 36)⟩,⟨⟨Z934,(R Z7374 u104 104),Z934,Z934⟩,(R u44 Z2227 44),Z3378,Z5628⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6087 u52 52) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1214,(R Z7661 u104 104),Z1214,Z1214⟩,(R Z2618 u52 52),Z3752⟩,⟨⟨(R u91 Z555 91),(R Z6777 u119 119),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),(R (R (R Z7843 u52 52) u111 111) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u57 Z2950 57),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7004 u99 99) u111 111),Z724,Z724⟩,Z1646,(R Z3260 u111 111),(R Z5117 u36 36)⟩,⟨⟨Z1021,(R Z7425 u99 99),Z1021,Z1021⟩,(R u37 Z2294 37),Z3473,Z5736⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6319 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1252 u72 72),(R (R Z7703 u99 99) u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2800 u102 102) u117 117),Z3824⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6833,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1512,(R u57 (R u27 Z3015 27) 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z7033 u52 52) u116 116),Z804,Z804⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3279,Z5218⟩,⟨⟨(R u21 Z1096 21),(R Z7467 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2388,Z3539,(R Z5788 u36 36)⟩⟩,⟨⟨⟨Z191,Z6511,Z191,Z191⟩,⟨(R Z1357 u74 74),(R (R (R Z7783 u52 52) u99 99) u116 116),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2862,Z3879⟩,⟨⟨(R u10 Z672 10),Z6871,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1543,(R u121 Z3132 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7339 u52 52) u116 116),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u121 Z2100 121),Z3323,Z5493⟩,⟨⟨Z1112,Z7509,Z1112,Z1112⟩,Z2444,Z3602,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6022 u119 119),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1150 21),(R (R (R Z7557 u52 52) u111 111) u116 116),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2541,Z3692⟩,⟨⟨(R u10 Z478 10),(R (R (R Z6696 u52 52) u116 116) u119 119),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1399 27),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2934 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z699,(R (R Z6955 u52 52) u116 116),Z699,Z699⟩,(R u91 Z1597 91),Z3200,Z5029⟩,⟨⟨(R u27 Z954 27),(R Z7386 u119 119),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2235 44),Z3415,Z5649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1225 u8 8),(R (R Z7665 u104 104) u119 119),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u37 (R u21 Z2710 21) 37),Z3757⟩,⟨⟨(R u10 Z567 10),(R Z6785 u104 104),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1483,(R (R Z7850 u52 52) u116 116),Z1483,Z1483⟩,(R u121 Z2973 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z753,(R Z7008 u99 99),Z753,Z753⟩,Z1651,Z3265,Z5134⟩,⟨⟨Z1032,(R (R Z7440 u52 52) u116 116),Z1032,Z1032⟩,(R Z2353 u38 38),Z3491,Z5749⟩⟩,⟨⟨⟨Z141,Z6354,Z141,Z141⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7723 u52 52) u111 111) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2805 u102 102),Z3837⟩,⟨⟨Z637,(R (R Z6848 u99 99) u104 104),Z637,Z637⟩,Z1516,(R u121 (R u91 Z3041 91) 121),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z813,Z7304,Z813,Z813⟩,(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),Z3284,Z5439⟩,⟨⟨(R u21 Z1100 21),Z7478,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2403 u39 39),Z3550,Z5799⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z6588 u52 52) u99 99) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z7788 u99 99) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2869,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R u10 Z676 10),(R (R Z6878 u52 52) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1550,Z3158,Z4906⟩,⟨⟨Z894,Z7347,Z894,Z894⟩,(R u44 (R u10 Z2133 10) 44),Z3339,Z5506⟩,⟨⟨Z1133,(R Z7520 u119 119),Z1133,Z1133⟩,(R u44 Z2448 44),Z3616,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6054,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1180 71),(R Z7564 u119 119),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R (R Z2565 u34 34) u52 52),Z3729⟩,⟨⟨(R u10 Z483 10),(R Z6723 u104 104),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1423 91),(R Z7816 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2939 121),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z706,(R (R Z6978 u52 52) u116 116),Z706,Z706⟩,Z1621,Z3208,Z5041⟩,⟨⟨Z992,(R (R (R Z7393 u52 52) u116 116) u119 119),Z992,Z992⟩,(R u44 (R Z2245 u36 36) 44),Z3441,Z5725⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6262 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1231,(R Z7676 u119 119),Z1231,Z1231⟩,(R Z2774 u38 38),Z3810⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z6798 u104 104),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R Z1499 u85 85),(R u121 Z2978 121),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u71 Z764 71),(R Z7013 u104 104),(R u71 Z764 71),(R u71 Z764 71)⟩,Z1656,Z3270,Z5168⟩,⟨⟨(R Z1040 u116 116),(R (R Z7456 u99 99) u111 111),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2368,Z3508,(R Z5764 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6378,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7729 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2813,Z3860⟩,⟨⟨(R Z643 u5 5),(R Z6857 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1521,(R Z3100 u116 116),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R Z7312 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3307,Z5461⟩,⟨⟨(R u21 Z1104 21),(R Z7482 u111 111),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u44 Z2436 44),Z3572,Z5824⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z6616 u52 52) u104 104) u116 116),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1383 91),(R (R (R (R Z7792 u52 52) u99 99) u116 116) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2879,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z680,(R Z6923 u99 99),Z680,Z680⟩,(R u27 Z1558 27),Z3174,(R Z4956 u36 36)⟩,⟨⟨Z908,(R Z7364 u99 99),Z908,Z908⟩,Z2170,Z3353,Z5594⟩,⟨⟨Z1137,(R (R (R Z7535 u52 52) u99 99) u116 116),Z1137,Z1137⟩,(R u44 Z2452 44),Z3645,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6067 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1205,(R (R Z7655 u99 99) u111 111),Z1205,Z1205⟩,(R u98 Z2587 98),Z3746⟩,⟨⟨(R u91 Z544 91),(R Z6771 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z7836 u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2943 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z713,(R (R Z6988 u52 52) u116 116),Z713,Z713⟩,Z1635,Z3231,Z5089⟩,⟨⟨(R Z1011 u52 52),Z7405,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u37 Z2284 37),Z3447,Z5730⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6294,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1238,(R (R (R Z7683 u52 52) u116 116) u119 119),Z1238,Z1238⟩,(R Z2779 u38 38),Z3816⟩,⟨⟨Z608,(R Z6821 u104 104),Z608,Z608⟩,Z1505,(R u121 Z2982 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z7025 u119 119),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u98 Z1752 98),Z3274,Z5189⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7463 u104 104) u111 111),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R Z2377 u102 102) u109 109),Z3521,(R Z5784 u36 36)⟩⟩,⟨⟨⟨Z187,Z6450,Z187,Z187⟩,⟨Z1329,(R (R Z7773 u99 99) u104 104),Z1329,Z1329⟩,(R Z2829 u39 39),Z3873⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6861 u104 104) u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1535,(R u57 Z3106 57),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R Z7334 u99 99),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3316,Z5477⟩,⟨⟨Z1108,(R Z7503 u99 99),Z1108,Z1108⟩,(R u44 Z2440 44),Z3593,Z5847⟩⟩,⟨⟨⟨Z406,(R (R Z6660 u52 52) u116 116),Z406,Z406⟩,⟨(R u91 Z1388 91),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2909 u104 104) u119 119),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u10 Z684 10),(R Z6938 u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u27 Z1571 27),Z3180,Z4989⟩,⟨⟨Z930,(R (R Z7368 u99 99) u119 119),Z930,Z930⟩,(R (R Z2220 u99 99) u108 108),Z3372,Z5604⟩,⟨⟨Z1141,(R (R Z7541 u104 104) u111 111),Z1141,Z1141⟩,Z2477,Z3663,(R Z5998 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6016 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1146 u85 85),(R (R Z7553 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u57 Z2490 57),Z3689⟩,⟨⟨(R Z455 u74 74),(R (R Z6690 u52 52) u116 116),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1393 91),(R (R Z7809 u104 104) u111 111),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2931 121),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R u10 Z689 10),(R Z6950 u99 99),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u91 Z1590 91),Z3192,Z5021⟩,⟨⟨Z935,(R (R Z7375 u104 104) u119 119),Z935,Z935⟩,(R u44 Z2229 44),Z3380,Z5636⟩⟩,⟨⟨⟨Z35,(R (R Z6088 u52 52) u116 116),Z35,Z35⟩,⟨Z1216,(R (R Z7662 u104 104) u111 111),Z1216,Z1216⟩,(R (R (R Z2641 u99 99) u116 116) u119 119),Z3753⟩,⟨⟨(R u91 Z557 91),Z6779,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1456 21),(R (R (R (R Z7844 u52 52) u111 111) u116 116) u119 119),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u57 Z2951 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z728,(R (R (R Z7005 u52 52) u99 99) u116 116),Z728,Z728⟩,Z1647,(R (R Z3262 u111 111) u119 119),Z5123⟩,⟨⟨Z1026,(R Z7426 u104 104),Z1026,Z1026⟩,Z2329,Z3475,Z5737⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6334 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1253 u72 72),(R (R (R Z7708 u52 52) u104 104) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R Z2802 u102 102) u117 117),Z3825⟩,⟨⟨(R Z616 u108 108),(R Z6834 u111 111),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1513,(R u121 (R u91 Z3029 91) 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z807,(R Z7034 u119 119),Z807,Z807⟩,(R (R Z1786 u36 36) u39 39),Z3281,Z5309⟩,⟨⟨(R u21 Z1097 21),(R Z7474 u111 111),(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2389,Z3545,Z5789⟩⟩,⟨⟨⟨Z247,(R (R Z6518 u52 52) u116 116),Z247,Z247⟩,⟨(R Z1358 u74 74),(R Z7784 u99 99),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2863,Z3880⟩,⟨⟨Z673,(R Z6872 u119 119),Z673,Z673⟩,Z1546,(R u121 Z3138 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7340,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u121 Z2106 121),Z3325,Z5503⟩,⟨⟨Z1113,(R Z7513 u99 99),Z1113,Z1113⟩,Z2445,Z3603,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6023 u119 119),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1152 21),(R (R Z7559 u111 111) u119 119),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2548,Z3694⟩,⟨⟨(R u10 Z480 10),(R (R Z6700 u52 52) u116 116),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1403 27),(R (R (R (R Z7813 u52 52) u104 104) u116 116) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2935 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z700,(R Z6973 u99 99),Z700,Z700⟩,(R u91 Z1598 91),Z3201,Z5032⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7388 u52 52) u111 111) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2236 44),Z3417,Z5655⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6250,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1227 u8 8),(R Z7673 u111 111),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨⟨Z570,(R (R Z6789 u52 52) u116 116),Z570,Z570⟩,⟨(R Z1494 u85 85),(R (R (R Z7851 u52 52) u116 116) u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2974 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u71 Z755 71),(R Z7010 u104 104),(R u71 Z755 71),(R u71 Z755 71)⟩,Z1652,Z3266,(R Z5138 u36 36)⟩,⟨⟨Z1036,Z7441,Z1036,Z1036⟩,(R Z2354 u38 38),Z3493,Z5750⟩⟩,⟨⟨⟨Z149,Z6358,Z149,Z149⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7725 u111 111) u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2807,Z3841⟩,⟨⟨(R Z639 u5 5),(R (R Z6851 u99 99) u111 111),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1517,Z3052,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z815,Z7308,Z815,Z815⟩,(R u37 Z1882 37),Z3296,Z5441⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z7479 u52 52) u111 111) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2404 u39 39),Z3563,Z5813⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6590 u99 99),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1380 91),(R (R (R Z7789 u99 99) u111 111) u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2873,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R u10 Z677 10),(R (R (R Z6879 u52 52) u116 116) u119 119),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1551,Z3166,Z4908⟩,⟨⟨Z898,(R (R Z7349 u52 52) u116 116),Z898,Z898⟩,(R u98 Z2148 98),Z3341,Z5507⟩,⟨⟨Z1134,(R (R Z7531 u99 99) u104 104),Z1134,Z1134⟩,Z2449,Z3620,Z5954⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z1182 71),(R (R Z7639 u52 52) u116 116),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u98 Z2573 98),Z3742⟩,⟨⟨(R u10 Z484 10),(R (R Z6727 u52 52) u116 116),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1425 91),(R (R Z7817 u104 104) u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2940 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z707,Z6979,Z707,Z707⟩,Z1622,Z3209,Z5051⟩,⟨⟨Z995,(R (R Z7394 u52 52) u116 116),Z995,Z995⟩,(R u44 (R Z2249 u36 36) 44),Z3443,Z5727⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6263 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1232,(R (R (R Z7678 u52 52) u111 111) u116 116),Z1232,Z1232⟩,(R Z2776 u38 38),Z3811⟩,⟨⟨Z582,Z6800,Z582,Z582⟩,Z1500,(R u121 Z2979 121),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z773 u111 111),(R (R Z7014 u104 104) u119 119),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1657,Z3271,Z5179⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z7457 u52 52) u99 99) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2371,Z3510,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6386 u52 52) u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7770 u99 99) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2815,Z3861⟩,⟨⟨Z645,(R (R Z6858 u104 104) u111 111),Z645,Z645⟩,Z1526,(R Z3101 u108 108),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7314,(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3309,Z5462⟩,⟨⟨(R u21 Z1105 21),(R (R Z7483 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2437,Z3574,Z5832⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z6618 u104 104),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1384 91),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2900,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z681,(R Z6924 u104 104),Z681,Z681⟩,(R u27 Z1559 27),Z3175,Z4959⟩,⟨⟨Z916,(R (R Z7365 u99 99) u111 111),Z916,Z916⟩,(R u44 Z2175 44),Z3355,Z5596⟩,⟨⟨Z1138,(R Z7536 u99 99),Z1138,Z1138⟩,(R u44 Z2453 44),Z3647,Z5982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6082 u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,(R (R (R Z7656 u52 52) u99 99) u116 116),Z1206,Z1206⟩,(R Z2589 u116 116),Z3747⟩,⟨⟨(R u91 Z548 91),Z6773,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R (R Z7837 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2944 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z717,(R Z6990 u119 119),Z717,Z717⟩,Z1636,Z3233,Z5091⟩,⟨⟨(R Z1013 u52 52),(R Z7406 u111 111),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u37 Z2285 37),Z3449,Z5731⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6314 u99 99),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1240,(R (R Z7684 u52 52) u116 116),Z1240,Z1240⟩,Z2792,Z3817⟩,⟨⟨(R Z612 u74 74),Z6823,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1506,(R u57 (R u27 Z3003 27) 57),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z800,(R (R (R Z7027 u52 52) u111 111) u116 116),Z800,Z800⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3275,Z5190⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R Z2379 u102 102) u109 109),Z3522,(R Z5785 u36 36)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6458 u99 99),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1344,(R (R (R Z7774 u99 99) u104 104) u119 119),Z1344,Z1344⟩,(R Z2830 u39 39),Z3874⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6862 u104 104),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1537,(R u57 Z3111 57),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z830,(R Z7335 u104 104),Z830,Z830⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3317,Z5484⟩,⟨⟨Z1109,(R Z7504 u104 104),Z1109,Z1109⟩,(R u44 Z2441 44),Z3596,Z5848⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z6673 u52 52) u111 111) u116 116),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1389 91),(R Z7805 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z685,(R (R Z6942 u52 52) u116 116),Z685,Z685⟩,(R u91 Z1580 91),Z3181,Z5004⟩,⟨⟨Z931,(R Z7371 u104 104),Z931,Z931⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3373,Z5606⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R (R Z2482 u104 104) u108 108) u111 111),Z3665,Z6006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6018,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1147,Z7554,Z1147,Z1147⟩,(R u121 Z2516 121),Z3690⟩,⟨⟨(R u10 Z471 10),(R (R Z6692 u52 52) u116 116),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1395 27),(R (R (R Z7810 u104 104) u111 111) u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2932 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u10 Z690 10),(R Z6951 u104 104),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u91 Z1591 91),Z3198,Z5022⟩,⟨⟨(R u27 Z941 27),(R (R Z7384 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2230 44),Z3412,Z5647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6094 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1219,(R (R (R Z7663 u52 52) u104 104) u116 116),Z1219,Z1219⟩,(R (R Z2646 u99 99) u119 119),Z3754⟩,⟨⟨(R u91 Z558 91),Z6781,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,(R (R Z7846 u111 111) u119 119),Z1470,Z1470⟩,(R u57 Z2953 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z751,(R Z7006 u99 99),Z751,Z751⟩,Z1648,(R (R Z3263 u111 111) u119 119),Z5124⟩,⟨⟨Z1027,(R (R Z7430 u52 52) u116 116),Z1027,Z1027⟩,(R Z2350 u38 38),Z3488,Z5747⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z6336 u52 52) u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7719 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2803 u102 102) u117 117),Z3833⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6835 u52 52) u116 116),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1514,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z809,(R Z7299 u104 104),Z809,Z809⟩,(R (R Z1787 u36 36) u39 39),Z3282,Z5390⟩,⟨⟨(R u21 Z1098 21),(R (R Z7475 u52 52) u116 116),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2395,Z3546,Z5792⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6522,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R (R Z7785 u99 99) u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2867,Z3881⟩,⟨⟨Z674,(R (R (R Z6874 u52 52) u111 111) u116 116),Z674,Z674⟩,Z1547,(R u121 Z3144 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R Z7341 u119 119),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2117,Z3326,Z5504⟩,⟨⟨Z1114,Z7516,Z1114,Z1114⟩,(R u44 Z2446 44),Z3613,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6038,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1163 21),(R (R Z7561 u52 52) u116 116),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2559,Z3696⟩,⟨⟨(R u10 Z481 10),Z6717,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1421 91),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2936 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z701,(R Z6974 u104 104),Z701,Z701⟩,Z1614,Z3204,Z5033⟩,⟨⟨Z985,(R (R Z7390 u111 111) u119 119),Z985,Z985⟩,(R u44 Z2239 44),Z3418,Z5717⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6258 u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,(R (R Z7674 u52 52) u116 116),Z1228,Z1228⟩,Z2753,Z3778⟩,⟨⟨(R u10 Z576 10),Z6790,(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1495 u85 85),(R u121 Z2975 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u71 Z758 71),(R (R Z7011 u104 104) u111 111),(R u71 Z758 71),(R u71 Z758 71)⟩,Z1653,Z3268,Z5144⟩,⟨⟨(R Z1037 u116 116),(R (R Z7453 u99 99) u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2355 u38 38),Z3495,Z5751⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6366 u99 99),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7727 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2808,Z3854⟩,⟨⟨(R Z640 u5 5),(R (R (R Z6852 u52 52) u99 99) u116 116),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1519,(R Z3074 u52 52),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z819,Z7309,Z819,Z819⟩,(R u37 Z1883 37),Z3300,Z5450⟩,⟨⟨(R u21 Z1102 21),(R Z7480 u111 111),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2407 u39 39),Z3564,Z5820⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6606 u104 104),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),(R (R Z7790 u99 99) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2874,Z4455⟩,⟨⟨(R u10 Z678 10),(R Z6881 u119 119),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1552,Z3172,Z4914⟩,⟨⟨Z904,(R Z7351 u119 119),Z904,Z904⟩,(R u98 Z2160 98),Z3351,Z5508⟩,⟨⟨Z1135,(R Z7533 u99 99),Z1135,Z1135⟩,Z2450,Z3642,Z5966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6065 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z7652 u99 99) u104 104),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u98 Z2584 98),Z3743⟩,⟨⟨(R u10 Z485 10),Z6765,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1426 91),(R (R (R Z7833 u52 52) u111 111) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2941 121),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z711,(R Z6980 u119 119),Z711,Z711⟩,Z1626,Z3210,Z5052⟩,⟨⟨Z1001,Z7400,Z1001,Z1001⟩,(R u37 Z2278 37),Z3445,Z5728⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z6280 u52 52) u116 116),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1234,(R (R Z7680 u111 111) u119 119),Z1234,Z1234⟩,(R Z2777 u38 38),Z3813⟩,⟨⟨(R u44 Z583 44),(R (R Z6802 u52 52) u116 116),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1501,(R u121 Z2980 121),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z777,(R Z7015 u104 104),Z777,Z777⟩,Z1658,Z3272,Z5187⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7459 u99 99) u119 119),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2374,Z3517,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6388 u52 52) u116 116),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1307,(R (R (R Z7771 u99 99) u104 104) u111 111),Z1307,Z1307⟩,Z2817,Z3866⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6859 u52 52) u104 104) u116 116),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1528,(R (R Z3102 u108 108) u116 116),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7316 u52 52) u116 116),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3310,Z5463⟩,⟨⟨Z1106,(R (R (R Z7484 u52 52) u116 116) u119 119),Z1106,Z1106⟩,Z2438,Z3575,Z5833⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),(R (R Z6657 u52 52) u116 116),(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨(R u91 Z1385 91),(R (R Z7794 u99 99) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u10 Z682 10),(R (R Z6928 u52 52) u116 116),(R u10 Z682 10),(R u10 Z682 10)⟩,(R u27 Z1560 27),Z3178,Z4962⟩,⟨⟨Z922,(R (R (R Z7366 u52 52) u99 99) u116 116),Z922,Z922⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3357,Z5600⟩,⟨⟨Z1139,(R (R Z7537 u99 99) u119 119),Z1139,Z1139⟩,(R u44 Z2454 44),Z3651,Z5986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6085 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1208,(R Z7657 u99 99),Z1208,Z1208⟩,Z2606,Z3749⟩,⟨⟨(R u91 Z550 91),(R (R Z6775 u52 52) u116 116),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R (R (R Z7838 u52 52) u116 116) u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2945 121),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z718 u74 74),(R (R Z7001 u99 99) u104 104),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1640,Z3234,Z5098⟩,⟨⟨(R Z1014 u52 52),(R (R Z7407 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u37 Z2287 37),Z3470,Z5734⟩⟩,⟨⟨⟨Z88,(R Z6317 u104 104),Z88,Z88⟩,⟨(R Z1248 u72 72),(R Z7699 u99 99),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2794,Z3820⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6825 u52 52) u116 116),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1507,(R u57 (R u27 Z3012 27) 57),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R (R Z7031 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3277,Z5191⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z7465 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R (R Z2380 u102 102) u109 109),Z3524,(R Z5786 u36 36)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6478 u52 52) u116 116),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1354 u74 74),(R (R Z7775 u99 99) u104 104),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2859,Z3875⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6869 u111 111),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1540,(R u57 Z3112 57),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7337,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3319,Z5490⟩,⟨⟨Z1110,Z7506,Z1110,Z1110⟩,(R u44 Z2442 44),Z3598,Z5849⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z6675 u52 52) u111 111) u116 116),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1390 91),(R (R Z7806 u104 104) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 Z2915 57),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z686,(R Z6944 u119 119),Z686,Z686⟩,(R u91 Z1584 91),Z3182,(R Z5013 u36 36)⟩,⟨⟨Z932,(R (R Z7372 u104 104) u111 111),Z932,Z932⟩,(R u44 Z2224 44),Z3375,Z5621⟩,⟨⟨(R Z1143 u85 85),(R Z7543 u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3666,(R (R Z6013 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6021 u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R Z7555 u119 119),Z1148,Z1148⟩,(R u121 Z2523 121),Z3691⟩,⟨⟨(R u10 Z475 10),(R (R (R Z6694 u52 52) u116 116) u119 119),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1398 27),(R (R Z7811 u104 104) u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2933 121),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z691,(R Z6954 u111 111),Z691,Z691⟩,(R u91 Z1592 91),Z3199,Z5026⟩,⟨⟨(R u27 Z945 27),Z7385,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2233 44),Z3413,Z5648⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6238,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1224 u8 8),(R Z7664 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨Z565,Z6782,Z565,Z565⟩,⟨Z1476,(R (R (R Z7849 u52 52) u116 116) u119 119),Z1476,Z1476⟩,(R u57 Z2955 57),(R (R Z4830 u8 8) u72 72)⟩,⟨⟨(R u71 Z752 71),(R (R Z7007 u99 99) u119 119),(R u71 Z752 71),(R u71 Z752 71)⟩,Z1649,Z3264,Z5125⟩,⟨⟨Z1029,(R Z7435 u99 99),Z1029,Z1029⟩,(R Z2351 u38 38),Z3489,Z5748⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6338,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7721 u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2804 u102 102) u117 117),Z3835⟩,⟨⟨Z618,(R Z6837 u119 119),Z618,Z618⟩,Z1515,(R u121 (R u91 Z3040 91) 121),(R (R Z4868 u8 8) u72 72)⟩,⟨⟨Z810,(R (R Z7303 u52 52) u116 116),Z810,Z810⟩,(R (R Z1788 u36 36) u39 39),Z3283,Z5432⟩,⟨⟨(R u21 Z1099 21),Z7476,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2401,Z3547,Z5793⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6582 u99 99) u111 111),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R (R (R Z7787 u52 52) u99 99) u111 111) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2868,(R (R Z3987 u8 8) u72 72)⟩,⟨⟨Z675,(R (R Z6876 u111 111) u119 119),Z675,Z675⟩,Z1549,(R (R Z3155 u109 109) u117 117),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z883,(R Z7344 u99 99),Z883,Z883⟩,(R u44 (R u10 Z2130 10) 44),Z3327,Z5505⟩,⟨⟨Z1132,(R (R Z7518 u52 52) u116 116),Z1132,Z1132⟩,(R u44 Z2447 44),Z3614,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6046,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1173 u7 7),(R (R (R Z7562 u52 52) u116 116) u119 119),(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R Z2563 u52 52),Z3727⟩,⟨⟨(R u10 Z482 10),(R Z6722 u99 99),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1422 91),(R (R Z7815 u104 104) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2937 121),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z705,(R Z6977 u111 111),Z705,Z705⟩,Z1620,Z3206,Z5039⟩,⟨⟨Z989,(R (R Z7392 u52 52) u116 116),Z989,Z989⟩,(R u44 Z2242 44),Z3420,Z5721⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z6261 u104 104),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1229,Z7675,Z1229,Z1229⟩,Z2771,Z3786⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z6791 u119 119),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R Z1498 u85 85),(R u121 Z2977 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u71 Z761 71),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u71 Z761 71),(R u71 Z761 71)⟩,Z1654,Z3269,(R Z5155 u36 36)⟩,⟨⟨(R Z1038 u116 116),(R Z7455 u99 99),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2367,Z3496,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6370 u104 104),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7728 u52 52) u116 116) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2811,Z3859⟩,⟨⟨(R Z642 u5 5),(R (R Z6854 u99 99) u119 119),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1520,(R (R Z3099 u108 108) u116 116),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z822,(R Z7311 u99 99),Z822,Z822⟩,(R u37 Z1885 37),Z3303,Z5460⟩,⟨⟨(R u21 Z1103 21),(R (R Z7481 u111 111) u119 119),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2435,Z3570,Z5822⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z6614 u52 52) u104 104) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1382 91),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2875,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z679,Z6920,Z679,Z679⟩,(R u27 Z1554 27),Z3173,Z4953⟩,⟨⟨Z906,(R (R Z7362 u99 99) u104 104),Z906,Z906⟩,(R (R Z2166 u74 74) u108 108),Z3352,Z5559⟩,⟨⟨Z1136,(R (R Z7534 u99 99) u111 111),Z1136,Z1136⟩,Z2451,Z3644,Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6066 u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,(R Z7654 u99 99),Z1201,Z1201⟩,(R u98 Z2586 98),Z3745⟩,⟨⟨(R u91 Z541 91),Z6768,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),(R (R Z7835 u111 111) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2942 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z712,(R Z6983 u99 99),Z712,Z712⟩,Z1631,Z3219,Z5084⟩,⟨⟨Z1003,(R Z7403 u104 104),Z1003,Z1003⟩,(R u37 Z2281 37),Z3446,Z5729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6286 u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1236,(R (R Z7682 u52 52) u116 116),Z1236,Z1236⟩,(R Z2778 u38 38),Z3814⟩,⟨⟨Z596,(R Z6804 u119 119),Z596,Z596⟩,Z1504,(R u121 Z2981 121),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z783,(R (R Z7023 u52 52) u116 116),Z783,Z783⟩,(R u37 (R u1 Z1672 1) 37),Z3273,Z5188⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z7462 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2376 u102 102) u109 109),Z3519,(R Z5783 u36 36)⟩⟩,⟨⟨⟨Z182,Z6390,Z182,Z182⟩,⟨(R u10 Z1324 10),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2824,Z3868⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6860 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1534,(R (R Z3103 u108 108) u116 116),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R Z7318 u119 119),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3312,(R Z5469 u36 36)⟩,⟨⟨Z1107,(R (R Z7485 u52 52) u116 116),Z1107,Z1107⟩,Z2439,Z3589,Z5834⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z6659 u52 52) u116 116),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z7803 u104 104) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u10 Z683 10),Z6932,(R u10 Z683 10),(R u10 Z683 10)⟩,(R u27 Z1564 27),Z3179,Z4987⟩,⟨⟨Z924,(R Z7367 u99 99),Z924,Z924⟩,(R (R Z2219 u108 108) u111 111),Z3359,Z5601⟩,⟨⟨Z1140,(R Z7540 u104 104),Z1140,Z1140⟩,Z2455,Z3661,(R Z5994 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6086 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R (R Z7658 u99 99) u119 119),Z1210,Z1210⟩,(R Z2616 u52 52),Z3750⟩,⟨⟨(R u91 Z554 91),Z6776,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R Z7840 u119 119),Z1447,Z1447⟩,(R u57 Z2947 57),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R Z720 u74 74),(R Z7003 u99 99),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1644,(R (R Z3258 u111 111) u119 119),Z5100⟩,⟨⟨Z1018,Z7408,Z1018,Z1018⟩,(R u37 Z2291 37),Z3472,Z5735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6318 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1251 u72 72),(R (R (R Z7701 u52 52) u99 99) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2797,Z3823⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z6827 u119 119),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1508,(R u57 (R u27 Z3014 27) 57),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7032 u52 52) u116 116) u119 119),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u98 (R Z1762 u97 97) 98),Z3278,Z5192⟩,⟨⟨Z1095,(R (R Z7466 u104 104) u119 119),Z1095,Z1095⟩,(R Z2381 u102 102),Z3525,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z6498 u99 99),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1356 u74 74),(R (R Z7782 u99 99) u111 111),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2861,Z3876⟩,⟨⟨Z671,(R (R Z6870 u52 52) u116 116),Z671,Z671⟩,Z1541,(R u57 Z3117 57),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7338 u111 111),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u121 Z2093 121),Z3321,Z5491⟩,⟨⟨Z1111,(R (R Z7508 u52 52) u116 116),Z1111,Z1111⟩,Z2443,Z3599,Z5850⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z6676 u52 52) u111 111) u116 116),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1391 91),(R Z7807 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2929 57),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z687,Z6947,Z687,Z687⟩,(R u91 Z1585 91),Z3183,(R Z5014 u36 36)⟩,⟨⟨Z933,(R (R (R Z7373 u52 52) u104 104) u116 116),Z933,Z933⟩,(R u44 Z2226 44),Z3376,Z5625⟩,⟨⟨(R Z1144 u85 85),(R (R Z7544 u104 104) u119 119),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R (R Z2485 u104 104) u111 111),Z3668,(R (R Z6014 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18535 ok18535)
