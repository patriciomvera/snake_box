import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428636256) (lf 57349) (lf 57349)) (node (lf 1859747) (lf 6493920521460625080328) (lf 1859747) (lf 1859747)) (lf 126457260597382) (lf 2040055)) (node (node (lf 122891) (lf 9150611967044938924060) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 792710503452672012) (lf 61026049777679) (lf 61026049777679)) (lf 16846135515) (lf 70926889525313)) (node (node (lf 18143619768329) (lf 8486511185782886891584) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 103364025614356) (lf 1564823) (lf 1564823)) (lf 15101304993) (lf 3211569)) (node (node (lf 121506840682637) (lf 1071955127135223822) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808193998979228) (lf 8191345257408394657840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 110621361578709332567834702) (lf 3506547))) (node (node (node (lf 1335443) (lf 6346436649659320827928) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 846751500763168776) (lf 15503515783) (lf 15503515783)) (lf 1917146) (lf 16980599003)) (node (node (lf 81605370723245044522893318) (lf 6862999535715749363752) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 122055186694156) (lf 131403384938639) (lf 131403384938639)) (lf 123709890978005) (lf 9482770506747171569856)) (node (node (lf 828750302635262088) (lf 9372081019704308629600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 103364428267546) (lf 16711622837) (lf 16711622837)) (lf 6912794663) (lf 3375425)) (node (node (lf 34636831121423) (lf 2023460) (lf 34636831121423) (lf 34636831121423)) (node (lf 1581121) (lf 140752253354076) (lf 1581121) (lf 1581121)) (lf 8657969263) (lf 92369177608216))) (node (node (node (lf 1006706695) (lf 8855464059666025971736) (lf 1006706695) (lf 1006706695)) (node (lf 101166882300040) (lf 8191246156226359771144) (lf 101166882300040) (lf 101166882300040)) (lf 14698586323) (lf 1153060609606975676)) (node (node (lf 1220629) (lf 8412616109902717845544) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880040) (lf 792711602964299790) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 69825498701855) (lf 3293453)) (node (node (lf 18143888236557) (lf 846775145363636232) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029082) (lf 9445624766435030515744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8121016361) (lf 3359063)) (node (node (lf 8191075032088930599054) (lf 14764925020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557105825) (lf 2007267) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 9150341751067296202780) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 666609713080860684) (lf 4094042157) (lf 4094042157)) (lf 1761367) (lf 9408965512754617893054)) (node (node (lf 7822230220957885309060) (lf 9298194933431208296488) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 5903651739295679725588) (lf 103916265447573) (lf 103916265447573)) (lf 1144037465621446814) (lf 3244315)) (node (node (lf 51131384569877) (lf 9395658764) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 1071965570347876388) (lf 106115557187757) (lf 106115557187757)) (lf 909419) (lf 3490145)) (node (node (lf 88521357631641) (lf 7305541231908302716936) (lf 88521357631641) (lf 88521357631641)) (lf 15302557896) (lf 7852564565) (lf 105565196386356)))) (node (node (node (node (lf 155655) (lf 131956697071716) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 8117233999950018412552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4899528713) (lf 13872528070710259515448)) (node (node (lf 1206988890263601156) (lf 9150666010240467468316) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328850567662002190) (lf 990868890009763852) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 14967070875) (lf 70926620958785)) (node (node (lf 10330428900450345598996) (lf 9150666030031676768320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023575) (lf 122055723565076) (lf 2023575) (lf 2023575)) (lf 15504023779) (lf 3375413)) (node (node (lf 121508719730837) (lf 98416625745946) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523358271) (lf 122058407919676) (lf 8523358271) (lf 8523358271)) (lf 140203907735787) (lf 3187075))) (node (node (node (lf 1409359877) (lf 8264898033328603856920) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 999873890375467016) (lf 26940786647049) (lf 26940786647049)) (lf 7449862223) (lf 17114816699)) (node (node (lf 11678113926) (lf 7896044225443127574568) (lf 11678113926) (lf 11678113926)) (node (lf 62126769446959) (lf 9445804899425009385484) (lf 62126769446959) (lf 62126769446959)) (lf 139103322218709) (lf 3195139)) (node (node (lf 85232590957989897410068490) (lf 9150666050922397696102) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 130852219371546) (lf 12416524441) (lf 12416524441)) (lf 1108016365720846534) (lf 3211591)) (node (node (lf 88521357615247) (lf 11811577904) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862567457) (lf 8781650099156684619868) (lf 70922862567457) (lf 70922862567457)) (lf 1056881) (lf 126454038577176))) (node (node (node (lf 1543626759) (lf 8264852999531353325596) (lf 1543626759) (lf 1543626759)) (node (lf 15772115119) (lf 122054918258696) (lf 15772115119) (lf 15772115119)) (lf 981902380739747986) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 9298059825442386935848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417827) (lf 7305703364793423233038) (lf 417827) (lf 417827)) (lf 105785658228184424664121374) (lf 3244303)) (node (node (lf 51129237069845) (lf 16577003528) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 140748226822176) (lf 35738222026781) (lf 35738222026781)) (lf 7584129065) (lf 3195229)) (node (node (lf 8191210140077751713934) (lf 15972810803) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 141300197695649) (lf 2023651) (lf 116559507521576))) (node (node (node (lf 79791760605869319544422404) (lf 9297933718055750565916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020201997) (lf 5903651734897633214476) (lf 3020201997) (lf 3020201997)) (lf 1108007568553951430) (lf 70927023841377)) (node (node (lf 10268893331) (lf 6862999537914772619308) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319574676) (lf 8117261028144852451348) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 53332690051105) (lf 3178785)) (node (node (lf 103914654638235) (lf 999897532962947084) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 17180917796) (lf 103916399599773) (lf 103916399599773)) (lf 1958123) (lf 3178861)) (node (node (lf 123705863938201) (lf 5460875831733246869512) (lf 123705863938201) (lf 123705863938201)) (lf 15302557828) (lf 16712114389) (lf 123158187999296)))) (node (node (node (node (lf 548883) (lf 138553901154406) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 6493947543058389352456) (lf 11342766243) (lf 11342766243)) (lf 1646729) (lf 136905708437688)) (node (node (lf 10470137988) (lf 9371954882630858309662) (lf 10470137988) (lf 10470137988)) (node (lf 97318524477583) (lf 7305703363693911605260) (lf 97318524477583) (lf 97318524477583)) (lf 1810525) (lf 141304358904001)) (node (node (lf 88520954912905) (lf 9150611991234194735176) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639465) (lf 87971265249306) (lf 3825639465) (lf 3825639465)) (lf 15504007331) (lf 3424567)) (node (node (lf 8117414157133615939732) (lf 16577151002) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575583) (lf 120959567364166) (lf 12953575583) (lf 12953575583)) (lf 140203773485231) (lf 3383707))) (node (node (node (lf 2483200005) (lf 9297915701458217795608) (lf 2483200005) (lf 2483200005)) (node (lf 3288670217) (lf 96766150443016) (lf 3288670217) (lf 3288670217)) (lf 16107962568) (lf 8658067549)) (node (node (lf 1812111379) (lf 9297996775047603634216) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678120) (lf 693632410356760590) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1135030266232520916) (lf 3178761)) (node (node (lf 120409073901723) (lf 9372081028500401651824) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 10737713184) (lf 1531963) (lf 1531963)) (lf 7584145509) (lf 3195211)) (node (node (lf 105014166282383) (lf 1112519961656279088) (lf 105014166282383) (lf 105014166282383)) (lf 96718788228421268288241696) (lf 17248952559) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 6346436651858344083484) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124076) (lf 9445723832432693313544) (lf 128655344124076) (lf 128655344124076)) (lf 14832804051) (lf 141304358887615)) (node (node (lf 86321931657363) (lf 9371954888128416448552) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466531) (lf 7305757407988951777294) (lf 1466531) (lf 1466531)) (lf 140202833862871) (lf 3178773)) (node (node (lf 18143888187405) (lf 1112519958971924488) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 11811553316) (lf 68723570860085) (lf 68723570860085)) (lf 8121098313) (lf 3342685)) (node (node (lf 53330676293663) (lf 17180917879) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595480224) (lf 2056371) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 8412616103305648078876) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 8117261023746805940236) (lf 12684992653) (lf 12684992653)) (lf 1794139) (lf 70927023808577)) (node (node (lf 10671546515) (lf 7084387488397454164012) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 8117288049742616723476) (lf 1564857) (lf 1564857)) (lf 1585337444088922144) (lf 3195173)) (node (node (lf 121506572230805) (lf 806229005224329230) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 108863462883376) (lf 106115557073053) (lf 106115557073053)) (lf 1639371844128374828) (lf 3309933)) (node (node (lf 8265006124671624773784) (lf 6936615357632695353352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 98530627489893313900199942) (lf 16980549813) (lf 139650862661696)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 8781343808202534502408) (lf 11745419427) (lf 11745419427)) (lf 876611) (lf 8389615675)) (node (node (lf 1171471) (lf 8855211866882985787432) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 108861046964236) (lf 11745419407) (lf 11745419407)) (lf 12839366271999406669852) (lf 141304224686273)) (node (node (lf 720660063086346376) (lf 9371981940512506298464) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120705081) (lf 10335059994) (lf 8120705081) (lf 8120705081)) (lf 16376439010) (lf 3522875)) (node (node (lf 1302559) (lf 98418102239268) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 8781641079862801956934) (lf 17114325179) (lf 17114325179)) (lf 1144046262788341934) (lf 16912449603))) (node (node (node (lf 10000375941) (lf 9297933715856727310360) (lf 10000375941) (lf 10000375941)) (node (lf 101166882300070) (lf 103363220307976) (lf 101166882300070) (lf 101166882300070)) (lf 16107962568) (lf 139105067049149)) (node (node (lf 10403094675) (lf 8265006128515753967656) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 84671925010446) (lf 132503030833321) (lf 132503030833321)) (lf 1135030266232471708) (lf 3178765)) (node (node (lf 981886983818403986) (lf 1112470480947937288) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845873339) (lf 8117360113933724549152) (lf 16845873339) (lf 16845873339)) (lf 8121098343) (lf 3342667)) (node (node (lf 122606218076303) (lf 13289021510) (lf 122606218076303) (lf 122606218076303)) (lf 141300197744817) (lf 140753663541424) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 7895963154052764991516) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 7305550241306580729868) (lf 33538393350181) (lf 33538393350181)) (lf 14832803989) (lf 9445881521099734106334)) (node (node (lf 6641530511650192507012) (lf 9298185926231953539112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 120955809267726) (lf 33538661720085) (lf 33538661720085)) (lf 140202699612319) (lf 3326229)) (node (node (lf 51129505521677) (lf 806232303625043980) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311925) (lf 891816085010481188) (lf 68723839311925) (lf 68723839311925)) (lf 13282196226605658701864) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 5682227753418909384712) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 680003) (lf 9224480056518695862450) (lf 139649252048936))) (node (node (node (lf 7379454317793297612932) (lf 9371909845535072895004) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189316623) (lf 87970325725196) (lf 26941189316623) (lf 26941189316623)) (lf 6241869851) (lf 70926889590897)) (node (node (lf 14429642887) (lf 9150611975841031946284) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 7305703368091958116372) (lf 1564851) (lf 1564851)) (lf 17248821471) (lf 3326245)) (node (node (lf 88521223348365) (lf 9529876494) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084401006900703232156) (lf 120958090969136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1957999) (lf 3260783)) (node (node (lf 1335331) (lf 8781289765007005958152) (lf 1335331) (lf 1335331)) (lf 118210990497927) (lf 991351) (lf 138551887888456))))) (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 6936642379230459625480) (lf 55528894341157) (lf 55528894341157)) (lf 1035945575462789254) (lf 2089207)) (node (node (lf 221195) (lf 8855473069064303984668) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 846753699786424332) (lf 61027123585039) (lf 61027123585039)) (lf 14832853147) (lf 70926889394241)) (node (node (lf 18143619751945) (lf 8855446067257749012544) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 108861583835156) (lf 2023615) (lf 2023615)) (lf 141302345474209) (lf 3244337)) (node (node (lf 121508719763613) (lf 846775146168942612) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592315) (lf 8781650074967428808752) (lf 4362592315) (lf 4362592315)) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 89070240841860) (lf 6641584554839210524696) (lf 89070240841860) (lf 89070240841860)) (node (lf 1384489) (lf 891787497707962376) (lf 1384489) (lf 1384489)) (lf 6375989319) (lf 16980598971)) (node (node (lf 96217938911367) (lf 8486313014205142695976) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 130851279847436) (lf 131404458745999) (lf 131404458745999)) (lf 139103053766869) (lf 9482770506746634698944)) (node (node (lf 85232590831888008332066826) (lf 8855473108646722584676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 108861986488346) (lf 12953526441) (lf 12953526441)) (lf 61029808365639) (lf 3408193)) (node (node (lf 52229017165839) (lf 130853897093156) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356162593) (lf 130856782774366) (lf 35738356162593) (lf 35738356162593)) (lf 7584210993) (lf 94568200896536))) (node (node (node (lf 1543577607) (lf 8855473066865280729112) (lf 1543577607) (lf 1543577607)) (node (lf 12550791341) (lf 8781541966586139164680) (lf 12550791341) (lf 12550791341)) (lf 14295916691) (lf 1153060609606779068)) (node (node (lf 29139004497941) (lf 8486403086197690269736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564863656) (lf 891790796242845710) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 69825364451415) (lf 3326221)) (node (node (lf 51129505521691) (lf 1112492471180820488) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 120957017227296) (lf 1548349) (lf 1548349)) (lf 6912811049) (lf 3408215)) (node (node (lf 8191210140627843104918) (lf 16577691740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728417) (lf 2007251) (lf 102265856147496))) (node (node (node (lf 9740061028098481635332) (lf 6641602571436743295004) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288702989) (lf 81373255860236) (lf 3288702989) (lf 3288702989)) (lf 52232641372183) (lf 2105473)) (node (node (lf 2080579607) (lf 9150666016837537234984) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460757) (lf 6493947549655459119124) (lf 134702859460757) (lf 134702859460757)) (lf 1144036915530088606) (lf 3277083)) (node (node (lf 51131384569869) (lf 12013633548) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 14764703780) (lf 106115557187741) (lf 106115557187741)) (lf 7449960547) (lf 3514795)) (node (node (lf 106113677910173) (lf 76974940848136) (lf 106113677910173) (lf 106113677910173)) (lf 14228717700) (lf 7852433461) (lf 138550545711156)))) (node (node (node (node (lf 286727) (lf 136354743648356) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 8191020976244990836744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1646791) (lf 141303956283577)) (node (node (lf 1206988891270258698) (lf 6346436652957855711262) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12819243183) (lf 1071933684510392332) (lf 12819243183) (lf 12819243183)) (lf 14698569883) (lf 70926084087873)) (node (node (lf 88520954929301) (lf 9298239982621621616704) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 130851816718356) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15772459235) (lf 3391797)) (node (node (lf 121508719730829) (lf 792718200235491354) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341883) (lf 130854501072956) (lf 8523341883) (lf 8523341883)) (lf 132507192090799) (lf 3219847))) (node (node (node (lf 2483101701) (lf 8412471985918548705304) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 1071931485487136776) (lf 3288670245) (lf 3288670245)) (lf 6375989263) (lf 16846250171)) (node (node (lf 11678236815) (lf 8264979106917989695528) (lf 11678236815) (lf 11678236815)) (node (lf 91882494649641645491191848) (lf 6493920524759159963662) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 123709890928797) (lf 3227907)) (node (node (lf 120407194837147) (lf 9372026979807314968678) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 140747824168986) (lf 16711622825) (lf 16711622825)) (lf 1108016365720846502) (lf 3227975)) (node (node (lf 105014166282395) (lf 12013928496) (lf 105014166282395) (lf 105014166282395)) (node (lf 35737953509409) (lf 9445804943405474496604) (lf 35737953509409) (lf 35737953509409)) (lf 925745) (lf 131951596797976))) (node (node (node (lf 4764852231) (lf 9150296715071022415900) (lf 4764852231) (lf 4764852231)) (node (lf 15772115107) (lf 130851011411976) (lf 15772115107) (lf 15772115107)) (lf 1744981) (lf 70927023726687)) (node (node (lf 83418980840616371656237074) (lf 8412679160297501147176) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417811) (lf 96766553096206) (lf 417811) (lf 417811)) (lf 123710025195735) (lf 3260687)) (node (node (lf 33537051025421) (lf 999897532694511624) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 9445804910420125663264) (lf 68723839311931) (lf 68723839311931)) (lf 8121000009) (lf 3244381)) (node (node (lf 1318945) (lf 15973376110) (lf 1318945) (lf 1318945)) (lf 141300197630113) (lf 2023603) (lf 117659019165736))) (node (node (node (lf 9740205152083657170950) (lf 6862999529118679597084) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4094009357) (lf 693631310845132812) (lf 4094009357) (lf 4094009357)) (lf 1108007568553951382) (lf 70927023841345)) (node (node (lf 10671562903) (lf 7084360466799689891884) (lf 10671562903) (lf 10671562903)) (node (lf 516119) (lf 6493974571253223391252) (lf 516119) (lf 516119)) (lf 70925010329633) (lf 3211553)) (node (node (lf 121506840682651) (lf 1071955127001006092) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021037) (lf 1071977664975962148) (lf 139100906021037) (lf 139100906021037)) (lf 1925347) (lf 3195245)) (node (node (lf 123708011454621) (lf 5682236760618164142088) (lf 123708011454621) (lf 123708011454621)) (lf 1630279) (lf 16712114357) (lf 131954281152576)))) (node (node (node (node (lf 548899) (lf 136355548954736) (lf 548899) (lf 548899)) (node (lf 11745435815) (lf 7305604282303086018568) (lf 11745435815) (lf 11745435815)) (lf 745551) (lf 140754200477880)) (node (node (lf 11543879812) (lf 6641602578033813061672) (lf 11543879812) (lf 11543879812)) (node (lf 105015240155279) (lf 96766418878476) (lf 105015240155279) (lf 105015240155279)) (lf 68725718605909) (lf 141304224751857)) (node (node (lf 101715631349909) (lf 8855473093253559795784) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 8117288053041151606810) (lf 3825639449) (lf 3825639449)) (lf 1053968771944571042) (lf 3522871)) (node (node (lf 8117414157133615939724) (lf 98417028399136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114341567) (lf 122059079008326) (lf 17114341567) (lf 17114341567)) (lf 1144046262788374758) (lf 3539327))) (node (node (node (lf 9463472261) (lf 9371702677753190219800) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 8117360100739585015816) (lf 97318121824393) (lf 97318121824393)) (lf 1835208) (lf 8658067517)) (node (node (lf 5570207763) (lf 9371783751342576058408) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333661736) (lf 6493947546356924235790) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1008927827197329564) (lf 3211529)) (node (node (lf 837756402579759250) (lf 806221308240166920) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751533025091634) (lf 1153009474127298592) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 8121016421) (lf 3244363)) (node (node (lf 122606352326799) (lf 891816092325429308) (lf 122606352326799) (lf 122606352326799)) (lf 106115691421873) (lf 141303419363505) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 6420223628153316507676) (lf 13355786375) (lf 13355786375)) (node (lf 128655344107682) (lf 8781650052977196253192) (lf 128655344107682) (lf 128655344107682)) (lf 121510330785941) (lf 141304358756543)) (node (node (lf 86321931657349) (lf 8486529186987256873000) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466515) (lf 103363622961166) (lf 1466515) (lf 1466515)) (lf 123710025162911) (lf 3195157)) (node (node (lf 33537319477269) (lf 806222408020246540) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 990888681219162148) (lf 33539064438813) (lf 33539064438813)) (lf 8121098281) (lf 3162463)) (node (node (lf 35736342732825) (lf 17181892736) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933327044768) (lf 1859795) (lf 131952670539816))) (node (node (node (lf 756688309476966532) (lf 8486403079600620503068) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511117) (lf 8781343810401557757964) (lf 103915728511117) (lf 103915728511117)) (lf 6376104027) (lf 70927023743073)) (node (node (lf 14429642899) (lf 8855301941074556616748) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 9445453623052120358932) (lf 1515687) (lf 1515687)) (lf 15101321437) (lf 3227941)) (node (node (lf 103914386186381) (lf 98415820439566) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 8117459201921619902512) (lf 139101174472861) (lf 139101174472861)) (lf 1639378441600843820) (lf 3342701)) (node (node (lf 1008911880453079196) (lf 7305550239107557474312) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 98531217785703672605851654) (lf 16443547861) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 139654889193596) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 7305631303900850290696) (lf 15503515811) (lf 15503515811)) (lf 876635) (lf 8523833403)) (node (node (lf 9961593097067773902854) (lf 9297933724652820332584) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819226767) (lf 8117459182130410602508) (lf 12819226767) (lf 12819226767)) (lf 12839492374438441861148) (lf 141303956250817)) (node (node (lf 828750302635278484) (lf 9150666047623862812768) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 7305703371390492999706) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 3309885)) (node (node (lf 18144022454287) (lf 135801497583652) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819226783) (lf 8781650087062056714310) (lf 12819226783) (lf 12819226783)) (lf 1144045712696983726) (lf 774711499381112872))) (node (node (node (lf 1155205) (lf 9150395792063801491480) (lf 1155205) (lf 1155205)) (node (lf 96768366002312) (lf 8117414143935113560072) (lf 96768366002312) (lf 96768366002312)) (lf 5839167571) (lf 141304224522429)) (node (node (lf 14161191059) (lf 8412580081105698816040) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544936) (lf 8781343811501069385742) (lf 864788446912544936) (lf 864788446912544936)) (lf 1826911) (lf 3195149)) (node (node (lf 981886983952621714) (lf 98415417786376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001394393243) (lf 103364830920736) (lf 138001394393243) (lf 138001394393243)) (lf 7584145481) (lf 3391829)) (node (node (lf 122606218043535) (lf 16577511494) (lf 122606218043535) (lf 122606218043535)) (lf 141300197744801) (lf 111830139851395718072385586) (lf 139648580960286))) (node (node (node (lf 13355901063) (lf 8412471988117571960860) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 78074720927756) (lf 26941055082509) (lf 26941055082509)) (lf 134705007206549) (lf 9445881521099734106302)) (node (node (lf 7822122132367603810436) (lf 9371972902526925963304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 122055320911886) (lf 64324987297813) (lf 64324987297813)) (lf 1144037465621479638) (lf 3375385)) (node (node (lf 51131384602653) (lf 98415686221836) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221912093) (lf 12616957988) (lf 35738221912093) (lf 35738221912093)) (lf 13282160192310947151912) (lf 3342687)) (node (node (lf 10625756967207516225564) (lf 630578717038575624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 15369674953) (lf 8121131061) (lf 116559775957036))) (node (node (node (lf 900812294652502150) (lf 9298167905236374257692) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637904994319) (lf 8117288045344570212364) (lf 34637904994319) (lf 34637904994319)) (lf 6376087579) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 9298239971626505338924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 96766955749396) (lf 1466535) (lf 1466535)) (lf 15101321377) (lf 3359023)) (node (node (lf 103914654638229) (lf 12013649934) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401697964) (lf 122057602613296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 61030076833839) (lf 3285391)) (node (node (lf 2617548835) (lf 9445372551661757775880) (lf 2617548835) (lf 2617548835)) (lf 127008023044231) (lf 1040503) (lf 126458199326806))))) (node (node (node (node (node (lf 286725) (lf 138553498501216) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 7305577260705321746440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 126458200121478) (lf 2023655)) (node (node (lf 1155085) (lf 9150620974244193681436) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899641358) (lf 891789696731217932) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14967070931) (lf 70926621089889)) (node (node (lf 31338296188949) (lf 9150593972437638709312) (lf 31338296188949) (lf 31338296188949)) (node (lf 1368215) (lf 8117459186528457113620) (lf 1368215) (lf 1368215)) (lf 17248821409) (lf 3309873)) (node (node (lf 103914386137229) (lf 12013699092) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 108864268189756) (lf 4362592303) (lf 4362592303)) (lf 110621361578709332567638062) (lf 3408249))) (node (node (node (lf 1089541) (lf 6862945483724127797272) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 9127100424) (lf 2751782949) (lf 2751782949)) (lf 7449731143) (lf 17114816747)) (node (node (lf 95668115988614) (lf 9297969753449839362088) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 140746884644876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 121510733455517) (lf 9482770504547611443392)) (node (node (lf 85232590957989897477251082) (lf 9150621013826612281444) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 120956614574106) (lf 12953526425) (lf 12953526425)) (lf 131407143526599) (lf 3547567)) (node (node (lf 52228882915343) (lf 140749501890596) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221944865) (lf 140752387571806) (lf 35738221944865) (lf 35738221944865)) (lf 8657969263) (lf 109961363914776))) (node (node (node (lf 2617319431) (lf 9298239960631389061144) (lf 2617319431) (lf 2617319431)) (node (lf 15772016813) (lf 9445624753240890982408) (lf 15772016813) (lf 15772016813)) (lf 14698602707) (lf 1139548161054572732)) (node (node (lf 46732801155093) (lf 8855337967672552390696) (lf 46732801155093) (lf 46732801155093)) (node (lf 434227) (lf 9529753614) (lf 434227) (lf 434227)) (lf 69825364418591) (lf 3162383)) (node (node (lf 15944730714125) (lf 1112497968739041288) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 122056528871456) (lf 35738222026805) (lf 35738222026805)) (lf 8121098341) (lf 3539287)) (node (node (lf 8191210140627843104910) (lf 14899634270) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115288670369) (lf 2007219) (lf 105564391079976))) (node (node (node (lf 9740205143286557491204) (lf 6862963500321660567580) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 8117234002149041668108) (lf 33538124849165) (lf 33538124849165)) (lf 12618104422856248672278) (lf 70927023841401)) (node (node (lf 2080563219) (lf 9298239969427482083368) (lf 2080563219) (lf 2080563219)) (node (lf 846777897163571348) (lf 7305604288900155785236) (lf 846777897163571348) (lf 846777897163571348)) (lf 1843297) (lf 3326235)) (node (node (lf 88521223397525) (lf 9396215820) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399665325) (lf 14898937892) (lf 103916399665325) (lf 103916399665325)) (lf 16040943843) (lf 3309929)) (node (node (lf 123705863954589) (lf 8781280757807751200776) (lf 123705863954589) (lf 123705863954589)) (lf 15302459524) (lf 16980582645) (lf 105565599039546)))) (node (node (node (node (lf 548871) (lf 131956831289446) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 8781316786604770230280) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 13490512009) (lf 140754200477940)) (node (node (lf 9887652997285959254020) (lf 8486313008707584557086) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702671) (lf 1152998479011020812) (lf 11879702671) (lf 11879702671)) (lf 16846119067) (lf 141304359002353)) (node (node (lf 84122774184073) (lf 9298276011418640646208) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 140747421515796) (lf 1515577) (lf 1515577)) (lf 15369789603) (lf 3506485)) (node (node (lf 6936696433977169445004) (lf 792718204798894106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8523341871) (lf 140750105870396) (lf 8523341871) (lf 8523341871)) (lf 132507192058031) (lf 3416479))) (node (node (node (lf 1409392645) (lf 8486258962213521129496) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 1152996279987765256) (lf 3825541157) (lf 3825541157)) (lf 7449731087) (lf 16846119099)) (node (node (lf 95668115988614) (lf 8412553059507934543912) (lf 95668115988614) (lf 95668115988614)) (node (lf 11216124826914795126824) (lf 7305577264003856629774) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 139103322218653) (lf 3318163)) (node (node (lf 102814874558611) (lf 9298276037806919712880) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 792721498568949792) (lf 16711622809) (lf 16711622809)) (lf 1108012517094375590) (lf 3293511)) (node (node (lf 122606352326811) (lf 11812134960) (lf 122606352326811) (lf 122606352326811)) (lf 70922862469153) (lf 8657969201) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 9297870667660967264284) (lf 9597689991) (lf 9597689991)) (node (lf 102266259734690) (lf 140746616209416) (lf 102266259734690) (lf 102266259734690)) (lf 64327672045589) (lf 115457138711704186634616894)) (node (node (lf 83418980840616371454885892) (lf 8412724196293774934056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 8191147080333092323342) (lf 1482931) (lf 1482931)) (lf 140202833862875) (lf 3293455)) (node (node (lf 51129237069837) (lf 1112511162878771208) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 846773490995822628) (lf 33539064504365) (lf 33539064504365)) (lf 8120999977) (lf 3277149)) (node (node (lf 35736342749209) (lf 15972884590) (lf 35736342749209) (lf 35736342749209)) (lf 7121298999747529801888) (lf 2056419) (lf 123156577386536))) (node (node (node (lf 9740205152083657170948) (lf 7084360458003596869660) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685025453) (lf 7305604284502109274124) (lf 12685025453) (lf 12685025453)) (lf 1108003719927611542) (lf 70927023808625)) (node (node (lf 10268893319) (lf 7822230229749414133804) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 7305631310497920057364) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313249) (lf 3277089)) (node (node (lf 86322065875085) (lf 1153019920293822476) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 1153042459476590628) (lf 139100906021021) (lf 139100906021021)) (lf 2056427) (lf 3244397)) (node (node (lf 864779649745649816) (lf 639585916293333000) (lf 864779649745649816) (lf 864779649745649816)) (lf 56630687899719) (lf 16980549861) (lf 136352327729216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139654083887216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 84671522357256) (lf 11342766215) (lf 11342766215)) (lf 876623) (lf 8523849851)) (node (node (lf 11544002701) (lf 7084324435803647606824) (lf 11544002701) (lf 11544002701)) (node (lf 131404458762415) (lf 8191147079233580695564) (lf 131404458762415) (lf 131404458762415)) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 101715094446217) (lf 9150620998433449492552) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 792718200034066458) (lf 8120639541) (lf 8120639541)) (lf 1876069) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 1112485875721568288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 130855172161606) (lf 12819325103) (lf 12819325103)) (lf 1080995317913796782) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 8191147077034557440008) (lf 101716705222793) (lf 101716705222793)) (lf 1966280) (lf 70926889361469)) (node (node (lf 1812127763) (lf 7822284270745919422504) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 6936669404126758780942) (lf 132503030849705) (lf 132503030849705)) (lf 1135030266232520860) (lf 3227913)) (node (node (lf 981871590655615122) (lf 1112466082901360648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 7305703374689027883040) (lf 12819341499) (lf 12819341499)) (lf 6913040457) (lf 3260747)) (node (node (lf 87421577519247) (lf 990895284127760444) (lf 87421577519247) (lf 87421577519247)) (lf 106115691421857) (lf 16175194289) (lf 109961766567966))) (node (node (node (lf 10134610055) (lf 7084306414808068325404) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124066) (lf 9445804897225986129928) (lf 128655344124066) (lf 128655344124066)) (lf 14295916693) (lf 140204578824415)) (node (node (lf 117108525703317) (lf 8855464068462118993960) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 108861181181966) (lf 1482805) (lf 1482805)) (lf 140202833862815) (lf 3227925)) (node (node (lf 51129505521685) (lf 806229005090111500) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738221977645) (lf 999895880608120868) (lf 35738221977645) (lf 35738221977645)) (lf 7583899689) (lf 3211615)) (node (node (lf 53330676293657) (lf 5239505895649074839560) (lf 53330676293657) (lf 53330676293657)) (lf 9445602263833815416992) (lf 1859763) (lf 136350717116456))) (node (node (node (lf 900803497552822404) (lf 9150485866255372320796) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103365905588364) (lf 6493974566855176880140) (lf 103365905588364) (lf 103365905588364)) (lf 6241869907) (lf 70927023743041)) (node (node (lf 10671546503) (lf 9298113870836938735660) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 891794094777729044) (lf 1515671) (lf 1515671)) (lf 141302345490653) (lf 3260709)) (node (node (lf 121506572230797) (lf 846775145766289422) (lf 121506572230797) (lf 121506572230797)) (node (lf 103915996946589) (lf 8191246178216592326704) (lf 103915996946589) (lf 103915996946589)) (lf 1639378441198141484) (lf 3162479)) (node (node (lf 1008911880453079192) (lf 78074452492296) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 98531217821735768159698950) (lf 16443547829) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 6346382606463792283672) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 87970057289736) (lf 11745419399) (lf 11745419399)) (lf 12175328519692063621130) (lf 17114833147)) (node (node (lf 9961593105863866925062) (lf 9371720700947792756776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040583343) (lf 9445624755439914237964) (lf 16040583343) (lf 16040583343)) (lf 12839492372788973043740) (lf 141303956119745)) (node (node (lf 828746454143238280) (lf 9298240000213807661152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 96767358402586) (lf 12416622761) (lf 12416622761)) (lf 7449927751) (lf 3326269)) (node (node (lf 52229017165851) (lf 103366105989156) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 122060555403356) (lf 17114325167) (lf 17114325167)) (lf 1974385) (lf 1035951066443415563))) (node (node (node (lf 1220741) (lf 8855301930079440338968) (lf 1220741) (lf 1220741)) (node (lf 101166412513416) (lf 108860778528776) (lf 101166412513416) (lf 101166412513416)) (lf 6107619411) (lf 139104664395965)) (node (node (lf 10403111059) (lf 9298023796645367906344) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 6493974567954688507918) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 69825498701911) (lf 3244301)) (node (node (lf 1286173) (lf 806241099449761800) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 108862389141536) (lf 12819325083) (lf 12819325083)) (lf 7584145449) (lf 3424597)) (node (node (lf 122608365592719) (lf 1071965574978715718) (lf 122608365592719) (lf 122608365592719)) (lf 106115557171377) (lf 2023669) (lf 94569274638376))) (node (node (node (lf 13356032135) (lf 8486258964412544385052) (lf 13356032135) (lf 13356032135)) (node (lf 3288703013) (lf 5682263784414951669772) (lf 3288703013) (lf 3288703013)) (lf 16443416725) (lf 9445881521099733975230)) (node (node (lf 7822230220957885309074) (lf 8855473075661373751336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 130851414065166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1008928926708973726) (lf 3162395)) (node (node (lf 33537050976269) (lf 806241099718197260) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 13288128548) (lf 33538661785629) (lf 33538661785629)) (lf 13282196226605658472488) (lf 3375457)) (node (node (lf 10625756967207516225560) (lf 6493884492663606050824) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 14295834757) (lf 8389566549) (lf 131952938975276))) (node (node (node (lf 900812294652502148) (lf 9371954881531346681884) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61027123601455) (lf 8781370831999322030092) (lf 61027123601455) (lf 61027123601455)) (lf 14967087323) (lf 70926889590849)) (node (node (lf 1253401) (lf 9372026947921477763116) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 8191147083631627206676) (lf 1466519) (lf 1466519)) (lf 141302345490593) (lf 3440943)) (node (node (lf 121506840682645) (lf 9530433550) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298023808194401697948) (lf 130853695766576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69826438324271) (lf 3309935)) (node (node (lf 6644080675) (lf 5903624711100845686792) (lf 6644080675) (lf 6644080675)) (lf 126458200129735) (lf 974951) (lf 138552827412566))))) (node (node (node (node (node (lf 548869) (lf 139653010145376) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608610) (lf 81372987424776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1646665) (lf 2023639)) (node (node (lf 1206980094170578948) (lf 9371981903129110954012) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328850567662002214) (lf 9395535884) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846151899) (lf 70926621089857)) (node (node (lf 31337759285257) (lf 9298167925027583557696) (lf 31337759285257) (lf 31337759285257)) (node (lf 2023591) (lf 120956211920916) (lf 2023591) (lf 2023591)) (lf 1153045214564941984) (lf 3326257)) (node (node (lf 121506572181645) (lf 9933086740) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 120958896275516) (lf 4362592287) (lf 4362592287)) (lf 132507192090855) (lf 3449251))) (node (node (node (lf 872488965) (lf 7895963151853741735960) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 990866690986508296) (lf 2751782921) (lf 2751782921)) (lf 5302181903) (lf 17114816731)) (node (node (lf 10604372102) (lf 7822257249148155150376) (lf 10604372102) (lf 10604372102)) (node (lf 1450033) (lf 8781641047976964751372) (lf 1450033) (lf 1450033)) (lf 139103053766813) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 9150666049822886068324) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 122056126218266) (lf 16711688377) (lf 16711688377)) (lf 131407143297191) (lf 3162439)) (node (node (lf 86441664369572614550765582) (lf 1112497971423395888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 70922862567473) (lf 140753461313646) (lf 70922862567473) (lf 70922862567473)) (lf 7584210993) (lf 123155503644696))) (node (node (node (lf 4764803079) (lf 7895918118056491204636) (lf 4764803079) (lf 4764803079)) (node (lf 15772115117) (lf 120955406614536) (lf 15772115117) (lf 15772115117)) (lf 14430134419) (lf 1153060609204125884)) (node (node (lf 83417800140907063963435012) (lf 9150485872852442087464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483379) (lf 990869989521391630) (lf 483379) (lf 483379)) (lf 105785658228184424664186958) (lf 3211535)) (node (node (lf 33537051025429) (lf 12013600776) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 130852622024736) (lf 35738222026797) (lf 35738222026797)) (lf 7584129097) (lf 3178845)) (node (node (lf 8191210140627843072142) (lf 16577708126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 141300197695665) (lf 2056439) (lf 109962437656616))) (node (node (node (lf 9740205152082650513412) (lf 7084324429206577840156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094009381) (lf 9445399575458545303564) (lf 4094009381) (lf 4094009381)) (lf 122609976631495) (lf 70927023841393)) (node (node (lf 5838725143) (lf 9372080988917983051816) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675520925874) (lf 84672327663636) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 70925010329693) (lf 3440927)) (node (node (lf 88521223397517) (lf 16577036300) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399665309) (lf 15972810788) (lf 103916399665309) (lf 103916399665309)) (lf 16846282987) (lf 3342697)) (node (node (lf 123705863954585) (lf 9445363544462503018504) (lf 123705863954585) (lf 123705863954585)) (lf 125358554284164) (lf 16712114405) (lf 138550948364346)))) (node (node (node (node (lf 286739) (lf 136354877866086) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9445399573259522048008) (lf 1368103) (lf 1368103)) (lf 13490512009) (lf 1153058410315284664)) (node (node (lf 95118293049477) (lf 8855446048566051340318) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 6936768482219049484300) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029675162) (lf 141304358969585)) (node (node (lf 88520954929289) (lf 8486529204579442917448) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 7305631313796454940698) (lf 4362543157) (lf 4362543157)) (lf 15772475619) (lf 3359031)) (node (node (lf 8117288054694580748428) (lf 846775146571595802) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575599) (lf 8781641074365243818044) (lf 12953575599) (lf 12953575599)) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 2483134469) (lf 8855193843688383250456) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 7305703361494888349704) (lf 2751766537) (lf 2751766537)) (lf 16175079625) (lf 2072701)) (node (node (lf 1204243) (lf 8486340035802906968104) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 81373390077966) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 139103053717661) (lf 3383707)) (node (node (lf 120409073885339) (lf 9372063014101892137072) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 846764694902702112) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1108016365720617126) (lf 3162443)) (node (node (lf 88521357582479) (lf 16577331248) (lf 88521357582479) (lf 88521357582479)) (lf 96716463925156082222497824) (lf 8657969201) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 9371657643955939688476) (lf 10134560903) (lf 10134560903)) (node (lf 128654538801314) (lf 8781641045777941495816) (lf 128654538801314) (lf 128654538801314)) (lf 1531287650685304852) (lf 141304358887647)) (node (node (lf 83418980840616371656237060) (lf 9298167911833444024360) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 8781442890692871716878) (lf 1532083) (lf 1532083)) (lf 123710025195679) (lf 3326223)) (node (node (lf 51131384569883) (lf 1071955126732570632) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 891809487940616228) (lf 33539064504349) (lf 33539064504349)) (lf 6778593321) (lf 3293533)) (node (node (lf 53328528793625) (lf 16577839214) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545776) (lf 2056403) (lf 125355600674856))) (node (node (node (lf 92919001325703) (lf 7084387479601361141788) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686285) (lf 84671790792716) (lf 11879686285) (lf 11879686285)) (lf 1108007568553853078) (lf 70927023808609)) (node (node (lf 14429659287) (lf 9297969755648862617644) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 87970862596116) (lf 1515699) (lf 1515699)) (lf 1585337444088922204) (lf 3178789)) (node (node (lf 103914386186389) (lf 666610818162524174) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138605) (lf 103365904662576) (lf 106115557138605) (lf 106115557138605)) (lf 1639378441600843876) (lf 3260781)) (node (node (lf 1008894837821505688) (lf 6493893499862860808200) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 98531217821735768226848834) (lf 16980549845) (lf 138551351017536)))) (node (node (node (node (lf 1106053) (lf 138555109113976) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 8117261021547782684680) (lf 15503532199) (lf 15503532199)) (lf 647179) (lf 8389615723)) (node (node (lf 94568470126724) (lf 8412490009113151242280) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403519221903) (lf 103363488743436) (lf 131403519221903) (lf 131403519221903)) (lf 12839492374438441861204) (lf 141304224686305)) (node (node (lf 101715631349897) (lf 9150666034429723279432) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 891797393312612378) (lf 4362543129) (lf 4362543129)) (lf 827429) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 12013797408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 140750776959046) (lf 12819325087) (lf 12819325087)) (lf 1144046262788374702) (lf 15033172035))) (node (node (node (lf 1122437) (lf 8264916047727113371672) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 8781442887394336833544) (lf 828759099802173576) (lf 828759099802173576)) (lf 1966304) (lf 8389369917)) (node (node (lf 10134659219) (lf 7896071247040891846696) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 7305604285601620901902) (lf 132504104607919) (lf 132504104607919)) (lf 1135028616763703452) (lf 3293449)) (node (node (lf 981886983952629915) (lf 806222407751811080) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107355) (lf 96767761055776) (lf 12685107355) (lf 12685107355)) (lf 6913040425) (lf 3293515)) (node (node (lf 105014032031887) (lf 1071960077420576828) (lf 105014032031887) (lf 105014032031887)) (lf 106115691323553) (lf 17248952497) (lf 126454441230366))) (node (node (node (lf 11208351879) (lf 7379454319987958022172) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 639588115316588556) (lf 1417261) (lf 1417261)) (lf 16443482325) (lf 140203773386943)) (node (node (lf 117110136348821) (lf 9150611973642008690728) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 8117459183229922230286) (lf 64325255864341) (lf 64325255864341)) (lf 122610245099679) (lf 3277077)) (node (node (lf 33537319477261) (lf 1112473779751305228) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977629) (lf 1071953475719790628) (lf 35738221977629) (lf 35738221977629)) (lf 8120770601) (lf 3277151)) (node (node (lf 10625612834976808796184) (lf 5460866824533992112136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 581699) (lf 1728691) (lf 138549740404776))) (node (node (node (lf 900812293645844612) (lf 8265105201110486532124) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 7305631306099873546252) (lf 1433647) (lf 1433647)) (lf 8255152219) (lf 70927023611969)) (node (node (lf 14429708439) (lf 8486529189186280128556) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 9932406804) (lf 2023609) (lf 2023609)) (lf 123710025212065) (lf 3309861)) (node (node (lf 121508719730843) (lf 891811142040076302) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 8781541988576371720240) (lf 139100905906333) (lf 139100905906333)) (lf 1639378441600794668) (lf 3211631)) (node (node (lf 1008911880453062808) (lf 8117206978352254140424) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 127008023060679) (lf 16443416757) (lf 136352864600136)))) (node (node (node (node (lf 1335431) (lf 8855139800492854706200) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 792708304429416456) (lf 15503581351) (lf 15503581351)) (lf 1925339) (lf 16980599019)) (node (node (lf 9961593105864873598986) (lf 9297942731852075089960) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040452239) (lf 120955675049996) (lf 16040452239) (lf 16040452239)) (lf 12839492374438441811996) (lf 9482770506747171700928)) (node (node (lf 828750302635278472) (lf 9298276029010826690656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8117360110635189665818) (lf 12416622745) (lf 12416622745)) (lf 7449927719) (lf 3350935)) (node (node (lf 18144022421519) (lf 1466404) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325151) (lf 130856648556636) (lf 17114325151) (lf 17114325151)) (lf 925807) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 8486529178191163850776) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 8117459179931387346952) (lf 828759099802173576) (lf 828759099802173576)) (lf 14430150867) (lf 1153060609606975708)) (node (node (lf 14161240211) (lf 9371810772940340330536) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 87970459942926) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 53332690001951) (lf 3260685)) (node (node (lf 18143888236565) (lf 1112485874110955528) (lf 18143888236565) (lf 18143888236565)) (node (lf 16845856923) (lf 8117459193125526880288) (lf 16845856923) (lf 16845856923)) (lf 8121016393) (lf 3490133)) (node (node (lf 7010483411371519295630) (lf 14765416540) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557171361) (lf 2056437) (lf 95668786282536))) (node (node (node (lf 7305658333200028598407) (lf 8855193845887406506012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 5903624713299868942348) (lf 33538393350157) (lf 33538393350157)) (lf 1098999269653364884) (lf 9445881518900173848766)) (node (node (lf 7822230218758660702340) (lf 9150620980841263448104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 140747018862606) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1144037465621479582) (lf 3195163)) (node (node (lf 51129237020685) (lf 846775145632071692) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899516968988) (lf 999907975236206628) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1925227) (lf 3440993)) (node (node (lf 10625756967207516209176) (lf 6936606350433440595976) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15369576581) (lf 8389566517) (lf 102266661453876))) (node (node (node (lf 106507) (lf 8855464061865049227292) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 9445453618654073847820) (lf 61026184060943) (lf 61026184060943)) (lf 14832853203) (lf 70926889525345)) (node (node (lf 13745439023113) (lf 7084387492795500675124) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564839) (lf 8781442893991406600212) (lf 1564839) (lf 1564839)) (lf 17248821469) (lf 3178801)) (node (node (lf 103914654638221) (lf 16577052686) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401632412) (lf 140749300564016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 69826438291503) (lf 3391859)) (node (node (lf 1368227) (lf 666607514057605128) (lf 1368227) (lf 1368227)) (lf 117661167575174) (lf 974935) (lf 126458870415456))))))
set_option maxRecDepth 524288 in
private def p21732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c07e819903dd161602785848dfb09bc04a458580a20c2a176c5610b090a1e17687110f0e1bf41434d0b83023426019809080fb05ac323407b80f6005c03e4d078ad20a3c1274d0589fe10da681c637093534060238c6c8543015c15080a899ff17b43224cfd8882123a67dc47f0bb133e663385748e270bb4392871299571a8c65586a48dbf1e2c36f4cb18ad632c23a4c1df0db71b6c3a44cf78d661aee3c586ba99a7009c6694cf5875a2e325d9c2cf176533ce23e84b299e300740534cef8c4e1972676c6370ae533ae013823101122fd4159429b85360c2a039c04d006a01ca674c60700aa11ba1a0c2cf072e0d02673c4f9189d33962e685670a5a166a3f4c7f10fd219bc3f64ce389da126a657ccaf01553386167834099bf0a7c2b4824e88db181c2364cdd8dda075a36ec6dd01921e243684cdb874a0aba66cc56d0bb1335e2b482508e0f1c7c3834cd5887e1762669c23117b91dfe3bf85ba99170a7c2b48c8a99a333142ec4ccf8a2a15c2666c0eb18ad31f60dc8c7c8da71acc036c78b0da501ae036800100d51c0e18083cc8d6b0acc35a87830e05332666484b09997115c2288cbc9993115c663c451197d324626d860701ee11b236ac7830da931de63b84dd014e10fc6484cc58ad61082661c56d0ad61762374c103082e075c36e87890dd1330614f8c92997f32f42104c398c0e30e265ec5670aca176265dc3a503b5322e12a801f01590c4623e8c8b0622137a65cc487196f159c2104bcf8a0210ca3b5cbcf0ed532d619882529967122409b4cb184020952657c58b084132b62d8864f0b2d32ae2f286449953059c0484ca791620d144524ca5864a0f32651c4e7093530f62828c4e882f105c2098c3c9943044403a4c9f803204e264ec41118b5326e225849c993313e421b4c97809a02a2361c71f0d851bb63bd86ec992b1e2c3a44c938ad2165a648c05508d9323e00b80a6991b15a42104c8b88fa193c27a84de991317bc3204c8782b6126a642c0b90c8d320e02680a699030cc463fc56904a931f605c8135891204d263dc181012131e6013808898ef181c30184e298eb181c30184da98e70bec2ea852a98e3060c0fb4c6f852e02a2636c02700cd1b9e19b81368dc7050462c80b11875069e3bd86e281cb049409380e50dce069a5fdc22b17f531ae631808898d318dc13581630ae62edc0454c678ee21d3a1ddc3bb07920c2a632c2d305a2008a631cbb70ae53186114820498bf009c1188bf898bb0a7c05447058eb21c1262dc03d08b20f8a62cc07f005a05440434c5780ee01d4194811a835f06bc0d8830a98ab00b40468bb70ae11dc63ac877098a7107c26e45898b121082628c0f308d50b7e301839905bd1976301865c989f16c421b4c4d830605ec22f46c58d8a1e243584b3994ea053459c47398e721072625c6bd00ce31263c186b49827180460946138c02184a623c78b0ed51c2e38582dc963f056458f4c4585ea0bc40df478f8f221e3a621c47b034a048a620c30107a530fe0f583d0987b02c40914c3b82462eec35c4c39887e11b261bc72b0f061b2261ac0c505b91c563c887149867085c29641c5838a0b72307c6010c1d30362f6863e97970e742ca473b8bda1902373c2ed181a1b9a16ec2c505b918763c6873a85d30b3417443118c3a19020e2c3110f0907060e08301038929a60a48a688db71e2c37541098db60422387c5090a591c2e39183118f1a1c2a16fc6290cb9089e18882c5045e089c5e582de8d5f1abc38782ec9863087c2c6852e95c305645704af1829a050457842e7859a0b9a617c61906670b1c19947418f221d02616c61d0cb51b5e3bd86d68c8f120c09a42e5859a0b92321c6470b7e190a615c60701de10fc2354c298c02179c6024c278bda1914612c5cd0a310cae300832a980317bc3224bc985da2f243904bd78c0230021eac60517ad04862df85cf08bd046609082f502310f461ea82f107a10cae19585e90c21308e194811f060a08f2497c909125a19ac4974c2182fa11642594c1f835a307605c81349837060460cc03b0121305e194823e82f305e41e3476581aa0f1e01c809087730f1c1dc830a8d5b1ab43b24c158072061c0484c13864e184a608c03b07c9303e17686fd181b1e1c3884c098c023022605c03b012530261958612980f193c27c8597083e136a120c2170a5d08ee11d82f304813016195861098070cb43094c01865a18425ffc21f0a1214aa5fec5e70c192fee017825b17f302245fbc2ad17eb1aec3c5870097bb10245ee4bf3851e16525f8c49b17df1afc3a6c77b0e992fb62f685d897d700ac117806697d308042ec46f78eb21bda5f3c04b17cb09fc04e46ef977e1bba5f1c48908412ed60178bb501112f8631b8574811301fc0444bdf80362f625eec04700cd0276040809c97b716d421a4bd984de024a5ebc511043614aa5eac28d01512f4e03b807517a30ca411c47278f121c9a5e7c78b0d652f362d1857097970bb43848bc98f221c3a5e3c10303b12f1600d83e49787012c04e4bc18d722efe3c486c4977b043c1854bbb8f121b725dcc6df0f161b1a5dbc7710eb21b025dac2090d7a1bce3c186f28ec31d8c3b040d388761192068c0d101a6008a5d9c3990c520d025d8cbb11252152446f4bb18a6214dc4714baf842e14aa5d6c0ef08d520ee18783171075) (ReplayFast.packedGroup 6 0x3076244816d1839382e0138e0982b2021a703c483027138166a586b0892f1d3424b4c1f82ca307a700c16b1c01380e0d980a69c0306b40f94dff88ae11442ec42c387960b0a6fec19b013537ee37c87728e5734442b0872a9bf31d0c2324df7808e35be0138d6e9beb009c6f9c571176e02226f8c4790e611e460d987909bdf00b40444d8f9b1e17626f6c2ad013e37ae5df86fe9bd314242004de78e0a0aca6f2c4f50969378e21581a3013d378624481c683a71db43b98c490de61c1c10482b30016074c0314d818d9e1ce268ec5691b011cbe68e872e8c47188c67041bb8376029a6efc01f049d372e2438dca9bbb1dc439747338096109c04d472b8e561cca6edc27f013d37660198bd897cb10b45f24dd78c6213b424f4761896a12cc2f7861f0bb118a60588dac873318a41cc865a8b771d842dd4dd5887e117a6e9c1a309d236a26e8c047005210246888d551b35373e3a6841c9b9b2ef46d186cf0ea1372e2b684209b93160c6e3c77d0d99371602084169b8700a40208d9b0d661ac436f8bbf082d333666680749b830c2c08a80729b7f03dc2374bcd8ac22f326dec04d17a936ee2f685189b7310a43544291814e0a44054429b85320a6a148c39b0521111e223846c977b13a45de4db782e202e409c4db588fa12c26d9c6b30d7631ca6d8c0bb08ce11226d7c0fd03b136b60ce847b024535be0a88d6f1b3534462128d109a9311e40cd8d49024536ae08a85849b53368c6d3c1d91b4b1bb4365478982e21e226d1c42b1b45105e0cd84170135368e0d1809a9b43012c213819b0282367e04d8bc1010d36761178bdc9b37040c0324d998ad22f8a6cbc4e7092d365636b86be9b27096c04445138402144a6c5cd8b1785364621581a5013d363e06c85f701b536360d98c8287df109428e83ee9b171b1c35d80889b13036406d85f705cd361e2fa82e89b0b02c40a2872481c303841024d838a9621826c0c29f04a935fe39887549afb174c235433f891a0cfc09c4d7b88561e326b5c42b1ad535e605d84489aef0fcc61b8bc281c30b5406ec0e100320372636c25b045231e467b8c6c9aeb122c2ec4d7399ee02226b8c25b1adb35b46694d47828a351a6b7ccf7010d35b667b8c789ad7069404d4d69806e354a6b3c6c70d76022a6b2c6b90119358e5e0808c9ac314242954d5f814e01541854d5d887e11aa699c42d1a65356e23c8126977b11cc24c4117822e2ef26acc6c3010d0e561ca8ce097d304bc245848d17d2094a6abc7290d76021a6aac7270d61354e206805300e9354632784da9a9f18b41a04d4d861603c407a80229a972efc04d4d49834e1b2c04d4d478162048a6a2c2230581350e31785749a8318c42d685769a7f007403a4d3d84de341a69dc1f918fd34e628b855a9a6f0f8c667c5f30a3132d6018820d019a145422583e88dc3333c1f246ab8c6216b42b94015816211e404086ab04ee027436386df002a34540fc8cb48d57093c12881f906621aac37081268db31b643b94d3584de302a699c04117c934c620f85928a8f151c2a480668e47059460e471787621c5c3914d2f851a02aa696c4550bb11e4e1e585b305811c6638c87929a57057c016808c9a5300f41f44d278836126a692c1650f11348e5e483b09a43003c1044d1f8c9e1a8a087c10f046534763be85829a3700dc029840d00ed345e5dd84791a2e048a68ccbbb08f2049c68bc0110d51345623c8d138162049a688c51d07e534362c18ce58efa1cb2645c3b71a1931ce013808698ab00f422c83e898a311ec39e4c438082026a61dc26318f12bc6085811306151e4614b80aa8f1b010404e478b80b23172056c05901591e2605c80da8f0f09fc5e14783834a1c943c0c009013508ce119823506151dfe02c80a68eeb010435c8bbf01391d8e1988c8a81cb020c07245c78b8e3392371c0830dc51ba609f86e88eb301fc62a473d805a30ea392c083188518260a28af088cb17fc23240d38bfe034a2fcc5f90c1119362fd864c87eb0f5c1fa4129810604a2093c083024d0496041812487df0f5c1f743f387ae0fca091c0830245027e040809e81430204050409b8102026a1f8c3d707e1021e03f8086811701fc045408d80fe023238cc7250e311c7e3c3873c8e3b1c7c38e46f98e3e1be2372c71f0dc91b6638f86d88d9f1c7c36747318f161cc200ac78b00291bc63c586f08e7f1d8c39f47538f1a1dfa38bc78d0e2d1bee3c886fa8e371d6438d46ab8f061aaa395c7830e551aa63c486a88d4f1e2435347378f121dd239ac7890ea516ee3c085ba883b1cd420e47338e661072398c73108391cbe39b841c8d531cbc20e40158d520052355c6ab00291a9e35380149787109c0408bc2986700dc1f2469b8d36304a618c605186530b62238c50980b180c6164c038c0a30c2387c6050e1d2ffe3008c0297fb18045fe4baf8c02301241dc60517fd090630282408cb3180c32c4319863220ea330c6030cc1196e301865a8c231804308460d8c02183232fc6030cbd14b6302852c8a5318142944bad8c0a2eba295c6050a5514be302852e8ef7181c5d644698c0e11a2235c60708d511be303846e8b97172c639477980b22f523abc7790ef61d5a61dc07f028a02c461d808c99f7120467d4d0f85160cf4658429185220c2a3bec7590ef934361e285848e23020435986c700ca)) (q (ReplayFast.packedGroup 6 0x4440b2810f19163a42785c28f1d090b1e16582c71ab52f2e5e585929e13103c5e74bad8a122eb2783c4f7096532160b88c849e0b10346194c61882230ca162c2c9058a3182781c5ab0ae1045e2418177096d043e08b8075021e01da08bc051009e045c119807a9e0309b419a828b04993bfe27484731c913bf63a886c31b8932862798436981300d46504be78096109c6048be69df709fc6c84c578066014c2078c568e2301043884ef98082368a314c13f0c513bde20584349deb17a43064ef380160822778c451094232fa777c02719a63bb667b8e709dd70f5c23984230d51159e2ca8599073e159c26a865c9dd310243954ee78a2a0f8260fc489183d3b9608c87a09dc711cc24e4d4f806e10341f141318262353a770c42b01353b7e21f84689dbb01346418037082210cc76dc1e700e936e62398db89db310246884ed78ac2167c2b84ed58b6a104421a4da9834636a22e3c5c719c11c9605887249da702e40994ed18a0a10da767c15f02ba28ea766c0ef023530be2ba8bb701151c5638a8c2e9d971c5438442dd8bbe0b726a5c495170d0c562ed83148bcb1794306464d873a197a30ac6150c9931ce6a58c729d93052c0ae8ae69d8f18ec25a4ec58c3619326d9c1a3164d17ae01380411b66019a190c5eb06421842761c5b51c4d3b067608b11029a2d0a760c14102b22c9275fcebf028205145774ebf95ce05445884ebd9892018a75dcebb157e067456d4ebb834a066c5a24c37829229ba1fcc0f907f230e208ac39b00ea01dc07a8ccd022a084c1854bf585662fd40454bd78bd22f5a604cc371a211d6e5ff8c0900f51b3e367875a8e4b06943928bb901413ae61b883d0855f027c6f582ae9d6f0564045486384e2218a6c9c02f1b2538ae2418e2a9d6b18f42ec4ead88fa3ab2373c48302ee1b9a759c22904b60aca758c337026502d605a80e3024538b60b78e2c9d5f01640114ead89e6137a755c16d078d3aa6699827f0dd13a6674c8c7e83af051c0cd83a50206075a463c42b118d1ba66f582ac812b09c404a41d78dd2075c6d28c429d4f0c8c1e94bc782aa2f1a752c4fb08653a8e34c81f69d430c7c1724e838ad2166a137c04b1a21067e1378e82809301240cf809a9c0b381403243d5803e0f542004d9d80563672480c66f0ce2240274fc42507e534362128d0d07e53a762078053080114a628485288da701a436980c69aab35540344e9b849a008409c4e9985be166a74bc03301253a5609d802104993a4e023840917ba35546884bf797ee022a638c3c118e13a460d581ec9d1f05d46844e8d863a0b925f7cbef01153a2e31b856118c53a260d188e89d0f06846214e85866e094271dc4271c753a0e14680931d03005c0544e7f809a33346414e7d88f2050c0914e7b82b613a42398d029cf300cc13880929cef055c0464e7588160f8271dc727177e012c71d809b08c239321f9c04707e539ce27984329ce3098c0444e6f882a09a42b84e618ed601a20fac0a703ea015402b83ba9c8f03dc2354d5988160f8a62bc07507fe03bc62b48ff893635643a848f581fa07da478ce47011917e60d9877e81cf391c04540d381ce034a18ac3150bf10b9e2f5832105cd23be0208d6e91db00ec1f443f1884a0fc2475c05907fd231e0d28c4290cf099404640dd83120372432c4d5073e197a431c18b012d0d76200846c86b7014401b802286a70d6c1ae835311fd0d3e432834910c60d14433434990ca0d241a788ea8aa315444638539118523a60208e0500cd049e058802d1cc2049a432c86511d20d5c47845dd8bba23d42ef88ec8bbb178c2ee88ee839303ac0e440e981da03a40114e6d8b1a1002735c973008224ea734c1830c7612e23c1cbbb177e10ac3c14e6784560b641064e6581e6008a731c2d1040233ea730c1a70d7e023272bc6050c06166a547ce57151d2d3613582691699397e1cd839718fd2a0e2f48610922b12f406940a18096109c050488384c609741308a828aab150444145518aa614f448a453b8a7615442aa88de9cbb107c30286030b25396e02080669cb3107c04b801b04a5395e1338a809cab016c200405f80be3192729c0b1028e36466c88e5197721c92727c5b10861352e0208d4b0d7139360cc84dc9c97053423c81229c93057c6e28e4797de1262722c04b07e5370e09f8dc29c870504131808a9c83107c098825481eb03d407580749c7f062c71ec2730129318e631808c9c77012c1f84e39891206b426e4e37881e10ca1e2c113078a07da71ac1a9014d38ce0d48c829c63045417080d89c5f00841294dc5805a057c04346d1820604fc05880c90da22efc5dd8dc49c5b02e4715c337027138a632f865905e216fc30746218b1a087c29542198046319410c830a8c3f187c310842098530a8c5d7c1b101550cae614832b07cd1a8e35286a30bca2eba6f9c02f0a2e37ca713c501086d389602c80a89c471a341ce858f180938861c483b09223162432d490f921e231c46185331181243e488854d0a82243a488c9150a6e2442651c4731945360604081a508f6360404d4e1f88fa108270ec02f04d2022270dc51717691cae1eb872a9c33147470bc55b0d5a1cb270ac39f0cc1384e12b808c9c23314c26d839f0cb5383e0b584830965354620f84b289eb13d46a84e0d8072061c04b4d9b8052366a696c45d1a59) (q (ReplayFast.packedGroup 6 0x3fea7fec11f01b13fee2418f269ff32fac5434f49828228526a1c5151a8612c219dc0b906763d227f0c15b1fc13fde2cf8c689b7336e435c4ff584d631aa7a6c26b1e993fce13485749fe3143c2954fef851a3a6e1368e9a9ecf3d9c3964fed864a047a7f5c44b1e293fa60dc80aa9db3011c76c4fe7851a09b419b824c8deb0674314847b0de91c760a982d904ce18cc38e4fe59b7a28927d6c0b91e91385e23c814319c50fce70b83f29dd3011c2128ee89f2f18c47cb4e8584da3a1274fc51d0b3e102411785171c2e3a7a04bc273012d35562048047045e3554688471d9f5a1c742bb4fe3866e065a7f0c637093d3a6e24181771d353efe0168fbe9d6b3b7475a4c659bf615c23b3c03718c91be62ad86f90ecd219e01788669fbf12f42c04c51833231427eecd170e8d3ad601b8411022923de28b88f69d43173c32049578a2e3ad24aac0ef08dd082e16c820a8eab255c4aa830a8deb1b7c3aa84c88daf1b5c37a48f99d4201ea47bc8f7112e150447c4f9181d63622744c28d1f2137067448dc09ecf1df42c04eb584d215842cf8758961f18ec7b346398c723ad2572cb0f02a205045724b0f961e0514576491784da093a05dc4530176036a462c53b122e244c2a088c49b3701046cd4fdb9bc204e27ecc37501bd3f5e0d684fb03e51e060cd87811cf93f56029840f07fd086610c821d06153a6e19b8e9a9fa7014c2078c088f0705343c14f8f89e63e3a783c47d02fa3c1a7e8c2b9056a093a7e7c1ff04a918d631a849e9f9b10ac7024cf389e633ca7e5c0b91f93059406c4d8f840203ac6c74fc7833639f27e2c4891c593f0e0a68a149f83068c3994dab806a01dc6d5807a9edf0b4c7b74fbf82a202327dec4f908710ece14583b305752fce2b48bf29f7705440ab8a029c5705dc715473d83361cf27dcc15902a22822745c26d1f5d0af614680a9057e0af402b8e8a9f6f139421c4fb5851e31fa7d9cf2516313ec63278c93851e324a7d7ce2d083e3a127d6c63307520d7a7d5c6490fd219c433b88029f530f2c2db82be9eab10a47aa4f4d8c663d327d3c42d08562e8a7d2c407179d3e8e21586a89f4318c47a64d0784da341a7cfc01f003601d27cec74d0939100e02984029f3718c45c34f998b5215da7cbc5610b4215ba702c0411c09180e30185989f2b09a45ad4f9398f228927c8c26d05753e3e23e8e3a9f1716842b08f8a9f1b13ec21c4f8b8c6605746314f4d8b423d327c4c15d01191a9630086030d493e1e0d68169066e32ca7c2c5b71da13e062db8f809f0709a45124f818a0a10e273bc1631ced194614a86510b313dfe27f8e4e9efb0564671c63119c517ee2fd85fd0b013d9e2418177096904560268c97022a320a72cc1711cb1336612a8cb119b136d62798db49ec73d8c23540e1801603826b2c1451ece35927bdc18909713de61e1816903e13dde0be84b89eeb057c3188c629e53108c7944f7384623a4a7b8c3ad03bd077627583ad03b93dbe16680de9edb0cdc13a487f8a9a21fa7b5c21f0a5d36b60a08dac9ed3060c25c4f619ec232a27b3c4291e5104de0b4841f026d3d9663385769ec710fc06d4f61802e38d20f6c0a7003a036418d81ec9ebf181c30184e09ebb098431b85769eb7005c62e4f598c6e053c24d407d835201f21c0c38104860df27abc21304713d5623d872a8e9313a473d815b0e913d4e2b084250d511cc62b084250e611d8e0cc87629ea32d0c31b8b3a9e9f146c2004de588fa37927a6c5610ae53a0e301860502530a7c74140af804202bc0944f4b87220dc41e640bd817a008a7a4c16f0271336e075830a821b098466d40fb821a02dc07d4f47831212ca7a2c39d071e1a827a1c64f19813d061308cec99e306e4678813a990304c412a4129990204a279cc4791e713cfe0ef86db093d3cf63a787711a811c7638e87729a770cc469d4f3b993e15da79cc14309313cde1d684eb03b53cd67758f338e8e39ea72cc483096d1b760818629027e02c436e4c9f9e660aca0b9c271012f0cdc0b98e59193e025a690c7690eda2eec3798d211cf93cce62387009e53020c7944f1b89123c6a1bfc33706fd0e5e1cb81c29b6f0e441e64cbb9cbe070a589c3ad05652ba60ad84e91cf61b6c65d4ae1890636da304c60915c205440af8b1295c318245708ae89e63065c78d8192837701540dd4f2f88f2053424d429180ae0a42796c293015501ce08880729e5705645de4f2988f61aa2793c2d3059e04e2792c4831c59191e0b581a919e2191a791c48d1ae93c861298395049d3c7e01081329e3b06cc0554d0d8a3a343278dc0b90275357e0d78d5e9e330af415f8e8b864608f2495c01f0151169628e85a50c9624aa744c10d00e539de1358e8a9ccf00c47334d818856360220bc13f082d35260a18d4897d3107c5f44d198106346268bc0831a2d31de3bf8c7686a710ac744434986a60d22093c145024d37ce1348df298d301fc63442c580560b125a6c0271ced1b4601486d08aa3098c5a6453b8a761542718c0351c613c5e2db8d04980f16c46034e45884e3912762c38b1d8939a62818e689a2b052468a4f1580760f8a289c56b0a2530b60778c389037181c61647f190321fc433e881a9e27103c21a4f11890605ac25a41ab83561b9a787c5a30b0515f62be84c89e1b0f040f942c7829a0b1a748c0351812) (ReplayFast.packedGroup 6 0x57c6e28d95019d215e43988568a83150443a487390e6153c6c148739102155c42d4871890612c242bc87710e1150e2db8436846708cc6d5453b8a86231429d853f0aae23722aac8570aaa217429c885e8aab154c2aa485790c2222429e8884897312e439d8481096515062a0853f0aae21722a0c8570a8221ca43ec541101921e629e880e8a87231429d89290a86238a43ac87510c2150c442487790ae153443a4869921e21a429a854f0a96237a434c8690a7e150c46b486991a6155c492484f9fb604ca237c46f1762249c46a8924908f015c05444c584d618dc43444c184d618dc1a444bf908e12fc43b84c510f912fe26084bf10f1211e4248847097a213a1fbc057014d08561fb846c842308541084feb880e3faa629ce3b0d6116462058d59095610ca271c41f09c6314c2c8839d09f2196a7e6c4f90b713cbe3188f2e994718c46514cb787fa0ffc28482210bb235842468cb68bd301642f48e249c9b02045df86a9013611c47264ebb83463f32711cbc11b4531de279847d0366328478e8ead18ee388c6da4ddb8346376a66bc28f19ad084610880228c4b189432c4c0f881628f2142cc0f050936ce2388f528ca7194c1cd84de99d31dfc67480a6841b3aec5888db31571081e0158062800b08340028206a0df18b4790506da0da2d4c1188a26a0db08ac1178a3297b300e45ec4c258b7e30922e6c5d30b9a123a64cc5b7193141ae7ce876ea0d313b42758b9ca0cf101c21949238d460b0246ac53d11ad11be237892311aa14cc46e49238a9a1504491446f8aa614e42a288d287f7206c01183fb01f211ba832c5b70c25418e17f82f1046d41863b68bcca0af08bc2f5492f89f606cc0dd80ab086e415c497846c9aaf009c6ab8e44a0bf11f462a84591e8e36d42f6861f0c81417628483249e6711cc7a98f32977336145dc88c6a0b709c40c8444389e610c209cc443088204e282cc2df18fd24be2e78485125e137a82bc4dd09c2121c4974f9b859a0c74185470b861e1c2c7104f4b8c663e6a03cc037081a014c03c4f29846208ac51043b384da0eca785c3d71e513af60f18f4a8dbb00a436e498382ae260a30dc38b0c353ad63b38eb49b6312146d840fb809e03ea223c5691e1503ce0798446802b052400a46d380521b4a395c4250e551d8620f876090cb1894210464d90ca19340554d938452009c6c98bb50d7a002c75e4d5580563552692c5f308bd079e241803d08b2321461081e71a4935de025864f0b2e164c13b851b1aed415627d8436a0a710ac0408bbf0d5200346d15051854230a46af504f8ac210a47874f5387ae3d4a826c14d085a066c68b86b91c1200040018d48a09700ac11480669bbb15846ee8bcca09305e463090478be6117c822c5d30a31410e12e8208a08314743e8503f8a0a393a81ec5a704fe2fea589c5af162517062e985c108bd405613485a10ac2405281dcbfd1dea34a281cc40b179d40de62e8569053e007c21080ab026231fa81ac459206700f46ac4ddb885a376a66ec41108651b2e66e86caa06312ac78a458d8b1a20ea817c50b1b750c961fe8e551ab907be0f781f3064a0472785c26d1e153b6e31b8b8c9a7f006469f4c839906013476d502d84c609a45a84bf182be2fc4695502b9c761ae2672c26f19ca40a62cf851d0ac210942c14f578b562fea498c25d150d24be2c7839d0cb523f600c801d00ed19d60af89568ccf1fc4333892f11fa24c2333c66d0cea199c48648fd8d0e19c447e49318cda199448548fd8cfa24c247dc2fd0bae11aa479c8f311f619ac47e46e98dd202726e9c2b51ead35f60aa8dd28eaf1d5c2c0462191d6016420084350efe02a407b8d7d0c4107b605380ab002e087457881ed1abd409e241817109653cae27284329b9b3cac0ac8dcd0ea200043618e088677123419d45119e0a10340298de90a211e4e14b8792a04b101c62d4f31806e30cc1f185f31cd932ce7988cb2a047014c2008bad00ed3d1e2798f46a043176422a8448a03f10447524f0788b23c1a80ec01700ba35841f2501b882239ca736c56b0a3102560bf8094878f06141e34e3d8ac2168c7a042af8b460aba6eac17f1c79349e2da8ef69a3f13f468f4ccb8a2a34a2437cccb1c3d21b61318eb70d821afc3b8874d0d56106c7be486b89f2393a2f4ce6d086914467828ccf1a9d134e3bf843309a623aa1aac02701190d3e10d85110a590d360cd87328693022c36086bf0ee21d346938574868f17a46ea40ed869e0d24076886b068e21b2076c355069a21ba075c0eb01da029a3f7c6650fdd40667d58806a02f0c14179811ca02b18c4635501381520e6c053461b8c360cca808c4cd0841403e0a680869ee313b47b84ee182ea1bf23dfc0411dc10aa63e987c505521efa806c0590801048e36f81229f9300d47e4500b859e0b4c0d4816502653f2616682d302223f2249ec22f045624f2757c2d105a63aba804c1030f41401e71289b8a00b09744ad49b585a20b3c68e498f9ff606fa038c07100de008a4c1c2cf02b205440a089b513062b844c7500385f60be416882cf049a094c2b482a48fcb0b3c16687e18fc21f941a887ee9bd737ac086420b8062082a800c27303213ed616882cf1f693dbe01e8f2788b23dba6f0c2f905fa0b3c16981331bc23c9a7ffc103130933c62448cf08ecf01343b34ffb82ee)))) (q (q (ReplayFast.packedGroup 6 0x1b0435e8705189208c4159806b074223d204dc95b02a20514588815d027a2c644b98b210a020104594860f085a1ae45df8be501362c740cc8f0c92e7256c0a8814516223b0c4b98145163925ce0a2802d163208a412d80410c1e1b0435e86f71892018c061c0c30a2e00124b6c6070c0a0ff24b5c11d06523a2231dc63b0b7125a67388bc117c9257e12d8d9292bb33ec663495b828a057c5924959960e0534573495385ea0bc40e342a984560aa24a7cfd901b525062079022927b11cc3188d96926f08a4015869089af187c64440a589ae391a03ec07d0352007405244d588e6135246fc6311eca328a448c8911716237c49b4891912224de69a8a96921f167c6fa44d38816134a46fcbdb1daa28e42058b8516b6231613486229143112c773489196b6172e2b085ca901f098c5e687690ee62efc3618be5000239c210bc2170e1d1ffe26482770c92165a3f3c03720451f9612e8b6e8f77040c580464584ba08a432247a99ca2231a3c9c8c7034a11ec058812382461b1a3c8c51d0ffd1dd624284208eab096c59846f58b623412368c5a704623aa2293d0130385017602e852708011a460208e5b0d8a2f9224bc4731a8218c427384970edd19162d18ea8823703a408d4641895612942578cc88c4700bc6b98d9c8c43302c8008c188c1f09a463c45d188ae3bc22e5c59f1be517165ef8d3c8a7718dc47f44d581023e8a269c4d30c410e4e1c98cee895b0e6c6a644a78736336a21dc43b018a113a07cc0f91cc90d7621f835c86db0db431142f9845e2cc2167c561085a1ce211ec90f04790ad63278caa847b26ac167823d1f6a172a11ec5c505de184404782fb056a102c11e42b58b8a0bbc30882b500bf0bf402f42b5811e0bec17782b5047b08f429d42cf9356023c2ea85d105f60be417784a7095a0a5c16787911c4a14b42cc865d047a1e4a167c2cf052e401a167c297011e175417d83eb0a5a16542af8599059e01fc4a389bf132e10dc70580ab09aa1ae477589c4895b26ac167808f1dee26e44a380270b8a0bbc30885cb011e272c28e8e93101e154c40644a78b8a0bbc3088947011e175417d82fd095a14b44dc8409094e389c08f89971e4e3ffc3d687ab0a721ea2256c08f1ded129e2ea82fb0a5a17141778611011e08f415a88c480bf0bec02f42b588220bec17783df047a0ad2168c64b0de90b3e69a8962856f370c7f586d0856b023c2ea85c505f60bbc20586110a5a11ba047c2b7056a023c167826913310b3e15b8263011d0ade15b875512b50ade15a808f04ae0974605895c856b023c12b85d50ba2171417c82ef05a20bf416782cd0b6a16dc2e5865b0c1e1d5428c84ad12d625b43488645049a094c4ac82b5056e0a3420f886906f610bc31f898f094d12b604782690b6e17442e287750c7e023c12b85b70eea190432282ef0b8a183c17c85d10b6a196c16882fd059e0b347fd824d056e0a341bc8973037e26944c98989095a066c7d587ba8eeb1d54047825705a20b3c166869106f60adc1264755811e1b8612b8c0a8d231a44134826b13391a464ad826712bd19161e086448c8317442e285b70c8119162e885c5059e0b341bd8379030618fa047c90f011d152e3ba8c78811f0bec04782ef047a17142ea85190b6e183c2a585cb14ca21a4205899f128e3a7c4dc45d7804e3dca047c6e10a96172c46e808f12c626ac370876713723bbc4a344a785f60be417782fd059e0b4c09d84df0eaa25a40ce864b09d622421e7c7372051023e047823784e2302a047cc0b18321b8417785d105f2175c17e808f1d5e237c0558245084208dc1e683cf1ec214140c08691091e11b42704237894e0bec37089ab0ece0bbc11b86450fca24f43e24645894e0bec37089ab0ece0bbc11b89370fce2282253c5d10b8a129c32249378a961b843b389b7126e250246fc54b0dc226ac17d808f1d5e1d9c17782371d7a17542e285190fce1f143f382cf059a1f3c3e187c111be0d144db893793663a7c4ce48dd88164032370c9ab121e29a417d82f90a960a942ce897711ba1b844a788df126615842b887690ee62efc3618be500020222370c2d1059e08c40208a5d12d63bbc63c89bd0d82102c3b8840104aa005c2af86e091bb260449b88dd12a6268e63c8bb7179925de52f854b0b3a1f9c4bb8a710a2e268c7358a5c94e317142ea85190fce1f3a4bbc5c50baa14644c0893712e63a7c493897694d3152c2e54a658a96272a52fc2ef05f608e252ec27f085a1ba249ec99d045225021bec3c306f924ee16c88a492533d4c35c48a1859e0b3465382cf059a0d2c1ac88a08a973ed448785b105de0bec11f85d50b8a152c28c8999127a145c3e7454b85de171430782fb047e17542e282fb0fce14643ea87cf0a66152c296840b0f8d249e2058c10924b1454630490f8b8a1754471c51918c1237e28b893a91bb145c4b945338faa1f4429987ce91af26d480148859a12337420890308fcf08c4115893a8fc71f8c1a287e690fb014403b481190fa204a3fece6d04a11fe62448fac87db1fe440883ed0ff9199633287d88c1318244428a7114ca04fc53d4885910a29a452f488582aa050c52e4873805a21ca10ec60508dd07fe44281ff043a093246ac26304ba2a22469cfad067635d2442c1ff00450a46183829090ef27741178a8090eb298c61b8a9e90e7) (q (ReplayFast.packedGroup 6 0xafa6b9c4791eb1359e22284689aa3354456c4d65949636f456e412382461cca2ffc5ff07e9355e62681969aa336f45234d4d85b205740654d399c960664270438386960e0a69bc1351fc604ea681c6b918b132d60968022986705cc619486f88fa31d443742b59b960ad212cc03102c2096416c820504b20b6465a4d018bea23b267cc2f105c933d60818a6299ab040c5574c8789063232632cfe51589116e23e8c751c3e061c22d8d50962b15a470f43a9962a2dfc1d48b6e989b09b419b8e94988b03cc09d469f87421a7a619cd991711082e007820a985718dc01d8f1507ca112c28a8cf91fc12dde0cf8a3096eb18dc6434b399cba31d2596c1031d752c7e3c3827f1bd52c6e0818b068c6b056c31a4b15874a33d257fc0831be1094619c825095f305345884aeb89b20e1a47cce8d11f12b9610d852c95c716cc7d84013802610646328208959f15a46224acda0de094a4c5c5170456262a560c22b1a712aae637801f1a0e40da4dec271206d18166498d991765180e30286028f27051c3c9499d8c9e087a27ac47d09e926360b18d02931715dc002835905650b2e0b28ed285930b2416586a692a734dc6194817834a10ac0a68d9e90132de45ec8a9e8e7b17cc66a46e39faa3a746308993175a30ac03c467188f21b8a2e9c66b0ce2205a067c5610b462672065c0cf0006032a2a6c04b084e35240018da085bf254c7c881c684430e646cc82de8437086c1108022870f33bc432865c82130c5c1c38108869b20242a68812850f00b404d808c845b08ac51241a18a2a127422583e0814308ac51540739a0201cc1368a3080e709b41388a931faa088c136825700e6028414381a104ae31844c98ccf045a026c57d422d98c214242e989930be610441a68aeb189a08b21a6cc610a1210444c9802d011a1af436a85c1005a01ec22580fd17ae03242a080b103062c42116c07b17ae15020d0c4110e7a06845608ab3155638740a089570d722b3c5dd8c8d0c522b34112c47d137906860d08b1502820d320d0c22d044a00bc70e8da10d72262c4c68ae3177e026c4ab81a08e7b072c5a78ac915f22c6c57289570e7a2ddc2388c8c850f088c14388fd98c2411c4c94287850e38aa3fcc4f30842331463a8760850f104447e40a184da088c7ea807304e2095c01a828715fe0cdc05c8e2b02de04cc3fc819901422d3c5648b3516e62dd470e815909d2373435f844b0dda36bc06d40a1963e2cb455e8e1d0d722efc0508277196231846678992963f2b2c39986c70d76387475b8b5295ff3f544c98459132a2c745b88b3715960d366b3834c932b26540a08b1e932b2ce458842878222104403d407384ae325c1228299053e0a1c28b8072850f266c75a4073805e01cc36087711dae26c475a4073850e26547198073084211c46a6808d01362bfa6a6c07f1dae02343b4809b1ea62be24cac9951d690a1e64b8277009a404c14389ab1dae3efc3b487372052269c6e08af8850f26ac4d88dc11f7e2bfa0d0c42700921ccc5e181a1050d34f619b81691e3e0952692c40b07fe40741fe4d1f808e1024682c4730e5534061368cd099b726e46794cd1845e08c45a84cc9881237da1b2c25506ca093a655c30f1955312e0138c4b06a91f9613387e4976305645d8470385ea1c0a663c08f086d1c5e5b3851d16b90e0e1c18717066532ae1ac82dc8c3311b407b84de866718641c1834b0665320e20f8e10822b320c08a4c35990639fa175c66905d5140e0c1850286270c4c61a4ca78532211a607c411181d320e64184329803300411e4c8988fa3d1a5fcc02d17f1264e2088992814b111405248d79f6a235a622c4271aed31060168d64986f00b47ba4c0184c640125fcc26b1f151cc61eb873097eb3f247484be584b2399a39fc1a516211c3639f870c832b12c40ca4bdf884e012c5d8c1a31b3d2d362ce843494e32d3467b8d00840b003c1024a6984fe362a532cd3304c62f0463c4a5f82fe02424e2c26b011926fe17a8c40937b00dc2428c331a4a0f8a433c15d10cd26e623e845708a2267a48ec5c31d41171e14785c6843f087c3878592922b14746ab478f9dfa1272287c52d0a5e143c3a0c6570b2d185678a8c11089614547b2849c8bb7168c1318a5d04fe00045fc429d853a15a412a824f066a09d21c8ce2318b10c56194891c85d712f43c787410c2a0bac48a41c58bb6071418a40bd8d1a3012027c04f01790e3e1c8838f01550e1e07183870d5d13266bf84c88f0b411c78a44af8f0a0c5208ec89116dd03a62578c0080e30ca40748071023926de18d836f0799256623e84b48e2b1c544db491190ca244243ac875013625624dbc31305b91c5638a8708936731146db421f8b26087c2cb49a584e63a5a4cfcdcb19a11b3e36784c88c6b13b431a445b88a6116c65f499d9a6609fc2168dc893330e940ab8bf4932700dc1f1470b818a1c2a2e3c56918fe245c5d985c6931f055c590491d8426129a48dc4810c3e12da481c91b123a19f448145038a063b1a4c4c6610d4126065fe8ef507d105161e18d1e813705140af8b25013605440a28b11142a256e2088bce91eb14bc60182210151026e0a88145162200b409e895b0136140455c8e270866167463b8b2711ea2c747618f170ef22ca45958b230ac225de325842912e714747b38ed891eb101c2808e7104c6) (ReplayFast.packedGroup 6 0x3c1c62a8ae91236189439d83c10d0a072454e40ff876e256c52d875b080e14044f18a63152601040148d33046209fc2d386cd0d921c1462482b100c610c418b80ff152634cc366877d0b4e09fc368896112ca10b42bc85b9019e0bb413086630a3e38841c48bc88eb7296c4f18a630d222a4a1dbc3b720721c065478a98876f0a9c11e85010af21c042038e731f021d6c5528f8118c200dc4a98c250b92196408783b70d091c06784857918c2104429487f30a3a2a622d9ca5d055a002c2d9870088a733cc22987e08c0f3bdc0478591924e349401d8d590973170430343b38076164460c41c98a3a391439686ad02fa140460a84591e0e31540f38e270a2a16742ad822310ee16dc25c83c118e207cc1d981c88fe310443f84a8f93c63a7c54349238b6e248a352c3d500450c563aa8b3685870f2c16186a50629220e0cd8d9e8e332dbc3198b7e8b671bc43fc450f82e62e2a14ac2950a1e16ca27bc883151d1036130825d165d100e27b8e0086bb325467143358e323b1208dc26d066a335a077c40d006e0f5408d8ecd01de0bcc295835c8237100c08d8d609b57145c5a7411b85e6046a4cfc5f3133d365e01e80d507c5288628b8a208ce709743394ccb8896332a6cac5691d3100c605880308d2308c43484d938c0214ca6c8cb0b02062d1a348c0290d210b2e153823104761f4a0f6c1a90596059419e81ec9b1705cc50b40e18452412c070806a9b0b096c5b345c79cbe171a5d7c293175d360e57b8dc3163135fe1e883a9107935f623d8a149aeb09ac6bf4d399492289470e86b91776281c6c28a149a03040c57b49fd85d2115c68046d98db2032a491c3cb12451b9e041872a8da706a4697467198ea26e22f8c26916cd03c63738e2b051603c20e3c4591ef503c607881c6883b1cfc3df41478162051c16c86d287df116481341a787ae11e403f8561083a069c39887770e52147439583ef0b02002423086491a710dfe2488fb902be27f21bcc5cb14490cfe0b483c104da0cdc1bf83790be218fc2b6833e8c5b066c338462b8c5618b26b4c45508d5353e100824e9a8711546d8437f82d20dfa3c2c7851821346e0818b029a33187c0748c2711d91fbe13587ee985713946154d0b88e6414a674cc4d083e34f2659cd190d7118b631684209937168c71e827f17df1dcc383810c963f168c58f4be5891232ca5e8c22b0a2e3cea1f3c5770ae6145420d8c9b07cd0d76206805308060d746a74ae988b23dda18dc58310fd0b9e21f84b085cb0ba417382e5063616fc4c440c785b205740634acd845637b219fce2f067d0df619b837c9407098c2c1808893330eec35049958d2e3a8a4c5c26105b208ac28b86728b07160c36049738a2e35024aec15f0c6234ac61b86bf08363e72497c643067618fa48fc48508d90ed61df83b5061524366a183e8920f06b4482c16903e523c608888f0920702c40a38efa8a8f151c2ba48f182f607da468cb371462040c57d48898b3e39da440c24715c1160e3be858290ff098c6f748038b56200a43ec8c716311d061fe8e550e81206e09f8d90813f1b1c04f481996ea319c7ae48159c8234f2405c42b0daf009c36b48078a2e2d8a401c2611315200628b89ec8ff308ac28b90428fef097428b8ed68d3f36fc67441db8d3e076a3fad05d199d1fbe0b187ee8fe300dc78a85c112a51fbe5f7898c860b170c822405d9a9e3c1402e83048fdb068c57447e98ac236e2073c47302b213a407342178e1e085c43e4749874a1d22070c0fd01c11f9e081895e8eaf098c1158e1a8e83206c7b146739eba37ec00246078242181a2edc4511985160e2d1856104fe10b440785db0a6e160a1fdc3d507f5189631286590c4e1082263c757098d0a8e15187408cdb19b433988130cde2052336c807100619b44004393883e0e4a3f1cecf1405028611880a08fc311f43fc473d884a25ca343c0851329181e303873c85f7107c566429185f60a42328c687132516ce2d986508627178c18947df84be2662287c2ff0a1d1c561a887148877178c21d430587b61f9a167c081059d0a461828290898b058c262468b8bf224ba343cd0b209108fe17b8307047d14e63fa87f70a721fca340c67f0d011a163f48fab20321a2440c46738d0a19cc40c40ed81da2dba340c6850d16243233cc9030cf2247c34389068cf31a0433f86791209174e3f885d30fde1fb2332c7d70cca1f52362c39f070d154e7d587f086b335d41a6c34d0aa61524405434b8fc21f8c1a583590fbd15162a286c50aa621fa362c8890a92220204ec0410856396c362809c8cd7040c0208d7c897f19ac45c41cd897e2e92084c1cd021119ae467866b11a11b5e0208bb08a4f08ac58942fd8a4e029a07dc45712b9008e01a802281eb00d407a80fa840b0b640ae8204819b099412d8b6e80bb10346b48d1b00ba2f42018c03105b22f9436b80cc8423084411c42d388f205344784205840a0332166c2d3059a0bf41778ffc8e7f068c39f4d7f805a3e221c9c3930b2d35de0258d6a9ac706a41654bcb875a13b40ed49db805a05446b18da290f3403c7048b1090bf217c3604861979608ac4ed40238172008a42fc70516252046408855310f1216e7948b6e8a8b217c42d854510c135d63e987cf0a8a1f525e5c23110ed282617f870f1795280e501816314110c560f981f7062a))) (q (ReplayFast.packedGroup 6 0x39d23f0c0371fa612e47ea476b987a08821c9c517058316a446f42219a4e16d42b4828f05822fcc649834f04420952160cd270b6a32341478bf30b9a0e4c61882c08d4f16d482a4127805a02c40938d3b0d4d1d6e3ad81f68e8316ac28b904b0ed63d72381cd2d20651b6e0138c3b046233dc72d4587811e249c2058f150be600ec22f84b90882161c1fe456f8c6216a42b74547804e18dc2a38c688daf16d421b44df8906108210dc21b0e1d116e2208c8c888b10ac52186d717310b7e5cd8dcd1731092e1258cb4856b112c4c94023817205bc7188de1066e0b7c76985c9040232c41cd8022827331844c985f308be0cdc09c421587a21c0c4d985b10c9e13e443584e109be111410a8d30807300e42d884f9056a061c166845a8b0f161c210435b8b6213e415a416da066249c1ad816c8db30a9c2a8826113bd05b681a816c8d4b066c234c1431c2e1b6c5e5440f8866103c21a40bb88d2255405d46558b5608122bac5b1159d13d63fc89fe891722142ba43119dee102c245429589e611f46488eac837f0eb43188f3e81ef11f427985b508b231541f78c891b6a17b418880f709ea136c32a873a81ef03dc0df846d052a24722c9c28f0ad2245c1a78bf28b0b025c51d4575882210d42078cdc82db00ec493840b12da356418285f3199e32fc2e6850902da24dc3bd874089c700ec49390471ab113465ec87f0895b00ac0148a6082e3102c819803d08aa05c41f2448b8866103e2d8850682e317cc2da8431047a25b46678cbd0a12164c19284d107f904ee5f18489066e372c626813b01e6138a068c03d02e1014e6848039081e014c0684453881e014c35240238b0a008a1adc5d5199d0cf605c816f066e0d6c7188ed3095a095216fc0b902de0cdc6f088d306120c0c42741719e4a321457080b902e20cf422982de88d7167c40642538912267a0b0cb6f0fca18dc0b082d90db215d20bbc867086903c613683371c5a05bc20f8de104a6006c19d40bf82ee38ac07880bf0fc103c60788e9a81f30a9c11e840b1a4a35644b683d507ca03e421f85f3198611ac21084cb08650cee13680b91c5a3a2c19d816f066e107c245828b109e3b4c12983091b1d0946136825095d316dc7de4acd826a12246ab4a8f811629765db8ed694b3055c135863318c51eae5e08e1c8973102c6ac84b907c90ba66c382e90bee23b23d3cda718851e963d587a5085e1e9a52bc14303363f7479c404f8b9214340278d0f0465080e57f86c71bf9032e0aa85610b4218c46eb874f0e961dc436a8fa10ade080c0654a1b9c7a18dc83549d58ac23c3a4c5c04b0e55038601580e085970184165420584ba2f42084c2650409038e071810892cb00bc80a41eda01607b24b0c5ab1315256603088d0864b102c192429185e60a4249bc96d196d08160168204834f167c0d3467188fa19c2481c61f0c7d23e60a68cb3201d0e662b0859f04d633b20b2c16503e50b0e28285b7058506b60d6848907312236742841f1899219e7e68432802703e46b440078b4e08ac216808104ba145c6ee800700251fd66338f968f0f102c6ac87f507c91e1663c8d2b13fd0e6671c839909bd1d6e07e8199004e381239fc199190a1cfa31cc0bf0c71031e13288670d821af437b86d51a9a2284063420b8a0210e2063c20b005e031a392c0370822254c2e4810e839303bc0188078819f2d9458c862915ed00c669a80cf006215e40e48ad513ea3a7c5624031958a2b2c6848e8f193a264c630813d03162ae4557844b0a2a00c456940cf9a6a1c942bc81c9019e135c5188e9f16e1033e2bc8b51144a1c5c067472580761c94288841101fe10e42ce8c61042e3a3c0e5901b03823a5c12b8c9d046e23e4216820d0eb609fc566475b96e22dbc57d851d05b22232392c5111a123a3c64e901b03161c9428f8b508e4b2d3c58b8b5916be240c57a4701944a2d742048d8280f301e454f43fb881e3f541fd8e9c864b100419280171ab11b4627f8b0e8a3f09fc3c38dc7205101e6077807914b6147c4f18a8715420104117802b1df20d4c36484071892316c67a82068a3f1c042058e7287330e64622407980f2147c52d45b39372264a28fca93150e135e11585a704ba135c0008a5c89af08ac13f85a704ba16ca03cca5b193a03bc53181cb0af2135c03c8a9889af2a1c26b889104da104401b901b1e62254c550820104a6245c19b827714de04fc39244d78b3e145c38e8aa5076f16dc27f841108710e262798cf309ae2562176c645166103fe78a84ab183103be07780ff1685034603a83d501a103fe07f80ef153e05e4203878481ff03bc07f8a9f02f215e430381791a6a0bb451f8b0515ae1a445b942ed85da2de207fc65101fd0bb65f38ad881ff2a7c077c0ff14f203bc17685790712072459e438988122872176cc151d1e2c44684818b080e39cc6ec8b37157e09fc5778b451ca62cea077c0ef14f215e40e4c927007634942058d590be60f5422880f908d639b470f40ef94f230540778a79157e34d40e48a1b15da1a4459a41c997ce2cda077ca791d1e104480d81c1041a1ed203cce9d193a3c145d6850901de01e207fcc1b01fe40940e48c9d206a0bb41c489d514b23a7c52b438997ce278449b8a8485db2a444ee8e9f150107267d28a5b206a32740be8501078a389c83285b7054e05f4280857908b2) (q (ReplayFast.packedGroup 6 0x2bc138823b078e0464067822d17c6387c271814504ba208410d803902062b9c3528b0312e6263210dc0390046033c057856917c628742ba86a5142905163808b308073008c06780c30b8a02bc2b48be31c3e02645b18a47126e2c9415b8b07078e08545c38039074a05b432a40cf8186171401d80af0ad2387c0118b51146208ec11780cf20aa05e452f80910b622bec174811d1a3205b449d40cf818617145a88023146215a4057822f0a2e00ac5f18b1d1c3e2de404c8b37056e066c57d83c7042a04743f280390c6e34847cc8b7e818715a40578e1f00462a1c54f89e30082030c549825d0452033c11d8517028a2a5c13a86371136309c44b4145952616ac543851709f609740a285770eda3124833904a828b18bc3188aa50b620512067c0c3152602bc2b48be314de387c54f8a7919ce066c2348aa4818702bc2b48be314de387c54f8c8d15c61a9c2da8aa514f2324c276819b099a13642d4888e815f008c05780c30076171410d80cf14be024461e8d19047608b4102c7d702db3d2c76d8ba0819f086c0678a4916ca2d145ce816d164e0adc58483c70cba2e220b6cb650cba30ca067c21b0b8a026412882050382083420e86c70d9a311c36f86f10e0a08ec11680cf06a605b459888031675033e1e38271111609740678b30840b086c1288041191a11c40b9822d06a605b45988f511676103428b85ab040905b62e28ef90fda19ac3648b5b160231240b68d9d044d0d4e5b18b43170e09742d58ef9074a20f2128cc8d08e2291c50e87ed147205cc1e38a1509c6281c0918a3c8437171401d8b7916a22dec51881a5166e297c0488c3d0fca04f41c98b7e834b3be433586c715f632541e38e7b0239030e0578023150e2a8454f89e3085600ac0618a9304ba08a410d851704a229bc46381a50d8e23a462384071a8240fc5524251815e008c4f180c3152616ac5438517047600ac114821b04ba2a7c5508353152e09d431b89611132226c44b8a630b6209421a9c25d0856010411485ab0dd209dc0158569066e34f463f819903f21efc37787f88437278c5508a7906a6103a061ca9f154232342388569051e16d42cb864901861dac53c40c38856068c3678ef8815f008c057821b018600ec11d8c7b045a321c04c81c1041a1eca061c21b190e008c5438aa114de278c12e842b118e0694020802b04521b1c36488e90de23124203820718b6298c05880c30f51086e01180af190e2a4c5a88b7b14622c7401d88630056047411781a508561e4c474902515f502be6438c8d08e202641478ec30b8a16d41068aa114f229bc4f18bf30f7e1b1c36f8629015e298c01e903504363152102c741040a19cc20383570c29008e01185bd0b92238a011c5690046387c04c83ed054e32346308411132608e45f184710a2a17cc112886b089640ec481848b1cf2337421a821509ca40442ce85d316922e8440c8b8c89172a1c53c8a9f14de2a9412e81430a8d0fb62b48e1f047a3b54646851118c210444c987751b962a4c5b885f310d6176473c8cdd1a12346438c850909960fb2011c099147e0a9c646851118c2264c11c85f3089611042458aa1153229e40258da30d8e325436f881f153e117c73d84e91e722a5c0118a6e903f122c6438c9d103e298a51fced5152608e42454a3b966e2de45b8854d163928b659b8a3116f6202c5bc4a0994122cda50fce1d1f2504fe503813f147928265bc8dcd16f525ce203840910d62e5a3c2ca0712e628f211cd01f047115d6526886b080e15d460743398ad20ce238dc7850d821afc3b8874d034306842bb41278082020438d81271be927fe318857693bf098c1348a1e84032f141008cce8673093c63f827506720cdc67e49c58a2e28b23d3c5091b291e1670e87848e3737d420a854a883332342b483e307c2006c6128305049e31fc7b6848e824f09dc20c81268d57098c355854a8bc72dfc23c815909da18c47be88ff0e8e000c5dd8fc68a8f3cf46eb435d82062f1c3d386eb08260d721afcb7b118e2c72116c2310459089e5c98b3d17222dc43f683c71709074670586bf0e9a1af462486b9177e1b0438d877102b2009c020826b0c6e151c20a841b18e63a1c02487ef093a07440e7835f00c6178c11345f58bea037a2b7cce3083615ba497c53507e921de0ac8af890c3098c1348b4e8fff3be43ff8a3e908b218443b483d9bce1b3232ec3a50c6e19521a9c40706a509462f6892e8237324c147811b04a21972367c4e90d9d207e5508a790c5229ba1b9c3ad0b5a20f440f884506e635fa4d9cc531b35153e0aa810300520104671874f0e961dc4624856f1b36153c031475b8eb607ca355c4150d5526362ba8b0c8b77127c24e84f108ee11d42dd495584c625520dfc4ed037d077608181a31df236940ee4973a056316209fc04b14920e4450e4123816204fc0cd81228fff10ac0d184e908e61ffc6f1495d824e28524adc1a31e6d07a60f48c5692ab16b44ae4937962a2d0a493ccc309bd004e01e840b206634941ea8012843f087c504838691bf3bd45fe88ec8b0f161c77b41e9806634246a981e91c6d234e31b826b138a318c35f841b0e9a263218ecec30ed508e601b841112b623f479889530222302403d80510472108418e8fcb0b991f8678487e0910b33f46ac484f84ba25ca3f0cf13011e1f823f8cef517fa) (ReplayFast.packedGroup 6 0x172c0674107820e02d45be85cb16a1041e04d82bf02d6088c0208061005a02d44b4887f04c60ce45cf8b290d821afc7c684790ee21d342ce8215016a0afc0168223008225a45cf887f0d722eec594809b0162356c0b583391f1a167435e8c4908f2098c03081cb018208c46758063020e0e0c38d42f398861efc2168ba2857f05ac5e741ab9db22c8a0b5c407044606ac36d816a8357088c280850509f610bc20580b50356057c5cf8b9117422e7415bc5610b3e25da0d5c0b5080e415c2f582b70c2638a41798b6716ba2d945b4852f0b4905ae111816b035602d40168b7916fa057c15f41ab8dae06ac203840b0666088c82b8b6686670ccc1114339867a2e8a0d5c407044604f40af809b02ba22441e0875b1fae10b421580b5175105ae111816b027a026c0ae81ab1d86224420383c10eb6100c7d341ab9c1e3c445b780b503561b4431d8c0516fe3bd4336416b867205ac1a6c0b516f905ae7618407044600b42058b95084e021c35c86bb1f1e1c445d1816b067b2ee45944339880e088c2058333922a0ba62e58b5c857f021c35c87271db20aee2058b70856f0d342948810853b14a429c88130a7e2032128c15f0f1d090670a86a0844f3b8c2dd4223816a088c14e8a4a84471584216857904a20a7418d8a31044e102c607804b0b3e344428e8ce50e521cb413b86bb0efa1ab46ba8581023a0f0413682bb057e3ea41118241085e2934480855c844f2f3c113429d88220a72128c40704a20a765e780c111f909ee492880e84f3407c5bd4251880e2f3c203822704360c6c5184227948e3e0410d8561149a16847c18c36843702d4525420587ae28f20fcc02f038107c60b1853a838309a428b8a5d0119049e114802b18921bcc779904a81c3061c62d8459080e0382071c5a31c7a0e9464f40b58ad200546468471015e072c0e08e1f17c6030c80f902d143e1b0435c86bd0d7e1dc438286f7177631243a681f10082009c0fc822d00c6396c203886b1f1a167415682b304f609e418b821b058a038c093814d016a0814318863713a2348a093c84f1655038e00a80af0382407c061902d143e1b0437b81f10ad2387c0fc821b058a1c1411686bd1892009c72d84071f1a167415682790566010403186b9177e1dc45f18c8d08e227044038b251cde049c0718c42843707040578015203e030c8168a1f0d7a31240f880270ad2387c0fc822d1cb6101c7c6859d10d61afc3a686c10ee22f8c646847116c62c645b4814d042b18c4102c71b007a0f9a0fcd01f205a287c360877116f22d440e68517081621ac7c68b7f0b3a27fa0f8c015015e070480f80c3205a287c36087710ad2387c51285751462213c52341c1815e323400a8569063a08e481681f1143e1ae40e08a49148e08143c18a1483830054057831d047240b450f86bd18921ae45df86c10ee207c4042802703f208b472d8407207e082c13b81c11af61aac5d2420b991a1064100833883f3005401380af063a08e48168a1f0d722efc36086f703e232340428b5116f607346bd8517045e102c13b8209083207e419c4205a05a287c36086f70e0a1dc45128a310b561d5c5fd880303f209dc40a8a3883e30054057831d0472321c10290351a72009c020840b041616742808c8d08e2287c36086b90d7a1dc438286f7177e31241af8215045a3acc03183a101fa07c45938b090a2e049a0f8c8c70f7e066440181f103062c82102c1cd04c6287c35c8bbf040a085410d88c70c462e4a10dc6231645085643e8b64840b292451e8d77142907365a88a31118a2dc2067cb65102e2c62057c0150ad202bc70f8be30186033c67381cd040a2cdc2f18b1c840b08ec760808504c608b43de87b104ea0da41bb8375031e0dc43e187d70f8203043e283331d9632aa0e6c93716f2291c5d082630b560eb467540cf802a02bc06185691c3e2f8c760851118c2104451d851510d6098c04586c10ee21c140678d4116922cac2a68b96819f24dc5b185271741030e2b4828f0b6a16542cb90110862102c2c9834f0c0a31fa057c0150186033c0e680af145a0c442078263045a101c50f86b90d7a2efc6248205005e396c5248a1d1f8228f2102cb651662202c51241cd819e00540618c8d010a15a401b8c610822264c47e89530896080422e85c90baa17345048339067a09dc13a8c2717d207042628b3b1b9a2e220e0cf5716c5033e00a80c30132321c0e0820d019e08ec3d98145845a046e5a8822f1461033e6438c8d010a14442088993193a359c7bf82010942128c77a84a51d7e0a744258849109a33bc33d81cc8187323423880150ad23b542da8bf30a3600e405780c3112209ac3f78a1f09ca1ae42188bbf0e4e1cd4203840b1c8a2cf43ff8b92818700e464685b51926189c68384470b26006c44240af948e2d8c3d58022807316d46498bf30ad20a3c72b8fb5190e00e45d98cb11f9e31fc07d852d0036356201cc5b50ad2164c08d840b1efd008e5ce8ef9168500562b48023015e387c061803b0b8a033c11d822d002a415452f80910b6234641024015819e008c04c8569015e030c11685c504762f8c70f8015042a0d6c321816d117a0ea459d83a71691005610d80410072033c06185c5015e15a45f18e1f00460f1c13884e3047608b40a2825d0f3600ac1138b1115de2cf42138014844f008c06185c50ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x592099c579002503462bc8c790d720344078c7271db102ce059826916c902ce04e80bf016640d4013804112d215841358269023a3ecc5ae83d71b0102ce0428c01013a02fc05980b9007a095c2bc809904d63e547d7833702de07fc099839b054a03c4161833e816709a405940d180262e4a067ce9f137502fe02485cb15ed02ce5b180270082033a04ec21b016a2e8c04e8b29118e1b1c35d860f16cd02764e580491616026404e8b9f03ce034204ec049161601045d1842b004e2ec45a38013172a2d9c204842b004e0104117862318da23a404e826516fa066413b8ce90239012602480b3017e172c5b240bf844e04ec0208391017d02ce024813b0082089c15f80be8093012420580b30886023c084410599a208ec3d040c9831e215a059c22700920314153823d0165031620588671ded02ce11380bf1a0601242058ae9044e030469284b900320124113813b017e1fc409f80b308261054216854f173d02ce5df8227017e01045dd84170206030408280c5023200b40428c430f1a066413b80b31c1235bc35e8c490192018a09fcba70b962da209dc227020a04de1bc8a4a8213102c4b689b91c3e39d48178db4820f172c5b141058a220122064c5570f59031e27582d0817f031459885cb018a2d1a024c0c5009203240638049018a02fc74f8b3081a73b6459e40c78092031450e8049018a02fc0638b371daa2d1c2e58b30818f031406380c9844e2d1a063c0c50eaa00b453440bf8092031459e4049818a030406480c7009200fc0258c0f172628f40d18c61006e085c03b8ccd06561ed43db853f0f71012605f80c701920124111816b054e0314060811d17f20e4409f83b7174902fe02480d3013205ac153823d018a02fa069c223085a041c0648391164d031e081804101920124111842d02d60a9c11e8151018a02646b78c730722101c10680bf023a031c5b240c9809207f4477804902d6406c279847d04460a9c11e802d018228f46d08a150192110c20387848193031404c85b7149a2fe405f88908093030402480c911fa291a064c223009237445c840b3959a2c92024c1090976088c09b8197081212ec0168e090d722efc5e1828305021c9c216804b02d202041eb82c90e66012435f874d02a202cc08281cf0e261d1428e83f508ca034c21e8498816700b470486b90e4e04ec04086c10ee202cc225899307c214547a9841b09263fcc51240b3897600b470486b90e4e10b4025816901020f5c1648bbf1786012435f86ed0d7a1b54361815110e6032405981df04a21ce430b85df0ac615ec3a98df907e9077e5df8bc305060a04393842d009605a41eb80490976106c28e83f508c21194726874509ca1c4c18781de832f00b470486b9177e2f0c14182810e4e10b4025816901020f5c16480490d860fc4722857b0a461ce423a847708ca1d0c3a2875304be1c4a09dc40704dd04de0608137008223f451e4137805a18b40848223085a05ac0a880c50182367c0cc88fd054e05440608085147a2c8c08c810302762f8c0cb811d17ca091c135881c8213088c016813705ae382435c8b930e6a2efc216810885af2e4409bc22302d6012c09b8391173904de0168da1009610b415381511c122ec46cf86b9164e06645df8bc304ee223409b42b58ac209ac5f04223805a0ad416b8223084e012c05a82db973e2ec45d1422385ae0ad405a822285af0ad40b582d7044e2e5216bc0c30182332447e8a4a856b031415a82d708fa13cc16d80af149610244d942db815e2e5216bc2b502d6054401c82d71736290c21581a318e50b5e01c804b057f0e445d142b582d60544016901b1daa2e8c5ef8b9484bf041422682d710e5088e5cd82df056a11120b5c22702a205ac5be895716a105ae1138223005a0afc025896902d600b4025896907222e8c5f184890abe097a15fca031729097e0a8802d084e012c4b4826310fe367c5cf86c10d72066443687710e4e2e9c27c84dd1c7611844978f028447088c113c0c5015d088e111831b044605441138b9505b61ae415f4227844e088c0168b9517462e9c0258da113b62ca412f86d11715089e1118b9502a2012c11382bf0d722e8c16dc1fd1f1d0b56279847d18ea16ca15fc02d1b0a0232113c95b1b4a368a111cb71044611f42108b7d1ba228c42088f3084472dc4025839116f507f62038e7282d7368459441698bfa17fa084c4e908e6068c685857d1bc5041e0a8802d110503161118041005a0afc05a8333018a2e7c4b48b78818b041c1118041005a057c6e286b9177e0314216896918e61e340cc8277021204de444811c82130cdc09b8d3c818b02d40b5833304463714360877116fa0ce45d38263139a272435f874d0dee057c08381cb021214545b38229176a257c00281fd05aa0b6c16c80c5044e2e2c317816906f904262828333016a2df435e86d518921ae45df86c10dee041c0b58223008200b41f08b67089608a4031810901fa2e2c7c38f7903320bca19cc26312aa22846a04333816a041c15f816b1f020ccc0af8dc50d7e1d3419c8ba719463a945d14339857e041c0b58f810666371435c856106720cfc752864302da2e943cc84d486730a9c5fc833f02390cce05a8b9f17422fe419f8b86820f0afc0b582231d4a041c5928bb91739085623c8b26820f088c0b5810717b63a9419c802d0082) (ReplayFast.packedGroup 6 0x32a452f80911816181c09e8257172a2c0c5918b850b3e11e431b86151a6a101c60786910575013e0bc8bd9166d00d628e84730ac2167c31b8f530e621d1c394877709363f7c1fa4019812a001a009c4730e5d00363a387691f2e228449e40078046004c4f18019154211cc05a8aa3150e001c549800d14f213a4216856112c61244208803718c2264c47e89530896013c52b8a6e8027008c00c8aa108e6003453c80b5154602043358ee914c6004c54c40198046003453c80b515462a1c6e5803513c619140048a9314de122466280bf00322a94574840b00a102fe011896712c61c0c028ce9f15310066011800d14f213b405a8aa30b4200d44f1800914de1224543849114c604640aa810306ba032c3d281990896101c1f180191a6d00d60118dcb001a29e405a8aa3085a15844b38963092231844c98515089600d455284ed1f2e295c3b78a6f0e9a12246eb8635198a04f454b8d2d027100d6011841109222ba447e8a930046003453c80b5154610b42b0827f193600d4028409f88f2373c70b4051952e3f14537400d804602d4551842d0ac2020400689e30822407c3718c6115422a6428a84730e623bac3bb87691f2e2a947c08a9304fe14744ea400d804602d45518081001a2a8423980510866102c008405180462a84551842d0ac213942828aa50b42192c15b8a991a4a0c94230851b098d00467748a98801b3a9427d8041004602d455185610102101c2058a990b3e3394395873d04ee09fc23c8649152629bc49181ac80130024006842d0022002623c8561085a080c16780090dca3f1a01ac035001a00460088d488093330c6a785d8806b066c57f809e804701240288561018a02fc01a802318aa116428a8db519e63224317813d023a09ac6174049806a008c05f847d00a201242798c75130a281c0138cdb021204f458180d1810e03c435c40c580a210b401a804904fe098c2a58a0700a2203c28a8c55017f014408380c501a203dc0138051017e014401a802309f6307c07c90550b6e034a07cc0510ac2072c2168035004612ec0248081029a11e480786c10d721afc3b886a90e9a0f643cb879502f6224431b8f4d056a127427885e10ebe1c7c22740f780a200d401180490102281c60f8a1508f23a94203898b181d034606280350046012407b80f9140e28c40688c1f04c63f0c04540f9804e010407b8035018a008c028842d0af20124040856112d226ac4d78afb183e2c7480788f908f200f435c83311ea62efc15d8b710f1a0f8c6a183d504ee117466c40f780a200d45238a6516f1034602880350b0628c2062c03500a210b402480c5140e261c5778b070082009c70581590ac2160c6cf86b9209a2bec0cc8bbf15ce1e3413b888d03a22242062c03500a215e401180d1018a05dc2038035039a014481e827f19ca2d72062c035004601442bc80c481a303dc068803d00a215e407c40f7854e08f401e803500a2026450e8a470ac2413450a833b1fee2242069cb251656259458c40d181a23b04013804100a210b40438d9f0d721c9c069819b03550346013803d006a008c028842d017212245f1855f01a222441358c790d722efc3938c4301a606640ab8f1b026a092c07b84f915d213741fc8d290a2a2a3a07bc59f02da3fd2068c2a7047a00f404c833a80f740d407b4051816a01445ca89cf00922c2c4e58035004600f46a19033081634941f284330996267a028c051118a2d9a028ca4b006b0144153823d0092043c76a8b0b139e00d45b3802f04d204ec63089930822250422e8455172a330c0688b47022204cc3928bf5184a080403d8f0105723c8209dc10f00a23b540248c9d161503465cf804b084e0b6c2a680d08267273c4c98411193a112c5fa8439173e2ca427282d2821f02fc0288133021e0a9c11e83030e49043e630899308ba39b4088841100f608d47c0860d1a7e3e7c604901f193a00d42bc82a7047a043c645828b1e023094321824f1b12196415c813d0cce07e45b44133882215e405f803500a231844a085291e62254c2868133086a2ba45fe8fd1193a01ec6cb8be31d821502099c0bf006a254c2e48c61169a264c22e857900a2250464e82a7047a3b7c07a823305e2184409985b70a0e10ca099c5790539027676081f880a3014404e8133203e02d45d1413380a202741a68049015e02cc64e8c610a2a098c05a8b9f17463adc36086b90ee22efc5dd8f03082a157c3c080d197c62ca204ec0510092027413d823d16f626bc57d8b3718c2264c64e845516f21584826825316390276028827b04f1014602484bb013a2bec2088c611326327428a844b16f2282423987e118122dc476f80f500a202d45be804915f626bc11e80811ea61da47cb82b516fe047428283bb11e1027604e827b047202ba059c0b5161502be0578b46813b09ec05a80491616264c64e844b1b9a2e7a011c0490046281c01e809d0f0e28f204ec023013a29240598a4708e602047a986b91c3a2892059c049140e315462d8515080e303c1378729188e012c0248a07010233943958ed704ee11ec12b826b142a3ebc51c4023813a02fc059802318aa14542b0890e804702cc04e80bf004e01042bc808112d231e436086b90ee22efc179819901a235ac6d1813302762c940118b911b661c8a09dc56101023e847758b9716e22c8c59e85050796)) (q (ReplayFast.packedGroup 6 0x4cc4b0812c80ef01d40a4807708f2020c24885791dd2025405f8a1b089600ec6ac8138817f02fc2c880f0810301dc03a847901061244018857901a63ba4303813e80ef05e40874001880e000203ac041010a0202018c0310ca2043a037c08509220202018c0610062104460885151e2a112c684813d1d2e095c2bc849109a201bc5e6876f0e9a2ef403c841102ed01be24884d100b900c601880148003000420584110276032c12e8517024e4182028c02b008e0e9435a80668003168c28e80011a221cb43568ac10245000628e83eb0b460a9c01f8047000204b401d8d091cf23184208807700ea085c0288f31184a244c19482ff04263f3c0378ce080030004005822b0a2e1be43fc41d788e6286a0e8c28d05221de45ea80ab003e171a003c00719a9073e00388008393001c6b241ab800e31920d2c0070509039600380e48347001c55c419b800e27e20cbc00713dd062e003896e830f001c55a4185800e2aea0bac007156505be00389ea82d7001c55b4169800e25c20b2c007156105860038288827f001c556413b800e27ca09cc00715a904d600389f68267001c4f8412d800e27b2091c007158904460038abc821f001c55f410d800e296a083c007155d03e60038adc81ef001c56940f1800e2b42070c0071591034e00389e88197001c56140c7800e27ea062c00713e902fe0038974816b001c4be40b3800e25fa057c00712f502660038978812f0b8414d83648123007400b80d880f3001c56d406d800e2b7a02ec0071595005600a8b79000e354200aca47002a001c02e8277192e2b6202ec0070b460a9c0368ac7045601741568ad7079e1bfa036c04d054e325c14c8051806e10445e94041800e2b62011c51d10b9005652382571d2e2352004c0090841001e00380790046005469a8b78802b001c01180b5173e00540578a46802b001c011801501e22e1a00ac023008202d40038b9f04fe168c2168015173a01e41308b1f021a03145c886ff0332066c5df8b250f1a30740f48a468047001c0118099039201e400a80b5174613cc0288b7d17b210dc71f8c990166167408e806d07122e9c0c085170e3a2d1a028c2a7016a00545d18079139601440c3818102ea062c16a809080a302d400a8ba3139e272c66d4015816a10ac00a8051012e01e40bc80bf1c1a1cfc12b8c430d8e1b243788c4901c201b205fc051012e02d40038b9f015f19145b1409780f200540118007101202d45ec80be80a30054003802300a2202403c818717b234245184051802a10ac05a800700f205e40288a47173e2d0c74b8d090346095c0c280c5170d014605a8c9d012e292a00ac015012e014400a80af0da201e47708e8f019602d45be8a4b171600ec63d8b47074a054c07b40af802a001c01180990392005403c80b5165202bc1d98b94815f11ec00a80790196048c60d80ae80a3034c028801500f202d40038023013203e40e48ba7015e2df406383ad0b5a3a5c6848eb90fd503e669a807881a701e405a8d350b71031e02880cb016a292c5d380af03ba2df2028c015183601e200ac015008302d40038023013203bc5cf401580f2001c069801509a2291a00ac0d3002a16dc03c80cb0052031c028401580f2034c0658007002a010401481031df21b246248063018e36a4275822f16d9031e09e86fc802b032c03c80d3018e02d40038b6b1756293c4d28b8f0b520052063cdd900f2034c065842b000e294451380c70b42145c50b871d0b0903de0d181030d963be2069c0b5000e2e7c05a800716f2168c6ed827f0d9a1c140868b8701a61914036406f80de2f4c1088dd3025a3f3a069c0f100f2032c0038a3304fe034c6c540f19cf201e2062c3a50189034e058881a80f302d40038023013201e455140cb800e2c1c05a80971615031613f82ae817f001c011809903922df204bc007004602640e44091968e292c5c58b0b1652075c5be4081806203ba036c007004602645b181c916cd01460208b2d0206101c7db8da88097025c32140338fea375a00cc5610b3e1cf200ac5170e390026641804b09b5001e0048007002a2f6405a8b7d16ce006432e83c7171500560118015003200cc0048a4b00822c2c0818b67000e02fc5be8229040e1acc358806d0dbe1bc45df8417165200ec12c850e8067124447e40098066002400c403380a20244003849100662d4404b88910c6e13440038bd915ee00640e58491144a04643358d0116ca1ebc64c86428067001c0198173023900ce05f80330912158400c8007068602046e58cc51462158400c81cb000e031474f82ba818b00ec4d789ab1e2a0f942258d2d0a2a2bec46881608103099c2088c2b19b900ce2b085790032001c0408b7b02e6069408e8a311e6a00cc1fd8b70817f34d4003409180a200640e5800709222c74029cbd90c41014600c800700a22c6464d8645164239e450a4051800e05cc00c8c9b09ae2d6a027c5cf090e012c30c84da8097121c4324019800e013c00c80af1a6a147c59b4019800e012c00c84071d4a1584040803b18160f9465482570a2a3b5c3b48f531dd60852025c00702f202d40598095171634d45be896116cd0066003804b1a223394394827f188e014431b8019023901462cf85610dc215ca027c0b5000e124402880af132e2cf42c8804f00a60bb450e4051800e00ec05a849102f2) (q (ReplayFast.packedGroup 6 0x28540dc8a48819740dc5254071818a2ddc034c34300e201a4210407180e2278c2af8c190b5604f47a0876f0e9a032c27280e5181e10ca072c769018a157c0728a4900ce287408084ed142a2934041847919ce3d4c52540e58ede1d343b480c51cf63c2c50e8f611429032e06286371ae6126c50a847302022922038c071005f00bc512407182c618dc130855f18c6168c2b48a4a80d3031420f807100d204c4049c92b04a901a603480719472031413b829f149638f43b48737012601c4524904f0efe147451e40939472031414f8a4b1c7a1dbc3a687690e6e158413b80a3014a024c524904f1cf6146c50e8405035228f47858a148127031451c829f149638f43b987070b4609dc1308067143a0e9411682aa80e303141468a31053e292c2d18277083e387c5238067143a01c451c8bef1c7901c620f8be3142a387c11b89e3018a0a34518829f1496168c13b8a4700ce28740a18263045a2fda034c0ab0189019e034809300ba01a4033810d012a05e403881070246258407b40678196407c049807100d23664072814d1f8605d40338c3a81cb024c034805d203e01a407280c481e3193c2d88cad180e16642b280f315c90396131808b00cf1afc3a680691dde04e40658d99203e024c0388069081621ac03681a300ce3cba065c06901f2032c03880690ac2039407885a318d23e1c07b40e5812601a402e806904c630ec3608771179a039428b816481cb0424038826318761b043b88bcd0a2a39d427d840b0862023c24883e5007a04844b6801707fe119c2e085d90bee0d1c20086b917761c142b080270b3a31ac318901f00d2072c25d82c7029a11e4118852b17ee0acc107901704fa0c641c180e51a2a062a084c06901e2175c09c40f1812601a402e40cba03e051a049c4fb00e201a404981fb0d4e10cc203901f0816066c0e9813b035a043421281a702dd02f621281a6812713ec0348093021a1b5c0714093812613ec0388069004e07ec3538433081606b405e80f908f2032a05ec1851112061a049c4fb0d4e01a46ea810d00e20f0448381a301f203c423c80e080e301c427e809300d20424086847d030212d47688421011e1a342b580bd09b50426084807100d207ec02e41098126406c084814780d20312084c09300d202bc7778109027102f623e8c7519e610fc3b04071812601c4047905480e313ec23e8c8d0012372c63a8cdb03060424038846d052a0c0432d409380d20102038c91d05cd01a634584fd198e06cc27e85f903763c740348653073a247c270406989fa06cc0dd8f5f07ee0eec0f981f501fa3c74701803f003e005c00e8c770bf2198c0f48d8d04322bc4038830d065a0c7c0fe8e3909ba13840fd8471090e10cc3248437017a024c28a8407014207fc1018b9516ce2df45948b0b1dde051c034817f1715080e203801916ba0aec12e802b1cc22f320ffc231045e080c5ab40a1880e292c60786e71429024e601859d080e04f40e583e90896024c050884500d227944ec86e713c101a625680690d66311c551801915221fdc54240a184ee02840ff81f900322d3c4308c5e83ff07fc5ab8eef16c107fe6368b7c814307fc51b8a2b0142097428b88f7048608020ffc07f03f21cac5114093827a072c0bf809319c2095c103803104120804510863703fd082642d8637093a1d3c3b885730ac2028451b420799a214ca101c019169d080645d88d9070622b20ffc8b1114a0d1445e41fd9c06005c0dd85f9185a11b418283e883f713f42a141e9853e3c720aec495097a0bac3ae84ee82a7054c579815714cd054e0a9815d14fd077e5a481031619077628a8e74800b0014341867711cd074e000819a837b048467e41a181ce291a0b5ca4d1496169451e408181021a120b4c5b11e85053e14f8fe903a10526131807f09d23adc3cb87e8827f13fc05f8436825b147423541278a3a2462088c1bd1e5904060dc8cf117c6092405540b5853e3174055801f00aa397c72081c280a7196c0de8052813304f443b8c7d06fd00362398f530019019e036805d018a139c31885ad04c6009c61d807918d61b0435f841b0ac21dc43a680f91b32068c0a68eef0342102c09c40459dde04e2021c6630396017404c80b5018a098c0138c3b0d7a16ac77782311892317c675813900ce01ac1c2840b008a010c18b86af207e1c8407c8889076103c609c840b0865038e00080f881c301fc77440cb80fe009c774888901e102fe0c185010b7218ec2818de507861204040824103e502060c1869b03ee2ffc5eb8e6880ef0e741c340759c2a1984029c39d015500c600a8a4e800b22fc33488bc8003158403a8053024601dc2d1825d000200c4015822901c6032c5e680bf0ed21db43b787730e6e3124379874d0e0e0b1400282090566002c0fd83ab0746018c08181d5020202041898709016a1aba065c515182100c601880c4817f08a4015825d0b46074c5e64081893e126416e84130e1217ec35740779a6a0172029c053007632a4087405380ea01dc040849100a602fc04a8d3516dd014e0298110817f01d431b85611816095c05f859f0ae502fe03a814f0c6e00ec23c80830ed21dbc7a9874d093a112c6ac8d3501c1020669a817480ef01d424880310af201dc0b78b1102d205e404a81871c7a1da43938ed90b2205aa03bc081021e01d40188077012a) (ReplayFast.packedGroup 6 0xd2012ccdf06d63472007c025000603947c1802f001e34a428a808b143a28540298e430d821dc45e680ca8117000c0078d290a2a40cc017802501ca3e0c03f85011c4e05f46108f77206e1674047891b08e218bc39d85ed132a15dc34c811302161da40f98341011625447a98944811711fc731829b19b100be017800f801e281a017c00300160024694802f0a023da401685c91b7500be01280e5143a28540a08009031208ec0019033007a002c62d8d29194e1c3c01784ff085e26042aa402f831210dc0e384b3016a18ea016cd290a02389c7348f69184202fc31e8dbb053e398c3d34025801e000c0058069190e120c662802f005a022c0588025126a24cc04c89d68163120c001800b001224fc4d58a01013334a481980b9190a39640798dbf0891022e0018ffb1e4a045c71589390c7100963238a1d09be157c24180030016002403480990ee61b0c738808b004a04f40ab8fbb130635641f480bb096e250c6bc80f2813315c42b985150c5e0f844388275085e1f72016c003001201a4600809904c6154449f802c8133000c0048069126a277401686d8801f003c0348f8313c500b608b86391c55003e001800b001201a40078647190e120c26f8a1d0abe03940168151005e318c3ac862f0a2a045c43884b707c209d427f864d187e10bc47989c4805f00242d5859f146d003e072807f01360a1c36086b90ee22eec00780b11afa031c04c802e818f000c0048a1914223d4c5e681dd142502c60058a5303f228a2017c4210abe02c45dd807f0006351c01781991b5a28742808c8f1219026605882870d722eec360877100fe11c46a38199005e36b450e8bcf014e00fc04c402f8006002c0048a3514a63d4c5e681dd1481003e04d8c8d08e2285468987631a8d000e001800f0ac2292a001c00f1496014c072826301a600bc228845708b2000c1eb89471292281c62080c681a700bc228845708b2000c072807f00a6003c005894b129a294c50582631986137c210828708e224a2001ca3d000628742058bcf005d000e017840b12da114422b845900a603940058263018a23ac47d8cc309be000a063c927142900be03489e3001e00c401781591f86058c50e80a1018a02f66b181ed066e250a050c03102b228747e1813d01421f8c71a81a9003a3ac2017c05304c602f42b0800f006201fc225802f011a1ae435f874d018e11cc7758499181e3caa063c00b038228a205ec00f14950286034810d02be034a007c0e5017a11640508a1d1f06002c0078f4901161ae45dd8a49142a18a4503400f990e02f2001c00b1e92285404586c10d721bdc5dd8a491b5a18a4007800309e902f60508a1d01ca3e0c22581a100162922050c053187a03140728f830896002c5248a4d0142291c24b8517144902864a3894920a20bd4072800b14923e0c323850108b2190450a8a0718a207ba005c0690016278a03ec83b11b9002e00489df026e002c03e8a470dea417a03ec067143a04dc0048a31018a21b40b48a4c801704dc062878b040a014c005887f140d002e09b816900a6289436087050d7216ac0338a1d026e01fc3ab822b17f6002c5898a0f1be609dc20d8d9912b9014e0048a30802b2f5400f828d0156108448b8c80801303143bc800914962aac06240098012292403489e3147a01fc029801508e61cc43bb872908521584062859f0a3a40a42c082770c9602a401f8d11080e10d42db8a4c80a7031414680530b6a07240048a491e2e293403e80c51c4a28f203ec07d143a13ac3258009018a3c5c0298e250b6a189447a80e50152005c28e80c7085e316c1f18a0709560544443407d818a01f4054803f00a616d40048bcf149202666be80a080a7002452480c5086e0a4478b800909a6014c326852f02d5014e21b84d3054e08f41488f17052e31bc30180ab002e17442b3870f07d1002606280670012042450e8053194200c404c828d17aa1de4055801f007e06640dc8a1508f202f4203843701be385c27c807f14aa1cac52240df88f21d1c3a88bbb0d86049473e83310006384c12640bd886a014e14680ab17aa005c029842f099e0f8c1f28cc5199d014e084806900ce28742db8dcb00a6027c0188009051a02ac0dc8f49142a2f5400b87790866101c06f80bd0c6213b443d863f181a17bc1f440bd94aa02f452240df851a02ac0dc8bd5003e005c00e8067031e064c1368917049a320c1b1836707f23a2461180de813f0a3405581b917aa005c3bc85b7011e044403384f30ce2417c14a8cf31b6a0fa40c685c306da09b43fe40098212027c78b84f308fa39cc0048bd5198a005c1fc8db51b760fa204fc069013e32644f3409f821200c403489e50ac2019c50e828d0ef202ac4f081b907ae109450a8083013d04260a780c481ff33e417240f38c3e2fb2072c06913c5031e325812680d3031c0cf80691461031e03481970b8a074a01ac035148d01a651280c700d203fc21940c7818e0a9c11d8069182a00ec6058863194e26f44fe840b0a5e03945028a0d04564102072ca39054e08ec16c822d0f81031e0348c1501a6073c0e985ab0dea031c01d8c1b10c6287438e813280d301a409a803100e30a7c62e8569137a377a034c237006b28e40628069146201c44f1816300fe0d0c5ea8779051a00fc51e80ab033240dc5258561073210943b48d17006a)))) (q (q (ReplayFast.packedGroup 6 0x77c02c802f1fde2e340a9807b00ca31e203dcb4b166635545a040798052141c21b406f800236f415e406d800206a401482911b7a10dc28384ab09be01a400e80a31c0e091c78c406997aa0002032c0030d721afc39386ed03b2040c6c88ed91605018628e8b3e80bb000414981b70155016e3698000808b16ac5b8404180ce0102021c2310f61010660c905b181500e61188a74806b040400040338002104401b8c34806306ec236402f953a2a346aa8aa8805300040dc8d2e80270c5453c400f8aa213da006c08f076a0202003c2631345000600080070082003460a810c801b001c000804108b2003c006801300f600ba009c00708b2003c009803901f1004e0038c9d000640d409c8e9f024500360038459001e01fc64e8003206a04e40238c5b080e019c0f38ec300f2068c7aa80f880030034086800101f2001c0bc810f17b201742d58013000608c401485b1024608ec12e865d113209c407b4029800e00340868179021e2f6402e806d075a18c432a81228027001c5ec805d0b56000407c8179021e39e407b8eab034611e40918517103213942768c4f00d90036248807f002600a476a80f9006204e4208803300ce3e0403c800d00d900ce030810f02b207e40d5403181f2001c7e98453013a048a014c013054e001c001802f005205c409c4029808e1024014810f1c161af46248beb024500a6033831c8027004c03f8007021e0174033826300f211cc0148fd30822264c6308139089614541eb8423092e3774036903f01f100a6033807900ba098c003800318f21b0435f87710e9a00a40368d41199624f2014c02f207e101c021401380ba21b4131806d001e112c073807919ce00ba007c007007a264c6ac80450005001e02d80410062001c0078002800f041c01a80610066001c0338119020600a4017806d0026193c2188407081604e402380650d661adc35d87051c16043401d86d701e2017413b82310b560ac441783a10d4500d60038061005e00cc03381070206055408c8035080e10c40618068806b01840038067020e040c08c84ed0b521e92019c107006200bc2da805d001e000c01785b102060554036886d037e3dc4086844b0dd623b464a8c470069003e007800709f23372007c107001e318428a8993089610440038067044a01b40878033191a03e2034c4f900ce004c318837300b900c60188006801f04f40af8d090219001e03c802f001e016c188800680bf0a3c82c8c92800f001c09c400f800e04e4003805f005e01bc205903f1a4e11cc02d810700d20174036800f0b0e0432007c5af046200a4205815f1c92021c22588ff0d821c14356800f024619f4759406f80061f8409c405f80b60102003c02f00be112c02d8041020e0484239806f0006022c03684e701260174003810f1c92043401d8ca919fa3232049c05f005e01bc001808b00b60882045c10700b60104225808b00ba30f40878eff1a6a0432045c5b10896001c768810e800f016c0208107000e1b7477f81a3021a1d240b980f680df016c017805f18c217cc22d845e80d313942738e4f00d9017e017810700b6017c034810d11da302c60c8c3d0a2a095c09e806d05820102034c05f1326000c1f5831d0089017e4c980030052011c02d8041021e046423984e9020610244c9800300ca1e9435986bb192a382c0868b750b56302c07b827300b9016e02d813900be14040348c61000601bc2048047020e024c04c88ed0219017e083805b027201a4630805b0006022c02f8433080e043402380999ade043a02fcc6100de00ec476805f183202cc320408b8116306c086408b80de3b0c02240698116140404c8993000601a402d803b021a041c09c8cc9021d01a602d808b00d201bc27f809907c610bc2b4821e813301bc049c0af01661742045c05b00de10dc2da843308220f7c001808b023231ec022810c811701bc2198411086e16d4001805b020e04e402e8eef0462043460d810f0476402202dc40b00d201bc0458093002e016c1f28d5d199e14941fe409392da0ffc20088fb0a4a03ea045c51100d2102c1f083e3060a005c1ff877b179e022c0878003000e01f2045c06f00d200e203ec105000501be03e810f020e03e4037810d02a2255c091407d81f2048c24881cb0b9603ba034c47d191a00ba029c02703e10116022805c805f00bc09140358a2a15ba018c067021d00be071810d0b9603e2009c4f900d9003e73a8d590a2a005c7a785588007000c062400b83522412001c0690006278a004c29f18ba02d4055801f00aa38b465d4003801e022c018800900a600bc52585a30ac209dc03f800300fa07e40058a2314520f5c211851d002500be0078031005e0d0c0ac80351f8501f603e8e748013000c0048e8107d10026007808b006201fc001800b0a2a024c2108cc50abe15b426980a9015601d4294801d002e00fc02b805503320f8c2038dbf0892026405080b10b3a023c217800904c615c43b48a4900fe3bac4a28a4301e626640a48a1c8013002c0048a35146e341451740b1801210dc2728505143a28c40ac82631d6e0d2435f862f0dda076a050c00b001216e40b58a48813318042f3861105de330a049c00f005e002c20f8305184a123c19b80928117000c005829f191a1e2c62e82a1016a005c00f8c3d07d21c3c6ca4035814202f450e402f801e) (q (ReplayFast.packedGroup 6 0x2a1c75a80030476001474f8aa2800b00440008a9912ce3ad4001802b002a1024549822b12c632346148c3d20a231741509037053e15a46778aa5077e007c2cb859b004a145c3878005118210bc25f4015802200044b38eb500062a4c7b98aa3016a3232006c00118321a7c0068015009a00cc20880f505f900560088003047600540a0802902361ec200ac01100262cf43118b30801b000460c8edd0006010c71380150136052c011800d170a35c45ad400d80023b74001800d1d06268406789ce801b004471380bf00023b740018bcf080e389c0478501191a313c614905118ba0a8467782f5007e00346368b688047004400089af16de2bec22c802c802b0044000808f047600a400a8b71023640dc5be88f50045010e0088003008601540a680291356005202ac01116f22e446b88b62802b004400083430476072c34f8029002a26a44d68b71135e2dec08d827710b202a4055846300ae01540d783b5061a21541c283af034a1c8429086fb10ba05842bc852e8087004411d80430052046c5a880cd04ea214200ac011000200a408d823b002a0a644294043829a052c5c34015802208ec014811b002a214a014c0110476010c00140158002004411d8b7102360a7c5be852f00450046000806f00d20a9c11e806700be1a7c008802905222bc4000803d17aa00542b6856b003a107c0414029800201bc7c2805f00ba019c6de800300f2274a008c00100da01bc7c2805f00ce36f4001807b00ca004404082b717410046000805f00da0044042802910ea36f4001802703822d72040c00108e6004403f8dbd1dd2000a032c001002201fc0148dbd00062e4c5938065173901ee036806f1f0a0174033801100522ca45d18ba716162e7c23d84e70c6217c45f8406d800201bc7c2805d00d20a9c11e82910a0202044e78d5f05ea01b45ea80150ada00bc03d8017083e0fa439d84b0810300040378bcf080e389c2ce85011f0a017c5ea8015007e015420f8c2100f600042b080111b7a000c0138029112209ac764808d18c61ae431987271a222e5a03dc0011b7a0f044b58c7080df0004008807f005236f4001805f00de2c440408b3d1dd2006423c847b0c922d0c03d8b44810734b481085f51a5101ee0008011010a01ea040c06f00ba2d1a03dc09f194101be037800100be00a40e88b951652000401481d11b7a000c00880270282021c35e8c491b3a2d9a037c01100be0ba40008dbd00060044013806f02820342037c0011b7a000c0148e9f163101b60be83c480cb11e47744011800236f4001801100ce01742698d351f0a0194550806f154501a65d7800080bb2aac000401180021de400080110522017403480c30a5e04b403d4011800201a4061807b00da34d40148dbd14da004454d407b9a6a2a8a034c0691a6a2a82036cd3500d201746508aa080d3017477b8d35153234d453c807b1a6a108c1eb806d08f6020c02e819d153e3c5c21b8aa509ca000425d802903a201a4551855f0c96132203dc0011a6a01b404184bb005229e414681d117aa02ac551801f00aa3ccc0e18f01152d01b669a802914dd01a60008029051a2f54055801f00aa0e5c12a404b8b3e012a02ec00100d216d402e8d351b7a2a8c2ce80030ac201b2034c5b700cb34d4552405f89a6000202ecd3515420004088805d08fa16dc4888d35013d01760008779000216d469a8dbd000601745538a9b1d3e2a2202ec0011a6a16d40148dbd000601745368a731d3e29aa02ecaa3002311e404180110005014e33c868100a61a0c33d890880a71a044858689125900be22b85da805300041538bd5003e3f9c08e828d015606a43bc819f005e16dc78b802900ca0a446de8003086e139402e806900be2a640298b9280d32d1453c805388e6014a02fc0011b7a000c204829100ca00bc78b85b7033e0a343bc80ab03520a9c5ea801f1fce047402e843709ca00fc014805f154239ec3a58c491ff1017e0ad8409004e09ac4698a710a92130202ec001054e08f46de800313862d0c5c88a9f077210241358d4514e1016e02e805b105a152441f405d908620bc29b884080b714c429e882a805f0004014802f0b6a31bc00f805e805f016c017404b88123432017c0010ef2000401480690a0e0a446de80030a5e00bc5d28ba716922e845cb84e908e6011c204851d0f3a1caa017c001052214bc01480690a0e00bc5a28ba3172641a43c8402f800200a401780690a0e167402e865f1b7a000c03d8b951722192c2b084e70c622484025806c80f700040328291005e023c02e8dbd000600a403c830b00d2141c32f82b7173e139c31888050c8617941de868480f326ec4e382b7139d01a60008029005e134c2ce86471dc2137c2af82911fe201a46de800300f201b45a28b93081214746e887f3161210bc1f74079800236f40018aa3172a2d1c0138cc914b22c2c792889080db0004269806d00df0adc54c406d8002134c15b8df316b901a60008dbd00062e945d38aa500fe134c34f8b970a3a1cf477484c30ff501960008055036a029a017c2a7047a00046978001005e2f5400081a900520a446de80a31e3210dc283888109bd00be000806d035206d40cc805d0052197c148806f04ae01e426f8ee1086e3fc42728069002e00bc1f489810a1639b46dd85bd0cce0c2c19188110cc900be0008dbd0006) (ReplayFast.packedGroup 6 0x95c005844b18c208ec2dc86630b3a101c00180250b7e18ac30f856d084211c401484810c4e03043b280d7004600440168b8517222dc450d8b94805b00440168b4716fa2e2c0288b66805b1584025851d00320e3445788a30e2a2382012c011000210cc2058437011e002447a8513001e001413a8c19001a002c630823b0b72198c0018d2d00ea03a408c80ff1bfe06440128421025604bc055802304ee36442b0804b0081009600881190476000c12382450046364401680250f762cea012c0110006364411d8637004a2c6c03088ae805b239c470857f113d009600880031b2208ec31b8351163601844514023804a20c4412835110450036033804f137200d46968190800b10cc205800f0016318400180230009002e0008c3903763b7a002c011000209c41a1800f0866002421b840b11ea144c630823b0b72198c04780050016006c01685bf0c3e15b421080290c4e1234060800d004a2f5c0758fed0d4100360088c61047610cc205800d0fae1f0c3ec837507161c543e0402d8002000c696807500660464012c8331052209c41284bd066a186a00dc0110002003c2198009086e102c47a851318c208ec0478003009e34b40198ee4801700041388433001e002421b840b11ea144c0478c61000618ac6968052800b00040088009086610dc2dc83c3001604fc033827104ae003c630840b080e000c00d81f7027a05ec0de8421048a02a401f8c4b0009006e0088001001210cc21b85b90786002c09f8067001e102c5eb800d06ee05ec0168024801f0044000843318c2002421b85b9011e102c00188ed1a520fa400b9013014e02a414c800f04ea090c1228421014a008c00d80671abe06a402681e100190136008830d0792072c11d866303ee0dd41bb832f0d1e01343eb8055070622a4453815d1165015645b88b502ba22fa026c8ab119e0e0c45c401b80a6000a007c0110002003c2198009086e102c47a8c610476081c001400f802200041f4801701520a640539013003634a44768433001210dc20588f50a2631842dc808f06421a6c349805d00aa003c1bd8249009a18ac210860b0bb21214008840b205a0012026c0010006357c026400f8022003a02ec32d094d015600884370b721a4c34d800300ba015400081a903ee0bec0ca405d802210dc2dc869306421774347869b0476198c001834300ba072c09f80690fb600446688893112a1c2c44e4069802208ec4108837107220d424a906c80bb000c026c0330099015601987a2805b00041c78f450d420e7c0554029888233ec22f402582422622004c01118c208ec0008025001200a42698c3d18c20004008869f18520e1c001802d19a21f343ea87d90f9619bc25e8ba4805b00b4000404980220512004c001008600a40128c61189e134c0248055000200440328d2908ba240c81d800300ba01a42a9800907a101a6008823116fd0176008805d16fe2a947778b9680bb0004008855300ba1992032c0010d8a01dc055405d871e3a9a016cef5005901560008c610006010c269805380660464026c01100f9012600080250052012402680b5096501360008c610006010c2698c550066321c024802508960132019c033002225647778040809b000c0268a7914de298c36e8aa0809b046475f879e8093321c0008025005210dc0168001011e12943208caf06120c0c0e1404380e20002020cd1b167900a62b48001084200a42828025016900ce67a8a78805300040128029085e0f941f08017007a02a42c58421094204842838e3519f900a60008029005b3d6c1f44029804a00a428384a1191900a6000802518520e1c6604025800201c4008802509f236640148ef518c200b401e845508ba0f94217803301aa035c11d8001136a0004008806703760a8427c804100020cbc10e8cbd05460c2a020c38f07a60bdc65e9011198100ce21784f91dea019c1668359002200040dd82a120c608fc60b8f9b197a024421084cf014d00b600884f900523bd4279806718c221d40c7823b10ae10bc2a24029802213cc0338c61000623b4694818f0c1200a2012cd9900ce318401288ed1a522c54016402599ce0094663886e804b00040388011000231840338041137e3fb41e88d99004a0f7401980431d720d841b780d900423472021cc611b3200cc22e804108aa32e4000806700922ce446b804280930044000808f071e0f4c17b8043853e0122020c00118c23664019845d1dea010c4818041009a014c2a985890b1e195c57580aa809b00441318b7e80832a9400880430082019c02680128087010463080250816112c0338003008600dc53c804d802231840018a9f152613b41d680548087000c01b80271b32019c021804d10ee21e435f874d00ba21b4588405d804e11e4169849d0d0619fc675404d9b32019c760804c80ab08c445c404d86aa1af46248cd31721010e0088d9900ce1a1c1aa86bf0e9a2de40338dd700222cda020c01118c208ea01bc011172e2dfc6b68aa48067019c020802d90ea063c0088003005308ec66887b0804b00446cc806718c230441f283e110d610c411d803d1dea023c43788750191008e1188072803f00040088767006e013408a830717a500560088409008e01fc2eb8b1d1eaa2dea006cc19000a0004008800d163a26445918b191d6a096c6b68002800b00440008a9912ce))) (q (ReplayFast.packedGroup 6 0x1f2c1ed87c91816072c00780190f8a0e940088c1509fe04643e681d50f41006600786630396012c0208031009a1e8419387c108761f5430e84ae8023004c0148003046200146128cff0fae001c1ed87c90b560b2c2178d4b0f99003e0e5804f005e1f12003c03b00460f8a000c00100260122000c00b0026000c00080070052072c08c80510f41001e00380010016004c0018027000a309400786b30d76382470e8018801f000411e80130006009c0028bdd005a00d402b800f1bd21c0a003c001002640d4029400180b2001c62d84070026000c013800101fa3bb40354001800e3dbc01e84590f12004c62d8407206a002c00180050022062406e80db05c6008405b85190b92142c0004011802205044c7401184c6312c02380110fbe2e12003c00b0026000c04280050a2a098c61d8007008a1b043b886ad1dde006c2d58f03006e2e5462f855f0b6209dc2ca899d00aa146c203855a80b30164009800304c63bbc00d8b0280b3004c0018c3b0d7a3124131800b004e001428a81030fce018c023801b16b9011642f8c3a802300440224001812e000202bc01105750156008820a80a700440e6405180222562027c0110751013600889b680970e3c00040418022329201fd037000100e60758000806b00444d74033853e0002018c011079900be00883d0805b00445b84029802208ea00cc01116a5005e0548000801f0164000400d80222df2005c001001a002c00b8ed10b3a30f4007840709a6306c04a81790026000c0028515003e009400c8b03170a2e444b08b5c8033000400285150026000c00584d3001e101c00b8c3d001a3b442ce8c1b003e009404a817900ce00645cf8b8b17462c2c21189610e2e0fca012c01116e200645be401f8022334200bc0010022002c00780670026003411d8c191836025400188df00ca005c21b90370b71005e0088643085e07ac3338b7f0b5605b411888e4801f0044000800b001a306c7b081791832019c21984351e2a14140f281bd195e16e2006c0010016019c002800d086614140328017054217a400740178022002c00684330a0a16e421a400d8022004c001800d002e08c454940199c323b6200bc40b0026000c0068a990022004c11d80010022002c0098003001a2a4c2d580671542102c34f87d30f9610bc3e684bd00321f645518c3d00c9002e000801f0016102c0098003167a2cc474f8071168d005600080310d3d002e00880010026000c0068005086a005400b803b0152002c11d858d201a29dc20488c30a3a317453e40158022004c11d8001004a016400280570e1e0f8c2f98433086a004c001800d05f239b421084a1004629dc53d84091186147453e85b1002a29fc31888c8804700440008433000a17cc73684210942110460c8ccf184a008c0558029091e0a7c0bb4029800a17cc736842108823aac22f4023899e008a012c001000a0f8c2f98433014e39b421084cf0942007c60c8ccf004704ac2e6401f8026000c0068a78802b1a5c25489028027104400f400d801a3bbc008800d07d6009c59b801316fa334474940138002019c0028c3d05420194007c70f02520002006c001001a003c2698b94801f0044006800f010a00540098b3d0037000420588eb004e001428a85ab01121b0462f877104ee3c0c056855f014a108200ac001004e001428a8067187a0a842698065172e1c3c2d7826301121b0462f877104ee3c0c2af859a801f00440008b7d057617a45b8400d8022000400684d316e100360028515000d002e008803880130044549400580020044002801b09f21414007800b18c208ec00484d3001a11bc190869d0d2a008c6948a8305ea0bc400a83c71d56302c5b781c30156090c1a5401580020044002801b0a0a13e40078c6104760024269800d08de002c0118d2908ba115430084351356144c66184211e4600440048c6100062a4c5be80150575008e00880030232256402d401b80020044007800b18c208ec00484d3001a0014001846f11be0c8477a8bff2076304c30685e507d2016c2df801712b2029c0548e3503ca0e041ca827501d9003e000801118c208ec00484d3001a00142178c1107ca0f8401e800f1dea21a2007c0030a0a014a006c0011ed6211c297400b800200446308003047600242698005000208c43e7800b085e23d43e385350fa1002e11887cf06b20b2c2d385af0a622e9c5b387d10d3a3dac1544005800200440048c61000610cc21b840b11ea001411f800b0462364a005c011134e26c474f899a800b00440008c61001210cc205843711ea001460580490476002c00687bd04c62a2c8208a84801b145c12e88968017002c630800518160124033801a801700040088c61001210cc2058437011e23d4007800b000a302c02485130476000c006842108e2008c28b889704d22a4a011c01115022d3c0708b56801b0004008856d005e34b403a800d004636ac28b8a8116ae2d4c03f8d1e8047232c46d84bd119900360088a9515fa2e045c1867516a90016630804900220004219840b086e023c00488f50a26003c00282751832003409e844b18c208ec2dc86630046072c0b38c1b02f206f468c8421048e091405480ab00ae06c40f18d5f061a0804008851716a22d8c5ad8b6703ae2d92011c001002210cc2058437011e002447a8513001e001413a8c19027a) (q (ReplayFast.packedGroup 3 0x92000c00b00020022005c00f0002017c54c8013000600a411880110f92002c0078001150e3a7c01f8aa28023003c0098003046200a4000800507b61f1c02f84091531002e0098003046200a4225800b0f7a003c000893080170d0c0098003046200a400581cb002200e408c8fed023e03043e2830d065a0c7c1d687d5038a1f02008c00b0026000c01482310f42003c0008a8719ea017c015803d129e2a6400e8e93002e00cc551400f8026000c11880290016072c0028c0b1832017c182800707b600543e487cb001e0d0c1e3837502321f043d083130e1a10ea007c0130052000c118800b000a0c1402f8007002a) (ReplayFast.packedGroup 1 0x1000a010c00140058002101c00340038026000c005805f000a1454006859f003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21732 : (runProg 6 (evenMask 217) (s21732,get4 s21732 0) p21732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h52 h54 h72 h82 h85 h98 h102 h103 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s21732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4885 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z6752,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1814 u97 97) u103 103),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5180,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,(R Z6947 u82 82),Z1167,Z1167⟩,(R u101 Z2310 101),Z3279⟩,⟨⟨Z570,Z5733,Z570,Z570⟩,⟨(R u91 Z1388 91),(R (R Z7241 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u104 Z2476 104),Z3546⟩,⟨⟨Z712,Z6162,Z712,Z712⟩,⟨Z1552,Z7673,Z1552,Z1552⟩,Z2827,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4937,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),(R Z6795 u82 82),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u121 Z3137 121)⟩,⟨⟨Z326,Z5340,Z326,Z326⟩,⟨Z1193,(R (R Z7017 u44 44) u108 108),Z1193,Z1193⟩,Z2356,Z3313⟩,⟨⟨(R Z617 u108 108),Z5852,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z7346 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2604 52),Z3614⟩,⟨⟨Z732,(R (R (R Z6376 u44 44) u82 82) u108 108),Z732,Z732⟩,⟨Z1606,(R (R Z7822 u44 44) u108 108),Z1606,Z1606⟩,(R u54 Z2861 54),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5043,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z6851,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u121 Z2096 121),(R Z3206 u118 118)⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R Z1252 u72 72),(R Z7083 u82 82),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2392,Z3378⟩,⟨⟨Z673,Z5986,Z673,Z673⟩,⟨Z1496,Z7460,Z1496,Z1496⟩,(R u52 Z2656 52),Z3716⟩,⟨⟨Z772,(R (R Z6631 u44 44) u108 108),Z772,Z772⟩,Z1646,(R u121 Z2932 121),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5085,Z141,Z141⟩,⟨(R u54 Z1110 54),(R Z6903 u82 82),(R u54 Z1110 54),(R u54 Z1110 54)⟩,Z2170,Z3263⟩,⟨⟨Z511,Z5410,Z511,Z511⟩,⟨Z1345,Z7173,Z1345,Z1345⟩,(R Z2433 u103 103),Z3445⟩,⟨⟨Z690,(R (R Z6073 u44 44) u108 108),Z690,Z690⟩,⟨Z1528,(R Z7537 u82 82),Z1528,Z1528⟩,(R u54 (R u37 Z2703 37) 54),Z3762⟩,⟨⟨Z804,Z6722,Z804,Z804⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u57 Z2954 57),(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4890 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,Z6758,Z906,Z906⟩,(R u52 Z1828 52),(R Z3075 u44 44)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5187,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1172 u21 21),(R Z6953 u82 82),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u101 Z2317 101),Z3283⟩,⟨⟨(R Z588 u44 44),Z5747,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z7273 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2516 121),Z3563⟩,⟨⟨Z716,(R Z6238 u82 82),Z716,Z716⟩,⟨(R u27 Z1560 27),(R (R Z7713 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2834,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4945,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R Z6801 u82 82),Z1001,Z1001⟩,(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5355,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1210,Z7036,Z1210,Z1210⟩,Z2367,Z3319⟩,⟨⟨Z644,Z5863,Z644,Z644⟩,⟨(R u91 Z1428 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2641 u116 116),Z3644⟩,⟨⟨Z752,(R (R Z6465 u44 44) u108 108),Z752,Z752⟩,⟨Z1622,Z7835,Z1622,Z1622⟩,(R u54 (R u52 Z2870 52) 54),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5066,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1083 85),(R (R Z6864 u44 44) u108 108),(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R Z2112 u97 97),Z3211⟩,⟨⟨Z481,Z5380,Z481,Z481⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7109,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2406,Z3385⟩,⟨⟨Z678,(R (R Z6004 u44 44) u108 108),Z678,Z678⟩,⟨Z1503,(R (R Z7473 u44 44) u108 108),Z1503,Z1503⟩,(R u52 Z2660 52),Z3743⟩,⟨⟨Z776,(R (R Z6645 u44 44) u108 108),Z776,Z776⟩,Z1651,(R u121 Z2936 121),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5100,Z165,Z165⟩,⟨(R u54 Z1114 54),Z6917,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R Z2217 u108 108),Z3267⟩,⟨⟨(R u91 Z541 91),Z5431,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1358 u82 82),Z7182,(R Z1358 u82 82),(R Z1358 u82 82)⟩,Z2439,Z3469⟩,⟨⟨Z700,Z6082,Z700,Z700⟩,⟨Z1534,(R (R (R Z7551 u44 44) u82 82) u108 108),Z1534,Z1534⟩,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨⟨Z816,Z6731,Z816,Z816⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R u121 Z2975 121),(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4896 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z6767,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u104 (R u98 Z1857 98) 104),(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5297,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1180,Z6973,Z1180,Z1180⟩,Z2329,Z3299⟩,⟨⟨Z602,Z5776,Z602,Z602⟩,⟨(R u27 Z1396 27),(R (R Z7300 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u121 Z2529 121),Z3575⟩,⟨⟨Z720,(R (R Z6268 u44 44) u108 108),Z720,Z720⟩,⟨(R u91 Z1585 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2847,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4950,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z1008 52),(R (R Z6822 u44 44) u108 108),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u54 Z3172 54)⟩,⟨⟨(R u1 Z411 1),Z5361,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1226 u8 8),(R Z7054 u82 82),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R Z2376 u102 102),Z3351⟩,⟨⟨Z660,Z5871,Z660,Z660⟩,⟨Z1447,(R (R (R Z7404 u44 44) u82 82) u108 108),Z1447,Z1447⟩,(R u52 Z2648 52),Z3663⟩,⟨⟨Z758,Z6488,Z758,Z758⟩,Z1629,(R u104 Z2893 104),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5073,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6873,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u98 Z2148 98),Z3246⟩,⟨⟨Z486,Z5402,Z486,Z486⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7119,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2414,Z3412⟩,⟨⟨Z682,Z6024,Z682,Z682⟩,⟨Z1507,(R (R (R Z7505 u44 44) u82 82) u108 108),Z1507,Z1507⟩,(R u52 Z2664 52),Z3749⟩,⟨⟨Z787,(R (R Z6651 u44 44) u108 108),Z787,Z787⟩,Z1656,(R u121 Z2941 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5151,Z181,Z181⟩,⟨(R u85 Z1129 85),Z6926,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2276,Z3271⟩,⟨⟨(R u91 Z550 91),Z5443,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z7196,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2460 u40 40) u44 44),Z3489⟩,⟨⟨Z704,Z6106,Z704,Z704⟩,⟨Z1540,(R (R Z7653 u44 44) u108 108),Z1540,Z1540⟩,(R u54 (R Z2776 u38 38) 54),Z3816⟩,⟨⟨Z826,Z6737,Z826,Z826⟩,Z1787,(R u121 Z2979 121),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4902 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z6777,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1883 37),(R u57 Z3112 57)⟩,⟨⟨Z300,Z5323,Z300,Z300⟩,⟨(R u85 Z1186 85),(R (R Z7002 u44 44) u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2351 u38 38),Z3305⟩,⟨⟨(R Z613 u108 108),Z5846,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1401 27),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R (R Z2589 u82 82) u116 116) u118 118),Z3596⟩,⟨⟨Z724,(R Z6354 u82 82),Z724,Z724⟩,⟨(R u91 Z1592 91),Z7785,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2857 u103 103),(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4964,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z6832 u44 44) u108 108),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3194⟩,⟨⟨(R u65 Z437 65),Z5366,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1240,(R (R Z7061 u44 44) u108 108),Z1240,Z1240⟩,(R Z2381 u102 102),Z3372⟩,⟨⟨(R Z669 u69 69),Z5964,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1482 85),Z7428,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u52 Z2652 52),Z3670⟩,⟨⟨Z765,(R (R Z6574 u44 44) u108 108),Z765,Z765⟩,Z1641,(R (R Z2907 u116 116) u118 118),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z6892,Z1106,Z1106⟩,(R u98 Z2161 98),Z3258⟩,⟨⟨Z506,Z5406,Z506,Z506⟩,⟨Z1324,(R (R Z7152 u44 44) u108 108),Z1324,Z1324⟩,Z2424,Z3420⟩,⟨⟨Z686,Z6042,Z686,Z686⟩,⟨Z1513,(R Z7513 u82 82),Z1513,Z1513⟩,(R u52 Z2669 52),Z3756⟩,⟨⟨(R Z799 u8 8),Z6715,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2945 121),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5171,Z191,Z191⟩,⟨Z1154,(R (R Z6939 u44 44) u108 108),Z1154,Z1154⟩,(R u37 Z2285 37),Z3275⟩,⟨⟨(R u91 Z558 91),Z5496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z7229,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u104 Z2469 104),Z3496⟩,⟨⟨Z708,(R (R Z6141 u44 44) u108 108),Z708,Z708⟩,⟨Z1547,(R (R Z7667 u44 44) u108 108),Z1547,Z1547⟩,Z2806,Z3822⟩,⟨⟨Z830,Z6746,Z830,Z830⟩,Z1800,(R u57 (R u27 Z3003 27) 57),(R (R Z4866 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4886 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,Z6753,Z901,Z901⟩,(R Z1815 u97 97),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5183,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,(R Z6948 u82 82),Z1168,Z1168⟩,(R u101 Z2311 101),Z3280⟩,⟨⟨Z576,Z5734,Z576,Z576⟩,⟨(R u91 Z1389 91),(R (R Z7258 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2477,Z3547⟩,⟨⟨Z713,Z6190,Z713,Z713⟩,⟨(R u27 Z1554 27),Z7680,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2829,Z3854⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4939,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z989,(R Z6797 u82 82),Z989,Z989⟩,(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨Z343,Z5347,Z343,Z343⟩,⟨Z1194,(R (R Z7020 u44 44) u108 108),Z1194,Z1194⟩,Z2361,Z3314⟩,⟨⟨Z640,Z5853,Z640,Z640⟩,⟨(R u91 Z1425 91),(R (R Z7363 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2606,Z3615⟩,⟨⟨Z733,(R Z6394 u82 82),Z733,Z733⟩,⟨Z1614,(R (R Z7825 u44 44) u108 108),Z1614,Z1614⟩,(R u54 Z2863 54),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5047,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1070 85),Z6854,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u121 Z2100 121),(R Z3208 u118 118)⟩,⟨⟨Z471,Z5377,Z471,Z471⟩,⟨(R Z1253 u72 72),(R Z7086 u82 82),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2394,Z3380⟩,⟨⟨Z675,Z5988,Z675,Z675⟩,⟨Z1500,(R (R Z7468 u44 44) u108 108),Z1500,Z1500⟩,(R u52 Z2657 52),Z3718⟩,⟨⟨Z773,(R (R Z6632 u44 44) u108 108),Z773,Z773⟩,Z1648,(R u121 Z2933 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5089,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u54 Z1111 54),(R (R Z6910 u44 44) u108 108),(R u54 Z1111 54),(R u54 Z1111 54)⟩,Z2188,Z3264⟩,⟨⟨(R u27 Z518 27),Z5412,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1352,Z7176,Z1352,Z1352⟩,(R Z2434 u103 103),Z3446⟩,⟨⟨Z691,(R (R Z6074 u44 44) u108 108),Z691,Z691⟩,⟨Z1529,(R (R (R Z7546 u44 44) u82 82) u108 108),Z1529,Z1529⟩,(R u37 Z2712 37),Z3763⟩,⟨⟨Z806,(R (R Z6724 u44 44) u108 108),Z806,Z806⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u57 Z2956 57),(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4891 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z6759,Z908,Z908⟩,(R u104 (R u98 Z1845 98) 104),Z3091⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5193,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R Z6957 u82 82),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2320 101),Z3284⟩,⟨⟨Z592,Z5748,Z592,Z592⟩,⟨(R u91 Z1393 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2519 121),Z3564⟩,⟨⟨Z717,Z6245,Z717,Z717⟩,⟨(R u27 Z1566 27),(R (R Z7716 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2836,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1002 52),(R Z6804 u82 82),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z1973 37),(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5356,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1223,Z7041,Z1223,Z1223⟩,Z2368,Z3321⟩,⟨⟨Z648,Z5865,Z648,Z648⟩,⟨(R u91 Z1429 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2642 u116 116),Z3645⟩,⟨⟨Z753,(R (R Z6466 u44 44) u108 108),Z753,Z753⟩,⟨Z1623,Z7842,Z1623,Z1623⟩,(R u54 (R u52 Z2872 52) 54),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5070,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1086 85),(R (R Z6867 u44 44) u108 108),(R u85 Z1086 85),(R u85 Z1086 85)⟩,Z2117,Z3219⟩,⟨⟨Z482,Z5391,Z482,Z482⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7111 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2409,Z3386⟩,⟨⟨Z679,Z6010,Z679,Z679⟩,⟨Z1504,Z7488,Z1504,Z1504⟩,(R u52 Z2661 52),Z3745⟩,⟨⟨Z777,(R (R Z6646 u44 44) u108 108),Z777,Z777⟩,Z1652,(R u121 Z2938 121),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5115,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u54 Z1115 54),(R Z6918 u82 82),(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R Z2219 u108 108),Z3268⟩,⟨⟨(R u91 Z544 91),Z5432,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),Z7190,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2445,Z3470⟩,⟨⟨Z701,Z6094,Z701,Z701⟩,⟨Z1535,(R Z7555 u82 82),Z1535,Z1535⟩,(R u101 (R u85 Z2745 85) 101),Z3811⟩,⟨⟨Z819,Z6732,Z819,Z819⟩,Z1765,(R u121 Z2976 121),(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4898 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z6770,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1879 37),(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5314,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1182,(R (R Z6975 u44 44) u108 108),Z1182,Z1182⟩,Z2335,Z3301⟩,⟨⟨Z603,Z5779,Z603,Z603⟩,⟨(R u27 Z1397 27),Z7301,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2537 u97 97),Z3579⟩,⟨⟨Z721,(R Z6294 u82 82),Z721,Z721⟩,⟨(R u91 Z1586 91),(R (R Z7777 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2853 u103 103),Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4951,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z6823,Z1021,Z1021⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u54 Z3173 54)⟩,⟨⟨(R u1 Z415 1),Z5362,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1227 u8 8),Z7056,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2377 u102 102),Z3352⟩,⟨⟨(R Z665 u69 69),Z5954,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u21 21),(R Z7410 u82 82),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u52 Z2649 52),Z3665⟩,⟨⟨Z759,Z6498,Z759,Z759⟩,Z1634,Z2894,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5074,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6876,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2150,Z3247⟩,⟨⟨Z496,Z5403,Z496,Z496⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7121 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2415,Z3413⟩,⟨⟨Z683,Z6030,Z683,Z683⟩,⟨Z1508,(R Z7506 u82 82),Z1508,Z1508⟩,(R u52 Z2665 52),Z3750⟩,⟨⟨Z789,(R (R Z6652 u44 44) u108 108),Z789,Z789⟩,Z1657,(R u121 Z2942 121),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5152,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1135,Z6930,Z1135,Z1135⟩,(R u37 Z2278 37),Z3272⟩,⟨⟨(R u91 Z554 91),Z5460,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z7201,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u104 Z2463 104),Z3491⟩,⟨⟨Z705,(R Z6114 u82 82),Z705,Z705⟩,⟨Z1542,Z7654,Z1542,Z1542⟩,(R u54 (R Z2777 u38 38) 54),Z3817⟩,⟨⟨(R Z827 u72 72),Z6739,(R Z827 u72 72),(R Z827 u72 72)⟩,Z1788,(R u121 Z2980 121),(R (R Z4863 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4903 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z6784,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1885 37),(R u57 Z3118 57)⟩,⟨⟨(R Z322 u8 8),Z5325,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1188 85),Z7003,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2353 u38 38),Z3308⟩,⟨⟨(R Z614 u108 108),Z5847,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),Z7334,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2594,Z3603⟩,⟨⟨Z726,(R Z6356 u82 82),Z726,Z726⟩,⟨(R u91 Z1596 91),Z7789,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2858 u103 103),Z4255⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4988,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1038 u82 82) u116 116),Z6833,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u57 Z2067 57),Z3200⟩,⟨⟨(R u65 Z441 65),Z5367,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),Z7066,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2382,Z3373⟩,⟨⟨(R Z670 u69 69),(R Z5974 u82 82),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1483,(R (R Z7437 u44 44) u108 108),Z1483,Z1483⟩,(R u52 Z2653 52),Z3708⟩,⟨⟨Z768,(R (R Z6576 u44 44) u108 108),Z768,Z768⟩,Z1642,(R u57 Z2929 57),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5082,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z6894 u44 44) u108 108),Z1107,Z1107⟩,Z2162,Z3259⟩,⟨⟨Z507,Z5407,Z507,Z507⟩,⟨Z1327,(R (R Z7153 u44 44) u108 108),Z1327,Z1327⟩,(R Z2429 u103 103),Z3432⟩,⟨⟨Z687,(R Z6046 u82 82),Z687,Z687⟩,⟨Z1514,(R (R (R Z7515 u44 44) u82 82) u108 108),Z1514,Z1514⟩,(R u52 Z2670 52),Z3757⟩,⟨⟨(R Z801 u8 8),(R Z6717 u82 82),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u98 Z1752 98),(R u57 Z2950 57),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5176,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1156,Z6940,Z1156,Z1156⟩,(R u37 Z2291 37),Z3276⟩,⟨⟨Z560,Z5504,Z560,Z560⟩,⟨(R u91 Z1384 91),(R (R Z7231 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u104 Z2470 104),Z3536⟩,⟨⟨Z709,(R (R Z6142 u44 44) u108 108),Z709,Z709⟩,⟨Z1548,(R (R Z7668 u44 44) u108 108),Z1548,Z1548⟩,Z2819,Z3823⟩,⟨⟨(R u1 Z833 1),Z6747,(R u1 Z833 1),(R u1 Z833 1)⟩,Z1811,(R u57 (R u27 Z3012 27) 57),(R (R Z4878 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4887 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z904,Z6755,Z904,Z904⟩,(R (R Z1817 u97 97) u103 103),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z247,Z5184,Z247,Z247⟩,⟨(R Z1169 u21 21),(R Z6950 u82 82),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u101 Z2313 101),Z3281⟩,⟨⟨Z577,Z5735,Z577,Z577⟩,⟨(R u91 Z1390 91),Z7259,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u104 Z2481 104),Z3550⟩,⟨⟨Z714,(R (R Z6206 u44 44) u108 108),Z714,Z714⟩,⟨(R u27 Z1558 27),(R (R Z7698 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2830,Z3859⟩⟩,⟨⟨⟨Z35,Z4940,Z35,Z35⟩,⟨(R u52 Z993 52),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u52 Z993 52),(R u52 Z993 52)⟩,(R u37 Z1970 37),(R u121 Z3142 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5350,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1199,(R (R Z7021 u44 44) u108 108),Z1199,Z1199⟩,Z2362,Z3315⟩,⟨⟨Z642,Z5854,Z642,Z642⟩,⟨(R u91 Z1426 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2632,Z3620⟩,⟨⟨Z739,(R Z6398 u82 82),Z739,Z739⟩,⟨Z1620,(R (R Z7826 u44 44) u108 108),Z1620,Z1620⟩,(R u52 Z2864 52),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5052,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1072 85),Z6855,(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u121 Z2102 121),(R Z3209 u118 118)⟩,⟨⟨Z475,Z5378,Z475,Z475⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2401,Z3382⟩,⟨⟨Z676,Z5996,Z676,Z676⟩,⟨Z1501,(R (R Z7469 u44 44) u108 108),Z1501,Z1501⟩,(R u52 Z2658 52),Z3724⟩,⟨⟨Z774,(R (R Z6634 u44 44) u108 108),Z774,Z774⟩,Z1649,(R u121 Z2934 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5090,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1112,Z6911,Z1112,Z1112⟩,(R Z2193 u44 44),Z3265⟩,⟨⟨(R u27 Z524 27),Z5413,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1354 u82 82),Z7179,(R Z1354 u82 82),(R Z1354 u82 82)⟩,Z2435,Z3449⟩,⟨⟨Z698,(R (R Z6075 u44 44) u108 108),Z698,Z698⟩,⟨Z1531,(R (R (R Z7547 u44 44) u82 82) u108 108),Z1531,Z1531⟩,(R u101 Z2738 101),Z3799⟩,⟨⟨Z807,Z6729,Z807,Z807⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u121 Z2973 121),(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4894 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z6762,Z909,Z909⟩,(R u98 Z1848 98),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R Z272 u38 38),Z5242,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1177 85),(R Z6958 u82 82),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2322 101),Z3292⟩,⟨⟨Z593,Z5750,Z593,Z593⟩,⟨Z1394,(R (R Z7277 u44 44) u108 108),Z1394,Z1394⟩,(R u121 Z2523 121),Z3569⟩,⟨⟨Z718,Z6247,Z718,Z718⟩,⟨(R u27 Z1571 27),(R (R Z7717 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2839,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4947,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z1004 52),(R Z6805 u82 82),(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u37 Z1974 37),(R u121 Z3150 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5357,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1224 u8 8),Z7044,(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2371,Z3326⟩,⟨⟨Z650,Z5869,Z650,Z650⟩,⟨(R u91 Z1430 91),(R Z7399 u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2644 u116 116),Z3649⟩,⟨⟨Z754,(R (R Z6467 u44 44) u108 108),Z754,Z754⟩,Z1626,(R u54 Z2874 54),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5071,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6868 u44 44) u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2136,Z3234⟩,⟨⟨Z484,Z5397,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7113,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2411,Z3388⟩,⟨⟨Z680,Z6012,Z680,Z680⟩,⟨Z1505,(R Z7501 u82 82),Z1505,Z1505⟩,(R u52 Z2662 52),Z3746⟩,⟨⟨Z783,(R (R Z6647 u44 44) u108 108),Z783,Z783⟩,Z1653,(R u121 Z2939 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5116,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1123 85),Z6923,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R Z2220 u108 108),Z3269⟩,⟨⟨(R u91 Z546 91),Z5434,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z7193,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2451,Z3472⟩,⟨⟨Z702,Z6098,Z702,Z702⟩,⟨Z1536,(R Z7556 u82 82),Z1536,Z1536⟩,(R u101 (R u85 Z2746 85) 101),Z3813⟩,⟨⟨(R Z824 u72 72),(R Z6734 u82 82),(R Z824 u72 72),(R Z824 u72 72)⟩,Z1773,(R u121 Z2977 121),(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4900 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),(R (R Z6772 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1880 37),(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5316,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1183,Z6977,Z1183,Z1183⟩,Z2341,Z3302⟩,⟨⟨Z605,Z5780,Z605,Z605⟩,⟨(R u27 Z1398 27),(R Z7308 u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2541,Z3589⟩,⟨⟨Z722,Z6304,Z722,Z722⟩,⟨(R u91 Z1590 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2855 u103 103),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4957,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z6824,Z1032,Z1032⟩,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z3174⟩,⟨⟨(R u1 Z417 1),Z5364,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1234,Z7057,Z1234,Z1234⟩,(R Z2379 u102 102),Z3353⟩,⟨⟨(R Z666 u69 69),Z5956,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),Z7425,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u52 Z2650 52),Z3666⟩,⟨⟨Z761,Z6510,Z761,Z761⟩,Z1635,(R u104 Z2895 104),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5077,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6883,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u98 Z2152 98),Z3251⟩,⟨⟨Z498,Z5404,Z498,Z498⟩,⟨Z1307,(R (R Z7138 u44 44) u108 108),Z1307,Z1307⟩,Z2418,Z3415⟩,⟨⟨Z684,Z6038,Z684,Z684⟩,⟨Z1511,(R Z7507 u82 82),Z1511,Z1511⟩,(R u52 Z2666 52),Z3752⟩,⟨⟨Z796,Z6713,Z796,Z796⟩,Z1658,(R u121 Z2943 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5154,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1147 u82 82) u118 118),Z6934,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u37 Z2281 37),Z3273⟩,⟨⟨(R u91 Z555 91),Z5479,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R Z7206 u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2464,Z3493⟩,⟨⟨Z706,Z6126,Z706,Z706⟩,⟨Z1543,Z7655,Z1543,Z1543⟩,(R u54 (R Z2778 u38 38) 54),Z3818⟩,⟨⟨(R Z828 u72 72),(R (R Z6741 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1791,(R u121 Z2981 121),(R (R Z4864 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R (R Z6786 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3132 121)⟩,⟨⟨(R Z323 u8 8),Z5326,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1189 85),Z7008,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2354 u38 38),Z3309⟩,⟨⟨(R Z615 u108 108),Z5848,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),(R (R Z7336 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2600 52),Z3604⟩,⟨⟨Z728,(R Z6358 u82 82),Z728,Z728⟩,⟨(R u91 Z1597 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2859,Z4653⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5008,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z6849 u44 44) u108 108),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u57 Z2076 57),Z3203⟩,⟨⟨(R u65 Z443 65),Z5371,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1250 u72 72),Z7070,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2388,Z3375⟩,⟨⟨Z671,Z5982,Z671,Z671⟩,⟨(R u85 Z1487 85),(R (R Z7454 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2654 52),Z3710⟩,⟨⟨Z770,Z6594,Z770,Z770⟩,Z1643,(R u121 Z2930 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5083,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u54 Z1108 54),Z6901,(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R u98 Z2163 98),Z3260⟩,⟨⟨Z508,Z5408,Z508,Z508⟩,⟨Z1330,(R (R Z7156 u44 44) u108 108),Z1330,Z1330⟩,(R Z2430 u103 103),Z3441⟩,⟨⟨Z688,Z6054,Z688,Z688⟩,⟨Z1517,(R (R (R Z7532 u44 44) u82 82) u108 108),Z1517,Z1517⟩,(R u52 Z2672 52),Z3758⟩,⟨⟨(R Z802 u8 8),Z6719,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u98 Z1753 98),(R u57 Z2952 57),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5177,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1157,Z6944,Z1157,Z1157⟩,(R u101 Z2304 101),Z3277⟩,⟨⟨Z565,Z5505,Z565,Z565⟩,⟨(R u91 Z1385 91),Z7233,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2471,Z3539⟩,⟨⟨Z710,(R (R Z6143 u44 44) u108 108),Z710,Z710⟩,⟨Z1549,(R (R Z7671 u44 44) u108 108),Z1549,Z1549⟩,Z2821,Z3824⟩,⟨⟨(R u1 Z840 1),Z6749,(R u1 Z840 1),(R u1 Z840 1)⟩,(R (R Z1812 u97 97) u103 103),(R u57 (R u27 Z3014 27) 57),(R (R Z4881 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4888 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R (R Z6757 u44 44) u108 108),Z905,Z905⟩,Z1818,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5186,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),(R (R (R Z6952 u44 44) u82 82) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2316 101),Z3282⟩,⟨⟨Z579,Z5736,Z579,Z579⟩,⟨(R u91 Z1391 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2484 u108 108),Z3551⟩,⟨⟨Z715,(R (R Z6207 u44 44) u108 108),Z715,Z715⟩,⟨(R u27 Z1559 27),(R (R Z7712 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2833,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4944,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z999 52),(R Z6800 u82 82),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u37 Z1971 37),(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5354,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1201,Z7025,Z1201,Z1201⟩,Z2365,Z3317⟩,⟨⟨Z643,Z5857,Z643,Z643⟩,⟨(R u91 Z1427 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2639,Z3642⟩,⟨⟨Z749,Z6460,Z749,Z749⟩,⟨Z1621,(R (R Z7832 u44 44) u108 108),Z1621,Z1621⟩,(R u52 Z2866 52),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5065,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1077 85),(R (R Z6863 u44 44) u108 108),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u121 Z2106 121),(R Z3210 u118 118)⟩,⟨⟨Z480,Z5379,Z480,Z480⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7089 u82 82),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2403,Z3384⟩,⟨⟨Z677,(R (R Z6002 u44 44) u108 108),Z677,Z677⟩,⟨Z1502,(R (R Z7472 u44 44) u108 108),Z1502,Z1502⟩,(R u52 Z2659 52),Z3742⟩,⟨⟨Z775,(R (R Z6636 u44 44) u108 108),Z775,Z775⟩,Z1650,(R u121 Z2935 121),(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5091,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u54 Z1113 54),Z6916,(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2207,Z3266⟩,⟨⟨(R u27 Z531 27),Z5417,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1355 u82 82),(R (R Z7181 u44 44) u108 108),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2438,Z3463⟩,⟨⟨Z699,(R (R Z6076 u44 44) u108 108),Z699,Z699⟩,⟨Z1532,(R (R (R Z7550 u44 44) u82 82) u108 108),Z1532,Z1532⟩,(R u101 Z2740 101),Z3800⟩,⟨⟨Z810,Z6730,Z810,Z810⟩,(R u98 (R Z1762 u97 97) 98),(R u121 Z2974 121),(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4895 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z6763,Z936,Z936⟩,(R u104 Z1851 104),(R Z3100 u116 116)⟩,⟨⟨Z290,Z5294,Z290,Z290⟩,⟨(R u85 Z1178 85),Z6971,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2325,Z3295⟩,⟨⟨Z596,Z5774,Z596,Z596⟩,⟨(R u27 Z1395 27),Z7298,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2525 121),Z3572⟩,⟨⟨Z719,Z6250,Z719,Z719⟩,⟨(R u91 Z1584 91),Z7721,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2841,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4948,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1005 52),Z6820,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u104 Z2054 104),Z3158⟩,⟨⟨Z406,Z5358,Z406,Z406⟩,⟨(R Z1225 u8 8),(R (R Z7046 u44 44) u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2374,Z3341⟩,⟨⟨Z654,Z5870,Z654,Z654⟩,⟨Z1446,(R Z7400 u82 82),Z1446,Z1446⟩,(R Z2645 u116 116),Z3661⟩,⟨⟨Z755,(R (R Z6468 u44 44) u108 108),Z755,Z755⟩,Z1627,(R u52 Z2877 52),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5072,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6872,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R (R Z2141 u34 34) u44 44),Z3245⟩,⟨⟨Z485,Z5401,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7116,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2412,Z3390⟩,⟨⟨Z681,Z6022,Z681,Z681⟩,⟨Z1506,(R Z7503 u82 82),Z1506,Z1506⟩,(R u52 Z2663 52),Z3747⟩,⟨⟨Z784,(R (R Z6648 u44 44) u108 108),Z784,Z784⟩,Z1654,(R u121 Z2940 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5127,Z175,Z175⟩,⟨(R u85 Z1124 85),(R (R Z6925 u44 44) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2221 u108 108),Z3270⟩,⟨⟨(R u91 Z548 91),Z5441,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R (R Z7195 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2456 u40 40) u44 44),Z3488⟩,⟨⟨Z703,Z6103,Z703,Z703⟩,⟨Z1537,(R (R Z7636 u44 44) u108 108),Z1537,Z1537⟩,(R u54 (R Z2774 u38 38) 54),Z3814⟩,⟨⟨(R Z825 u72 72),Z6736,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1786,(R u121 Z2978 121),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4901 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z6773,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1881 37),(R u57 Z3110 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5321,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1184,(R (R Z6985 u44 44) u108 108),Z1184,Z1184⟩,(R Z2350 u38 38),Z3304⟩,⟨⟨Z608,Z5783,Z608,Z608⟩,⟨(R u27 Z1400 27),(R Z7311 u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u54 (R u52 Z2554 52) 54),Z3591⟩,⟨⟨Z723,(R (R Z6322 u44 44) u108 108),Z723,Z723⟩,⟨(R u91 Z1591 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2856 u103 103),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4959,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1036 u82 82),Z6827,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u54 Z3178 54)⟩,⟨⟨(R u65 Z434 65),Z5365,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,Z7059,Z1236,Z1236⟩,(R Z2380 u102 102),Z3357⟩,⟨⟨(R Z668 u69 69),Z5958,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1481 85),(R (R Z7427 u44 44) u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u52 Z2651 52),Z3668⟩,⟨⟨Z764,Z6526,Z764,Z764⟩,Z1640,(R u104 Z2905 104),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R Z6887 u82 82),Z1095,Z1095⟩,(R u98 Z2160 98),Z3257⟩,⟨⟨Z504,Z5405,Z504,Z504⟩,⟨Z1323,Z7139,Z1323,Z1323⟩,Z2421,Z3417⟩,⟨⟨Z685,Z6040,Z685,Z685⟩,⟨Z1512,(R Z7510 u82 82),Z1512,Z1512⟩,(R u52 Z2667 52),Z3754⟩,⟨⟨(R Z798 u8 8),Z6714,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5165,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z6937,Z1148,Z1148⟩,(R u37 Z2284 37),Z3274⟩,⟨⟨(R u91 Z557 91),Z5494,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2465,Z3495⟩,⟨⟨Z707,Z6134,Z707,Z707⟩,⟨Z1546,Z7658,Z1546,Z1546⟩,(R u54 (R Z2779 u38 38) 54),Z3820⟩,⟨⟨(R Z829 u72 72),Z6742,(R Z829 u72 72),(R Z829 u72 72)⟩,Z1799,(R u121 Z2982 121),(R (R Z4865 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4917,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R Z6794 u82 82),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1901 101),(R u121 Z3136 121)⟩,⟨⟨(R Z324 u8 8),Z5338,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1190 85),(R (R Z7016 u44 44) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2355 u38 38),Z3312⟩,⟨⟨(R Z616 u108 108),Z5850,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),Z7337,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2601 52),Z3613⟩,⟨⟨Z729,(R (R (R Z6374 u44 44) u82 82) u108 108),Z729,Z729⟩,⟨(R u91 Z1598 91),(R (R Z7821 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u54 (R u52 Z2860 52) 54),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5042,Z88,Z88⟩,⟨(R Z1040 u116 116),Z6850,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u121 Z2093 121),(R Z3205 u118 118)⟩,⟨⟨(R u65 Z450 65),Z5372,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1251 u72 72),(R (R Z7075 u44 44) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2389,Z3376⟩,⟨⟨Z672,Z5984,Z672,Z672⟩,⟨(R u85 Z1493 85),Z7455,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2655 52),Z3713⟩,⟨⟨Z771,(R (R Z6630 u44 44) u108 108),Z771,Z771⟩,Z1644,(R u121 Z2931 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5084,Z139,Z139⟩,⟨Z1109,Z6902,Z1109,Z1109⟩,(R Z2166 u108 108),Z3262⟩,⟨⟨Z509,Z5409,Z509,Z509⟩,⟨Z1331,(R (R Z7157 u44 44) u108 108),Z1331,Z1331⟩,(R Z2432 u103 103),Z3443⟩,⟨⟨Z689,Z6058,Z689,Z689⟩,⟨Z1526,(R Z7534 u82 82),Z1526,Z1526⟩,Z2700,Z3760⟩,⟨⟨(R Z803 u8 8),Z6720,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u98 Z1754 98),(R u57 Z2953 57),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5179,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z6945,Z1158,Z1158⟩,(R u101 Z2307 101),Z3278⟩,⟨⟨Z567,Z5587,Z567,Z567⟩,⟨(R u91 Z1387 91),Z7236,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u104 Z2475 104),Z3545⟩,⟨⟨Z711,(R (R Z6144 u44 44) u108 108),Z711,Z711⟩,⟨Z1550,(R (R Z7672 u44 44) u108 108),Z1550,Z1550⟩,Z2824,Z3835⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6750 u82 82),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1813 u97 97) u103 103),(R u57 (R u27 Z3015 27) 57),(R (R Z4884 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21732 ok21732)
