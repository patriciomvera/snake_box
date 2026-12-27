import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 57349) (lf 57349)) (node (lf 12148121769) (lf 1116999922454822970) (lf 12148121769) (lf 12148121769)) (node (lf 4362592315) (lf 9150620998433449492552) (lf 4362592315) (lf 4362592315)) (node (lf 7047028777) (lf 8191246158425383026700) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417357) (lf 954848892573876252) (lf 1417357) (lf 1417357)) (node (lf 118210990497927) (lf 12013699092) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407344877742) (lf 9445426601454356086804) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 797232803100295312) (lf 9298023787849274884120) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134154714497172) (lf 16577511494) (lf 134154714497172) (lf 134154714497172)) (node (lf 974951) (lf 1153018270220582960) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 878304192522305566) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 9150539909450900865052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 9127362568) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 1071965570348056646) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 1026930679290298440) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 891811141637423112) (lf 17114325179) (lf 17114325179)) (node (lf 1117020816129196200) (lf 9445777877827245113356) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 85771571798148) (lf 3490133) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941189316623) (lf 1026913083681701928) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 12013748250) (lf 13490512009) (lf 13490512009)) (node (lf 1657395038999347248) (lf 122055723565076) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 2080579607) (lf 107213659177000) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447573) (lf 9150296715071022415900) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 16577822828) (lf 6376104027) (lf 6376104027)) (node (lf 9445854497302812360888) (lf 8781650074967428808752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237020685) (lf 900827139132686376) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 8265006123018195828766) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930430971973) (lf 1044909887320719368) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 140752387571806) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3440943) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 1135024766928781398) (lf 11342766217) (lf 11342766217)) (node (lf 106115557171377) (lf 1112470481216372748) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 792711604306575374) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 3342687) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745419407) (lf 1135012668878323776) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 96763197677616) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8707655920994969059354) (lf 2056419) (lf 2056419))) (node (node (lf 1677910025) (lf 878294296514854936) (lf 1677910025) (lf 1677910025)) (node (lf 2023609) (lf 9150359765465805717532) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 1153057309192093790) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 1044938474623041596) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596055) (lf 1035935128222482476) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616135) (lf 666609715228344332) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 8781713150650979549278) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115119) (lf 1144052856904466556) (lf 15772115119) (lf 15772115119)) (node (lf 1859779) (lf 806225706689396750) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 3457393) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 7084252369413516525592) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 557107) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 140747824168986) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 878297595318222876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 9150422815860589019164) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 8707502788712033533960) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672121417788) (lf 130849266434116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2080612377) (lf 900827139937992756) (lf 2080612377) (lf 2080612377)) (node (lf 106115557138605) (lf 9371900858127027437632) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047274597) (lf 96766418878476) (lf 7047274597) (lf 7047274597)) (lf 1157564759124410560)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 12148121733) (lf 954870336271843392) (lf 12148121733) (lf 12148121733)) (node (lf 4228341807) (lf 9298276029010826690656) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659625) (lf 127552744914956) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7379454317793767399556) (lf 3342663) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218125) (lf 1116978479159509020) (lf 15906218125) (lf 15906218125)) (node (lf 963880284776317062) (lf 98416223551508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976937) (lf 846758098370002964) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 8265096191712208519192) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 1112518863621029958) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 8560181059691454447664) (lf 2023655) (lf 2023655))) (node (node (lf 6241361947) (lf 963877533244899358) (lf 6241361947) (lf 6241361947)) (node (lf 11584834534455804051482) (lf 8486511165991677591580) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585337444088922204) (lf 1062924286098440200) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138711704186634616894) (lf 9445777909713082318918) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1144024269602144328) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 9127780360) (lf 1581121) (lf 1581121)) (node (lf 7315742819) (lf 5682263785514463297550) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 1144006673993547816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 745551) (lf 1044919782925033498) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 140747421515796) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 107214867136570) (lf 10268893331) (lf 10268893331)) (node (lf 16443220149) (lf 7084306414808068325404) (lf 16443220149) (lf 16443220149)) (node (lf 8255168603) (lf 16577839214) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 103360267583548) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1026927928699289640) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 7379562412976084877352) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134568226422340206660) (lf 8560289124092278980616) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841345) (lf 130857722298476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 12416589993) (lf 1117015865977405536) (lf 12416589993) (lf 12416589993)) (node (lf 869299194305118384) (lf 135799081828364) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693613) (lf 846754801445732366) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956873) (lf 3391845) (lf 9731956873) (lf 9731956873)) (node (lf 16040452239) (lf 1008922874427998292) (lf 16040452239) (lf 16040452239)) (node (lf 1835208) (lf 103366106054716) (lf 1835208) (lf 1835208)) (node (lf 1859763) (lf 8560136011600552755226) (lf 1859763) (lf 1859763))) (node (node (lf 10330428896601853558792) (lf 878307490654584856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564839) (lf 7895990175650529263644) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 1153049059969204328) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 108857825738820) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 878300895061114926) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 7084387488397454164012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 128108608643271) (lf 8559955859918876213260) (lf 128108608643271) (lf 128108608643271)) (node (lf 8657838145) (lf 9445804952201567518828) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205152083657170950) (lf 3277117) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15704998060) (lf 864774701003046936) (lf 15704998060) (lf 15704998060)) (node (lf 11953940565910645915652) (lf 12013649934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523735143) (lf 999877188910809102) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 8412417942723020161048) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995624981) (lf 12013240388) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 1153006175592874010) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 8265006121918684200988) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 9445399573259522048008) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 1071984262045827140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6509813785) (lf 1026927929504596020) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 9150611986836148224064) (lf 139101174472877) (lf 139101174472877)) (node (lf 8121032807) (lf 8781442889593360089100) (lf 8121032807) (lf 8121032807)) (lf 1157563659344150720)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 125356406571176) (lf 1035935129564659776) (lf 125356406571176) (lf 125356406571176)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899593) (lf 999876089399181324) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 864777999537930270) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 1062947928283119636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944113) (lf 891794094777991188) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 9298275989428408090648) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 2023516) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 129754184122416) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569883) (lf 1116999920575774750) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107355) (lf 9150611967044938924060) (lf 12685107355) (lf 12685107355)) (node (lf 7181475939) (lf 8707754990291166740488) (lf 7181475939) (lf 7181475939)) (node (lf 141304358887647) (lf 14898937948) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3326241) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1035944475614822484) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567473) (lf 999897532694511624) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 666610816350584846) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3195229) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819243183) (lf 1135001673762045996) (lf 12819243183) (lf 12819243183)) (node (lf 12175328519692063621130) (lf 96761587064880) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 8560289130689348747284) (lf 2023669) (lf 2023669))) (node (node (lf 10671546515) (lf 117660831580246) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 8412471988117571960860) (lf 466983) (lf 466983)) (node (lf 14967070875) (lf 135804584968284) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321998758028) (lf 1144021519011135528) (lf 86321998758028) (lf 86321998758028)) (node (lf 68723570860061) (lf 8412616109902717845544) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241507) (lf 9445777875628221857800) (lf 15638241507) (lf 15638241507)) (node (lf 8658083937) (lf 1071978764487606364) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 13355835527) (lf 13355835527)) (node (lf 15637881001) (lf 1117018065000661092) (lf 15637881001) (lf 15637881001)) (node (lf 1153027620231119024) (lf 135799082024972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127639781) (lf 1062927584633323534) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1135030261064368224) (lf 1450033) (lf 1450033)) (node (lf 15034024080) (lf 12617932860) (lf 15034024080) (lf 15034024080)) (node (lf 8389599349) (lf 891797394789285914) (lf 8389599349) (lf 8389599349))) (node (node (lf 84122707067016) (lf 1008913529116033048) (lf 84122707067016) (lf 84122707067016)) (node (lf 2023591) (lf 9150368772665060474908) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 1153057310265835630) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 14898937924) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122608365592731) (lf 954870335063883822) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 9371846805035894243374) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407143526599) (lf 693631312992616460) (lf 131407143526599) (lf 131407143526599)) (lf 141304358969569))) (node (node (node (lf 92919001325703) (lf 3408193) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477755949) (lf 1035911486843437080) (lf 59927477755949) (lf 59927477755949)) (node (lf 47833655336967) (lf 1153057303823384590) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449731119) (lf 8560289127390813863950) (lf 7449731119) (lf 7449731119))) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318524493969) (lf 7822131139562495524888) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135043605) (lf 135805256138820) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 9445795899922336022554) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 1026927927893983260) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 9371810766343270563868) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 792708305771692040) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 1153052355081388100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6510092317) (lf 1144021519816441908) (lf 6510092317) (lf 6510092317)) (node (lf 139100905971869) (lf 9372081002112122585152) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121032805) (lf 9395798028) (lf 8121032805) (lf 8121032805)) (lf 3547567)))) (node (node (node (node (lf 106662426886276) (lf 3227925) (lf 106662426886276) (lf 106662426886276)) (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 1112470480947937288) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129425608) (lf 1152998479011479564) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906349229) (lf 837761899331797032) (lf 15906349229) (lf 15906349229)) (node (lf 1477237857281687620) (lf 1153002877058211860) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8657936433) (lf 1062930883168206868) (lf 8657936433) (lf 8657936433))) (node (node (lf 7822230220957885309074) (lf 116561319460875) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11363716799950966136882) (lf 7084261378811794538524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108003719927611542) (lf 15570722920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 1044931877553274928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878285) (lf 878297596123529256) (lf 4093878285) (lf 4093878285)) (node (lf 16845856923) (lf 9298275991627431346204) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 127552476479496) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106302) (lf 17180917852) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 1008923977362178134) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 96718788228421268288241712) (lf 1153019920025387016) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846282987) (lf 6936669404126758780942) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938911367) (lf 3342685) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 954865385248292922) (lf 131403519221927) (lf 131403519221927)) (node (lf 15705260226) (lf 11811577904) (lf 15705260226) (lf 15705260226)) (node (lf 2007219) (lf 9445804903823055896596) (lf 2007219) (lf 2007219))) (node (node (lf 14429642887) (lf 136352529252472) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 9371702679952213475356) (lf 1515699) (lf 1515699)) (node (lf 53332555817045) (lf 140754065293404) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114833147) (lf 129754989428796) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 8486529186987256873000) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 78074720927756) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590881) (lf 1153051255569743964) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 1135033563021803622) (lf 128105521160329) (lf 128105521160329)) (node (lf 581699) (lf 1112518859728715788) (lf 581699) (lf 581699)) (node (lf 130307833233580) (lf 8560181040999756775438) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 1135043455203901560) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 135802303250492) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 122056126218266) (lf 8389566565) (lf 8389566565))) (node (node (lf 101165338624136) (lf 1135014318682636312) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664186958) (lf 6493893499862860808200) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 17180917828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999886538786652302) (lf 1135014320159031342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021045) (lf 9150485886046581620800) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076843046387410583718) (lf 8559982881516640485388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304224751809))) (node (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025453) (lf 783712106733486108) (lf 12685025453) (lf 12685025453)) (node (lf 98531217785703672605851654) (lf 98416223354900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 693635711039127572) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 9150395792063801491480) (lf 106114751766673) (lf 106114751766673)) (node (lf 16376307922) (lf 140754065293380) (lf 16376307922) (lf 16376307922)) (node (lf 9298276040562678857908) (lf 96763197816880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981871590655615122) (lf 1144021518205829148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 9298059818845317169180) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 8781442887394336833544) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1153060609606910140) (lf 129755660517446) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10625756967207314882584) (lf 963877535123947578) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 9298023808194401697948) (lf 9298167929425630068808) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500738601) (lf 1062926485121695756) (lf 66527500738601) (lf 66527500738601)) (lf 3227913))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 155653) (lf 155653)) (node (lf 15369347241) (lf 1135014320964337722) (lf 15369347241) (lf 15369347241)) (node (lf 4362592303) (lf 9298276015816687157320) (lf 4362592303) (lf 4362592303)) (node (lf 66527500509225) (lf 8560181039900245147660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1941677) (lf 1008892088102420508) (lf 1941677) (lf 1941677)) (node (lf 127007083520135) (lf 9933086740) (lf 127007083520135) (lf 127007083520135)) (node (lf 139654017663150) (lf 96766955749396) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446912512144) (lf 9371810764144247308312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16376307860) (lf 108857825738803) (lf 16376307860) (lf 16376307860)) (node (lf 974935) (lf 108863462883376) (lf 974935) (lf 974935))) (node (node (lf 1946378261) (lf 878307491057238046) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 74772965261320) (lf 6510338141) (lf 6510338141)) (node (lf 69826438225983) (lf 1153030364848685126) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409392645) (lf 3162395) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1035937878545055816) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 891787500996575240) (lf 12819226783) (lf 12819226783)) (node (lf 1117020815994978472) (lf 8781713105571002810380) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 94567664820356) (lf 3359063) (lf 94567664820356) (lf 94567664820356)) (node (lf 34637904994319) (lf 1035920282936459304) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595147913) (lf 10335739930) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657395038865129520) (lf 127553281785876) (lf 1657395038865129520) (lf 1657395038865129520))) (node (node (lf 5838675991) (lf 107213927612460) (lf 5838675991) (lf 5838675991)) (node (lf 12416622741) (lf 9297870667660967264284) (lf 12416622741) (lf 12416622741)) (node (lf 6241869907) (lf 15972810803) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 8781695110963702595632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569877) (lf 954870334661230632) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026781) (lf 9371846796239801221150) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745918533) (lf 1062924286098636808) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 129757942218856) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 4764917767) (lf 4764917767)) (node (lf 15637749927) (lf 1144031966183538774) (lf 15637749927) (lf 15637749927)) (node (lf 141300197728441) (lf 1112473779751305228) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742821) (lf 96766553096206) (lf 7315742821) (lf 7315742821))) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040452263) (lf 1144019868133081152) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 1044931877552939056) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 846761396904886298) (lf 2056403) (lf 2056403))) (node (node (lf 1677893641) (lf 878296495538143256) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 1062977062656868403) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816731) (lf 1062952873400959036) (lf 17114816731) (lf 17114816731))) (node (node (lf 4228112399) (lf 1116999921515298860) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118798886) (lf 81373255860236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 8658034785) (lf 8781713156148537688168) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740061028098481635332) (lf 3440955) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12483674284) (lf 702645114417414168) (lf 12483674284) (lf 12483674284)) (node (lf 55531042054213) (lf 1112492471583473678) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 129751902421006) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 7379400274593406222360) (lf 4362477613) (lf 4362477613)) (node (lf 8043744303020015894674) (lf 1466436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 1044919782925369370) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897477251082) (lf 878300893853155356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 9297996768450533867548) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 9445372551661757775880) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 1044957166320730180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362330141) (lf 954870335466537012) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138589) (lf 9150593972437638709312) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500755045) (lf 792710506405560332) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171569856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412781) (lf 963877535526600768) (lf 15369412781) (lf 15369412781)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 136904835915977) (lf 129751768203276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 106507) (lf 3375433) (lf 106507) (lf 106507)) (node (lf 12685025453) (lf 1134992877669023772) (lf 12685025453) (lf 12685025453)) (node (lf 1035937878814244998) (lf 81371847163924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8657952877) (lf 103364025614356) (lf 8657952877) (lf 8657952877))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 8486457120597125791768) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 1153057307581481030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 11811913776) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 1008913529518686238) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751533025091634) (lf 9150593952646429409308) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821471) (lf 1152996279988027400) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711701987074490430) (lf 8781713137456840015942) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 963886881576763476) (lf 15503515783) (lf 15503515783)) (node (lf 4362592305) (lf 16577003528) (lf 4362592305) (lf 4362592305)) (node (lf 8255283307) (lf 6936642382528994508814) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567662002190) (lf 864785696119324716) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 876623) (lf 1153019921233346586) (lf 876623) (lf 876623)) (node (lf 1007699) (lf 1044916484390486036) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 107215269789760) (lf 10671562903) (lf 10671562903)) (node (lf 16443154581) (lf 7379454319987958022172) (lf 16443154581) (lf 16443154581)) (node (lf 6376087579) (lf 17181335680) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 1044938474622844988) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186381) (lf 1035935127954047016) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 8265006128515753967656) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604255219359170628) (lf 9445732839631948070920) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 8658083961) (lf 140753327095916) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 11879653513) (lf 1135030264486920288) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933595545776) (lf 891811141905858572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8389500973) (lf 9530015758) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 3457381) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 1135023663994601556) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034024080) (lf 135802303053884) (lf 15034024080) (lf 15034024080)) (node (lf 1728691) (lf 10335322138) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 900827138058944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564823) (lf 8264925057125391384604) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 1153057309863182440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 1044943972181000260) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 878304193596047406) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 9150449846254446313516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777095) (lf 8707529812508821061644) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002361))) (node (node (node (lf 9740205152083657170948) (lf 3309885) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15704998062) (lf 900803498022076440) (lf 15704998062) (lf 15704998062)) (node (lf 1630279) (lf 16577052686) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 1044913185855602702) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 9150287705672744402968) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327672045637) (lf 16576643140) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 8707863086577828479002) (lf 16712114357) (lf 16712114357))) (node (node (lf 120407194837147) (lf 954870333855924252) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 8412580074508629049372) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 84671522357256) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 1153049056546455620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6510092319) (lf 1035935128759353396) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472861) (lf 9371972915721065496640) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274569) (lf 846753700323491852) (lf 7047274569) (lf 7047274569)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3490067) (lf 1204359) (lf 1204359)) (node (lf 125355869667460) (lf 1116999922857476160) (lf 125355869667460) (lf 125355869667460)) (node (lf 8523341855) (lf 1466487) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 1044912086343974924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206980094170578948) (lf 3195211) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812916909) (lf 774711504548495400) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 1112518860265586708) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657952817) (lf 9932668948) (lf 8657952817) (lf 8657952817))) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 9372062965723380514840) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 14899634270) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259515448) (lf 130853695766576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946329101) (lf 1135014319085289502) (lf 1946329101) (lf 1946329101)) (node (lf 16845873339) (lf 9298185919634883772444) (lf 16845873339) (lf 16845873339)) (node (lf 6778806307) (lf 9445624753240890982408) (lf 6778806307) (lf 6778806307)) (node (lf 141304358887615) (lf 15570108508) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1220741) (lf 3457315) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 1117009268907638868) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575997) (lf 1044933528968298504) (lf 8657575997) (lf 8657575997)) (node (lf 16846266603) (lf 8559955861018387841038) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365063) (lf 3244381) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702671) (lf 1144008873016803372) (lf 11879702671) (lf 11879702671)) (node (lf 1794243) (lf 98418102403120) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 8781650059574266019860) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 123158389719136) (lf 14429642899) (lf 14429642899)) (node (lf 516135) (lf 8486258964412544385052) (lf 516135) (lf 516135)) (node (lf 14698569883) (lf 127550328897587) (lf 14698569883) (lf 14698569883)) (node (lf 8523833451) (lf 12617220156) (lf 8523833451) (lf 8523833451))) (node (node (lf 103364630364308) (lf 878297596391964716) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738221977645) (lf 8486403086197690269736) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676963) (lf 8781713103371979554824) (lf 15906676963) (lf 15906676963)) (node (lf 8658083905) (lf 1062977062656868444) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 15637749897) (lf 1135032463510175844) (lf 15637749897) (lf 15637749897)) (node (lf 1153027620096901296) (lf 1112511163147206668) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104127639725) (lf 1152999578522910734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3424615) (lf 11879456905) (lf 11879456905)) (node (lf 26941189365801) (lf 1144037460319125600) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 12617441340) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 8781541976481743814682) (lf 8121131109) (lf 8121131109))) (node (node (lf 101165338640532) (lf 1026927927625547800) (lf 101165338640532) (lf 101165338640532)) (node (lf 2023575) (lf 9297942725255005323292) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 630578719186059272) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 15570108484) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218043535) (lf 1026927929101942830) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 7084387492795500675124) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191)) (lf 141304358969537))) (node (node (node (lf 110511187370119) (lf 3440961) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 1116976280136253464) (lf 59926672416781) (lf 59926672416781)) (node (lf 56629748359175) (lf 693635709898276884) (lf 56629748359175) (lf 56629748359175)) (node (lf 69826438324271) (lf 8707908115977032499214) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783057) (lf 8264852997332330070040) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879316) (lf 135805524607044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 103365904662576) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194820755) (lf 1035935127148740636) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 7822320292945868685340) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 7305703361494888349704) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975724) (lf 13288308806) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092313) (lf 878307492936286266) (lf 6510092313) (lf 6510092313)) (node (lf 139100905906333) (lf 8265096218100487585864) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258185) (lf 76971988516876) (lf 7047258185) (lf 7047258185)) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 954873085252239432) (lf 2751782947) (lf 2751782947)) (node (lf 17114341567) (lf 693629112828510216) (lf 17114341567) (lf 17114341567)) (node (lf 1117020816129425576) (lf 8560289126291302236172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720901) (lf 3277139) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218125) (lf 864783497096069160) (lf 15906218125) (lf 15906218125)) (node (lf 1477237857281687560) (lf 135800021352474) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8657903665) (lf 108861583835156) (lf 8657903665) (lf 8657903665))) (node (node (lf 7822230218758660702340) (lf 139651063988235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 7822131141761518780444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 15570231400) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 1062946276331192368) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361933) (lf 878300894658461736) (lf 6241361933) (lf 6241361933)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1053968771944571074) (lf 129751499767816) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 9445881521099733975230) (lf 127558247841886) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786848227366) (lf 1026938375871692886) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 106115691421873) (lf 1152996279988445192) (lf 106115691421873) (lf 106115691421873)) (node (lf 1958123) (lf 693632412504244238) (lf 1958123) (lf 1958123))) (node (node (lf 86871083442310) (lf 3162463) (lf 86871083442310) (lf 86871083442310)) (node (lf 105015240155279) (lf 954868683783176256) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 12013928496) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 7305703371390492999706) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 138551552508028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 6641602571436743295004) (lf 1564857) (lf 1564857)) (node (lf 68725718605909) (lf 1112518865231642718) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 130854501072956) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595983) (lf 900827139401121836) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 9445372553860781031436) (lf 16443613413) (lf 16443613413)) (node (lf 70926889590849) (lf 1153052355081388124) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 22541666164743) (lf 3473719) (lf 22541666164743) (lf 22541666164743)) (node (lf 8560118009301034123400) (lf 1144040762276560998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 680003) (lf 1112519959240359948) (lf 680003) (lf 680003)) (node (lf 138554371817644) (lf 9445624756539425865742) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 1144050654458658936) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 1044938479656304700) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 127553684439066) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 878288799225069596) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 8264952078723155656732) (lf 3825639465) (lf 3825639465)) (node (lf 105784551419033653416149022) (lf 639585918440816648) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419804) (lf 122052099670084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552459926) (lf 1144021519413788718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 9298059838636526469184) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870068535266164902) (lf 8781343810401557757964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304224555201))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686285) (lf 810733704497758236) (lf 11879686285) (lf 11879686285)) (node (lf 98531217821732469624815622) (lf 135799618699284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773485231) (lf 84672327663636) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751733905) (lf 7379562404179991855128) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295908500) (lf 13288128563) (lf 14295908500) (lf 14295908500)) (node (lf 2023543) (lf 1044931877553078320) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952629915) (lf 878294296917508126) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 9371846795140289593372) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621446814) (lf 846751501300236296) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1139548161054703804) (lf 130855172161606) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089473536049180) (lf 1008913531397734458) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298010295745849426076) (lf 8486529204579442917448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731139051561) (lf 1152998479011282956) (lf 57731139051561) (lf 57731139051561)) (lf 3326217))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 15369412777) (lf 1144021520219095098) (lf 15369412777) (lf 15369412777)) (node (lf 4362592287) (lf 9372062992111659581512) (lf 4362592287) (lf 4362592287)) (node (lf 136904835916005) (lf 9395994636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 1026906486611935260) (lf 12684992653) (lf 12684992653)) (node (lf 127008023044231) (lf 16577101844) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017630382) (lf 792714904452071444) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446778294416) (lf 9150485864056349065240) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1761367) (lf 135802974339142) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 891809489417191472) (lf 2040055) (lf 2040055))) (node (node (lf 1946378253) (lf 900827138461597726) (lf 1946378253) (lf 1946378253)) (node (lf 34638710399003) (lf 9371909845535072895004) (lf 34638710399003) (lf 34638710399003)) (node (lf 8657838175) (lf 999873890375729160) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747998) (lf 8560289158177139441734) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1117002671837872200) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 9127223304) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 9445795892225754628108) (lf 1925227) (lf 1925227))) (node (node (lf 94568470151309) (lf 3408215) (lf 94568470151309) (lf 94568470151309)) (node (lf 61026184060943) (lf 1116985076229275688) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 16577151002) (lf 15638012041) (lf 15638012041)) (node (lf 1007733) (lf 129752305074196) (lf 1007733) (lf 1007733))) (node (node (lf 5838725143) (lf 107214061830190) (lf 5838725143) (lf 5838725143)) (node (lf 16443187381) (lf 9371657643955939688476) (lf 16443187381) (lf 16443187381)) (node (lf 8255152219) (lf 15973376110) (lf 8255152219) (lf 8255152219)) (node (lf 1121531563521933496) (lf 891816085010546748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 7379481348182792060968) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598678076773038304280644) (lf 1071931485487595528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8658083965) (lf 130857453863016) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 1026943873429831776) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728433) (lf 1112492471449255948) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792478821) (lf 792711605917188110) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9731956877) (lf 3514795) (lf 9731956877) (lf 9731956877)) (node (lf 12819226767) (lf 1008916277358231624) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 1112516663121346608) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 103364428267546) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 878300893584719896) (lf 3825410069) (lf 3825410069)) (node (lf 1466535) (lf 7084333436405832597532) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 1062977063395098728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816699) (lf 1071960072789917756) (lf 17114816699) (lf 17114816699))) (node (node (lf 6375596047) (lf 1135014320024813612) (lf 6375596047) (lf 6375596047)) (node (lf 95507501207548606221221916) (lf 6862999537914772619308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 108203214755541699262988326) (lf 666609716838957068) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 8658034753) (lf 9445795942803289505896) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740205143286557491204) (lf 3522875) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15704899756) (lf 756688309945958424) (lf 15704899756) (lf 15704899756)) (node (lf 11953868501719538221060) (lf 135799216046094) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8523735147) (lf 130851414065166) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 4362477609) (lf 7822122132363240767512) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 974916) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 1062934181703286810) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 7379562406379015110684) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 81372987424776) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 1062971565098647620) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509813789) (lf 963877534721294388) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472885) (lf 9298167925027583557696) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731273498697) (lf 8191147079233580695564) (lf 57731273498697) (lf 57731273498697)) (lf 1157564759124213952)))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 15369412741) (lf 1008913531800387648) (lf 15369412741) (lf 15369412741)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 130851279847436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 122891) (lf 3408201) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 1144000076923781148) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575395639430) (lf 135799618895892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976881) (lf 846758099980615700) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190661) (lf 3359103) (lf 99516071190661) (lf 99516071190661)) (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 753715) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 122057602613296) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 1026927928028200990) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712606) (lf 108860778528776) (lf 17181712606) (lf 17181712606)) (node (lf 141304358985967) (lf 9445795924111591833670) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 1008922877850550356) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362575929) (lf 74772965122056) (lf 4362575929) (lf 4362575929)) (node (lf 7449960547) (lf 7305577264003856629774) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593097067773902854) (lf 3539287) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 1008900884195442732) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 647179) (lf 1153057304628690970) (lf 647179) (lf 647179)) (node (lf 811091) (lf 1062930883168403476) (lf 811091) (lf 811091))) (node (node (lf 10268893319) (lf 109964250185800) (lf 10268893319) (lf 10268893319)) (node (lf 9002857885867424759956) (lf 7822176177757792567324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 17180917879) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 1071960072789721148) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914386137229) (lf 1116999921246863400) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 9298023796645367906344) (lf 33539064438813) (lf 33539064438813)) (node (lf 13134604257418583777348) (lf 8707908112678497615880) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023808609) (lf 140753461313646) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 15637815465) (lf 1144037463741677664) (lf 15637815465) (lf 15637815465)) (node (lf 1153027620231151800) (lf 12013633548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792429613) (lf 78071500144654) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3539301) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458745999) (lf 1144030863249358932) (lf 131404458745999) (lf 131404458745999)) (node (lf 1638544) (lf 1112497972228702268) (lf 1638544) (lf 1638544)) (node (lf 9224480056518695862450) (lf 84668569911322) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094446217) (lf 954870333587488792) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023615) (lf 8412499009715336232988) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 1112519965682810988) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 1062958370958917700) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 9298059827641410191404) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407277777063) (lf 9445399575458545303564) (lf 131407277777063) (lf 131407277777063)) (lf 141304359002337))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 954846693550620696) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 135799216242702) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 1071934784022478862) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526737) (lf 9297861658262689251352) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995510293) (lf 135804584968260) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 9445777885523826507802) (lf 16980549861) (lf 16980549861))) (node (node (lf 102814874558611) (lf 963877533110681628) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 9150449837458353291292) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 8559982879317617229832) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 1071986461069115460) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362313753) (lf 1116999922052169780) (lf 4362313753) (lf 4362313753)) (node (lf 103915996946589) (lf 9298276011418640646208) (lf 103915996946589) (lf 103915996946589)) (node (lf 7047274537) (lf 103363488743436) (lf 7047274537) (lf 7047274537)) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 125356406538372) (lf 1135012667535679552) (lf 125356406538372) (lf 125356406538372)) (node (lf 12953575611) (lf 806221308240166920) (lf 12953575611) (lf 12953575611)) (node (lf 128108474212521) (lf 1062926485121892364) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1206988890263601156) (lf 3244363) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577741) (lf 783718703803252776) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 1112519959777230868) (lf 57729259986953) (lf 57729259986953)) (node (lf 8657936489) (lf 81370035027988) (lf 8657936489) (lf 8657936489))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 9372080980121890029592) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 16577708126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 140749300564016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093878293) (lf 1144021518340046878) (lf 4093878293) (lf 4093878293)) (node (lf 138001394393243) (lf 9371972895929856196636) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504023779) (lf 9127559176) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 15838576732) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 1135023667417153620) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362543153) (lf 1112516660436992008) (lf 4362543153) (lf 4362543153)) (node (lf 1941739) (lf 8781316789903305113614) (lf 1941739) (lf 1941739))) (node (node (lf 96216999387271) (lf 3277149) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040468655) (lf 864786795630952494) (lf 16040468655) (lf 16040468655)) (node (lf 1925315) (lf 135801497747504) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 8781713109969049321492) (lf 2007267) (lf 2007267))) (node (node (lf 10671546503) (lf 125357412974692) (lf 10671546503) (lf 10671546503)) (node (lf 319511) (lf 9150341751067296202780) (lf 319511) (lf 319511)) (node (lf 16846119067) (lf 127555362160732) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 122058407919676) (lf 8523833403) (lf 8523833403))) (node (node (lf 103364630364300) (lf 878300894926897196) (lf 103364630364300) (lf 103364630364300)) (node (lf 35738221977629) (lf 9150485872852442087464) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081112293) (lf 9445795890026731372552) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 1071984262045827164) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 128105521225897) (lf 1144039662764933220) (lf 128105521225897) (lf 128105521225897)) (node (lf 1597507) (lf 1044933529236733964) (lf 1597507) (lf 1597507)) (node (lf 139104127590573) (lf 108861181181966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 792713258540826760) (lf 3457383) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416622125) (lf 1117018061578109028) (lf 35737416622125) (lf 35737416622125)) (node (lf 102157552558725185994768402) (lf 16577429564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131093) (lf 9445624763136495632410) (lf 8121131093) (lf 8121131093))) (node (node (lf 828746454143238280) (lf 1035935126880305176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 9371729701549977747484) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 76974940848136) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 15838576708) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365592719) (lf 1035935128356700206) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 9371846808334429126708) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 84671790792716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304358772929))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723149) (lf 711654512695427100) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217821735768226848834) (lf 792714901700608020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826438291503) (lf 9445777878926756741134) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 7822194189957278826520) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308434414017740820) (lf 135805658841156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 891809487940780080) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073901723) (lf 1116999920441557020) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 8265042150715703230492) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621479638) (lf 96766150443016) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131196) (lf 122059079008326) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297071879068287000) (lf 900827140340645946) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7084401006900703232156) (lf 9298113886230101524552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7047258153) (lf 999876089398984716) (lf 7047258153) (lf 7047258153)) (lf 3178761)))) (node (node (node (node (lf 872488965) (lf 3326229) (lf 872488965) (lf 872488965)) (node (lf 3154452519) (lf 963880284506996808) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 806229004821676040) (lf 12819325103) (lf 12819325103)) (node (lf 1049465172316979368) (lf 8707863078881247084556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884109) (lf 954855489643642920) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477237857281671176) (lf 891797393312735258) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1657395038999380072) (lf 9445624759837960749076) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 7822230220957683957892) (lf 107212853870620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716797751741530132) (lf 7895918118056491204636) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 16577790056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 1071953475720151088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241624093) (lf 878304193193394216) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 129757271130206) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764803079) (lf 3522857) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 1035945575126450262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744829) (lf 1153057303420731400) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925347) (lf 84671925010446) (lf 1925347) (lf 1925347))) (node (node (lf 95667176464518) (lf 3277151) (lf 95667176464518) (lf 95667176464518)) (node (lf 131404458762415) (lf 1008911879311720512) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 11812134960) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 96767358402586) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 139651064135806) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 6862963500321660567580) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 1112519964743286878) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 140750105870396) (lf 16980599003) (lf 16980599003))) (node (node (lf 6375596059) (lf 954870334929666092) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311901) (lf 9150620980841263448104) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008067021611234) (lf 6493920523659648335884) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8658067553) (lf 8707908159957497610334) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40133852209159) (lf 3522871) (lf 40133852209159) (lf 40133852209159)) (node (lf 12550791341) (lf 1135043458626453624) (lf 12550791341) (lf 12550791341)) (node (lf 1630403) (lf 1153019920293822476) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598572) (lf 9530212366) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (node (lf 4362477615) (lf 1144052853481914492) (lf 4362477615) (lf 4362477615)) (node (lf 14698602707) (lf 108859637678148) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 129752707727386) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 878294296783290396) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 9297969746852769595420) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664186910) (lf 78074452492296) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 114852675792889672658419772) (lf 127550328897604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581552459918) (lf 878304193998700596) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 9371846814931498893376) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 9445426597056309575692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141303956119745))) (node (node (node (lf 110512261243017) (lf 3227973) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 837755302262030364) (lf 15906250925) (lf 15906250925)) (node (lf 98531217821735768159698950) (lf 1112497969544347668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 693635712649740308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7084346957107568115856) (lf 7822284261949826400280) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134154714497172) (lf 13289021510) (lf 134154714497172) (lf 134154714497172)) (node (lf 991351) (lf 1062946276330995760) (lf 991351) (lf 991351))) (node (node (lf 981886983818403986) (lf 878296495940796446) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 8265096193911231774748) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 103363220307976) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1153060609204256956) (lf 140750776959046) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1297089473536032792) (lf 1026927929907249210) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808193998979228) (lf 9150611991234194735176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121032777) (lf 108861046964236) (lf 8121032777) (lf 8121032777)) (lf 3178765))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 15369314437) (lf 900827140743299136) (lf 15369314437) (lf 15369314437)) (node (lf 8523358271) (lf 9372081006510169096264) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659657) (lf 122055186694156) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7379454317793767399558) (lf 3227975) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906349229) (lf 1035913685866692636) (lf 15906349229) (lf 15906349229)) (node (lf 1035945575462789314) (lf 81370034888724) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144045712696983726) (lf 8781442893991406600212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9371846792941266337816) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1112516664597741638) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089207) (lf 8191246178216592326704) (lf 2089207) (lf 2089207))) (node (node (lf 4093878299) (lf 954870333990141982) (lf 4093878299) (lf 4093878299)) (node (lf 67624193450011) (lf 8412724189696705167388) (lf 67624193450011) (lf 67624193450011)) (node (lf 8657838173) (lf 1044909887320522760) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 8781695123058330501190) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630683653) (lf 3277083) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 1135017070347386952) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 12013600776) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 9445804899425009385484) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470126724) (lf 3424599) (lf 94568470126724) (lf 94568470126724)) (node (lf 61026049777679) (lf 1134999474738790440) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325832) (lf 84668569772058) (lf 127556839325832) (lf 127556839325832)) (node (lf 958563) (lf 130851816718356) (lf 958563) (lf 958563))) (node (node (lf 84023517438318590189256710) (lf 107214464483380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058197) (lf 6420223628153316507676) (lf 12685058197) (lf 12685058197)) (node (lf 6241869851) (lf 15972884590) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315186360) (lf 12617023548) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 1008913530189774888) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 7084360464600666636328) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134604257418583777378) (lf 1152996279988224008) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841377) (lf 140753058660456) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1035951072684589152) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695665) (lf 98415686483980) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389501029) (lf 103363622961166) (lf 8389501029) (lf 8389501029))) (node (node (lf 97316511015049) (lf 3375461) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583343) (lf 1144024266179592264) (lf 16040583343) (lf 16040583343)) (node (lf 15101141137) (lf 1112519961656279088) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 846761398515499034) (lf 1859795) (lf 1859795))) (node (node (lf 3825410057) (lf 878304192119652376) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 7822203199355556839452) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 1112519965414375528) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 13288128580) (lf 16846250171) (lf 16846250171))) (node (node (lf 6375858207) (lf 1144021519279570988) (lf 6375858207) (lf 6375858207)) (node (lf 95509714830349899919622172) (lf 7084360466799689891884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407277777123) (lf 8191020978444014092300) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926620958785) (lf 9445804950002544263272) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740205152082650513412) (lf 3178813) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128655344124076) (lf 774702708455473176) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940559313576148996) (lf 9529876494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960495) (lf 140747018862606) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 8264843990133075312664) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51132995625029) (lf 2023492) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 1071941381092245530) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421711769747) (lf 878307490923020316) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 7822284264148849655836) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 666607517815701512) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 1062977062656868420) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4362330137) (lf 1008913530995081268) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 9371954901322555981888) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731273498665) (lf 8707655913298387664908) (lf 57731273498665) (lf 57731273498665)) (lf 1157564758855778496)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 98967590600836) (lf 1026927930309902400) (lf 98967590600836) (lf 98967590600836)) (node (lf 4228243487) (lf 9150621013826612281444) (lf 4228243487) (lf 4228243487)) (node (lf 128108608430249) (lf 140746884644876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 221195) (lf 3457353) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 756691608480841758) (lf 15906250925) (lf 15906250925)) (node (lf 1646665) (lf 1044933529773604884) (lf 1646665) (lf 1646665)) (node (lf 8657952873) (lf 8560136008302017871892) (lf 8657952873) (lf 8657952873))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 9371900836136794882072) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 1466460) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710259515496) (lf 127555160834096) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129237069837) (lf 1035935127282958366) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819341499) (lf 9371954881531346681884) (lf 12819341499) (lf 12819341499)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985951) (lf 9445804931310846591046) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 98415418245128) (lf 4362575921) (lf 4362575921)) (node (lf 16040960235) (lf 81373390077966) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3178845) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702695) (lf 1116987275252531244) (lf 11879702695) (lf 11879702695)) (node (lf 876635) (lf 846773490995847216) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 1153002877057990676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429659287) (lf 116561319952468) (lf 14429659287) (lf 14429659287)) (node (lf 516153) (lf 8264898035527627112476) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 17181892736) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 1153024867290349628) (lf 8389615707) (lf 8389615707))) (node (node (lf 846763051944411276) (lf 1135014319756378152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860077) (lf 9371810772940340330536) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132963) (lf 8781695088973470040072) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 1044957166320730204) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208351879) (lf 3473717) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 1035953271707844708) (lf 12416524425) (lf 12416524425)) (node (lf 1153027620231151792) (lf 16577036300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13429788191944845590572) (lf 999877188910612494) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940489) (lf 3359079) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715618958) (lf 1117015862554853472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1835152) (lf 12616958003) (lf 1835152) (lf 1835152)) (node (lf 2007157) (lf 108861986488346) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 963877532842246168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1368215) (lf 8486285986010308657180) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 1153052355081461870) (lf 1826911) (lf 1826911)) (node (lf 70926889607261) (lf 753732) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 122606218076303) (lf 900827139535339566) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 7379562416274619760686) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608413863) (lf 6936669403027247153164) (lf 128108608413863) (lf 128108608413863)) (lf 141304359002305))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350157) (lf 1026904287588679704) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687899719) (lf 1112518859862933518) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 1152999578523107342) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 7084261376612771282968) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327672045589) (lf 127555362160708) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549845) (lf 8781713113267584204826) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073885339) (lf 1008913529384468508) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 9298023790048298139676) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 9445426594857286320136) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653501) (lf 1153051255569743940) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509797401) (lf 1135014320561684532) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500755017) (lf 846753701934104588) (lf 66527500755017) (lf 66527500755017)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 125356406571140) (lf 1135014321366990912) (lf 125356406571140) (lf 125356406571140)) (node (lf 12953575599) (lf 806222407751811080) (lf 12953575599) (lf 12953575599)) (node (lf 136904835670185) (lf 1071933684510851084) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1206988891270258698) (lf 3260747) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12684992653) (lf 810740301567524904) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 1153002877057654804) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726385) (lf 1044916484390289428) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 15570108467) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259417144) (lf 999895880608481328) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6241361941) (lf 878296496611885096) (lf 6241361941) (lf 6241361941)) (node (lf 12819325083) (lf 9150620974244193681436) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 122054918258696) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 15972810844) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 1144030866671910996) (lf 57727649128457) (lf 57727649128457)) (node (lf 8657575985) (lf 1152996279987888136) (lf 8657575985) (lf 8657575985)) (node (lf 16040943843) (lf 9445399576558056931342) (lf 16040943843) (lf 16040943843))) (node (node (lf 96217938927759) (lf 3293533) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 954862086713409588) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 891809487940640816) (lf 1925339) (lf 1925339)) (node (lf 2007251) (lf 9445795896623801139220) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 126456924602470) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 9297915703657241051164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1126021967331868826) (lf 140749501890652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8255135803) (lf 127555966140476) (lf 8255135803) (lf 8255135803))) (node (node (lf 103364630315148) (lf 878304193461829676) (lf 103364630315148) (lf 103364630315148)) (node (lf 68723839311925) (lf 9371846801737359360040) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 639588117464072204) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 1071986461069115484) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 1117019164512288870) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 1112516660705427468) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 8191246159524894654478) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1117019161089736806) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 103360267518003) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 10335518746) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165338640520) (lf 1116999920173121560) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 9445363544462503018504) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 15972810820) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 855771350710796430) (lf 1116999921649516590) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665309) (lf 9371846811632964010042) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870068535266394278) (lf 693631314603229196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751841))) (node (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450157) (lf 756690508969213980) (lf 1450157) (lf 1450157)) (node (lf 98530627489893313900199942) (lf 81368424275988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485287) (lf 9445795893325266255886) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390276241) (lf 7822203197156533583896) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509764628) (lf 140749501890628) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443416757) (lf 11811717168) (lf 16443416757) (lf 16443416757))) (node (node (lf 837756402579759250) (lf 1135014318951071772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 9150485866255372320796) (lf 12953526425) (lf 12953526425)) (node (lf 1008928926708973726) (lf 8191147077034557440008) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153060609606975676) (lf 127556637229126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1297089471254331416) (lf 954870335869190202) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401697964) (lf 9371900862525073948744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500738633) (lf 1044912086343778316) (lf 66527500738633) (lf 66527500738633)) (lf 3211529)))) (node (node (node (node (lf 1409359877) (lf 3227927) (lf 1409359877) (lf 1409359877)) (node (lf 6912548903) (lf 1008916280780783688) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 792708304630841352) (lf 12819325087) (lf 12819325087)) (node (lf 9150634525732254580904) (lf 9445732841830971326476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774704907479523460) (lf 3473749) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 1008898685172187176) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 10335182874) (lf 15638012103) (lf 15638012103)) (node (lf 13577380159482921549872) (lf 9932865556) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 7822230220957885309060) (lf 107212988088350) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685090997) (lf 8264852999531353325596) (lf 12685090997) (lf 12685090997)) (node (lf 1794139) (lf 15839158380) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 8560289146082511536176) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537050976269) (lf 878307491728326696) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 8264898036627138740254) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520133) (lf 140746616209416) (lf 59930162520133) (lf 59930162520133)) (node (lf 9408965512754617893054) (lf 130856782774366) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 11879653543) (lf 1117010368419266646) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744817) (lf 1112467182681440268) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056427) (lf 693632414114856974) (lf 2056427) (lf 2056427))) (node (node (lf 95668115996815) (lf 3318163) (lf 95668115996815) (lf 95668115996815)) (node (lf 131403519221903) (lf 1116998270368809024) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 16577331248) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 8560081968405024210970) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 878287699444989976) (lf 1677910037) (lf 1677910037)) (node (lf 1515671) (lf 7084324429206577840156) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 1153043562411065438) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 999902477678247996) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080563215) (lf 1026927928967725100) (lf 2080563215) (lf 2080563215)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 6936642381429482881036) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 8781695136252470034526) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 40134925950983) (lf 3359035) (lf 40134925950983) (lf 40134925950983)) (node (lf 15772016813) (lf 1144050657881211000) (lf 15772016813) (lf 15772016813)) (node (lf 1728707) (lf 1153057303689166860) (lf 1728707) (lf 1728707)) (node (lf 138554371768492) (lf 122055320911886) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 5829873772398985314328) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 135802974158916) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 130852219371546) (lf 7852564565) (lf 7852564565))) (node (node (lf 85231410240267290920763402) (lf 878296495806578716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 7084387479601361141788) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 639585920051429384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 129749620588612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552427150) (lf 878307492533633076) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 9150539929242110165056) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908841) (lf 792710504794947596) (lf 1908841) (lf 1908841)) (lf 1157564759124410592))) (node (node (node (lf 6198790635083801870468) (lf 3260741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1548461) (lf 864776900026302492) (lf 1548461) (lf 1548461)) (node (lf 127008023060679) (lf 9932529684) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654017663206) (lf 8559982885914686996500) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 8265006119719660945432) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134154714497172) (lf 13288529990) (lf 134154714497172) (lf 134154714497172)) (node (lf 1040503) (lf 1071953475719954480) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952621714) (lf 878300893987373086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 8412670146501176623132) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 846751502910849032) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1062958370959097926) (lf 2089087) (lf 2089087))) (node (node (lf 1306097771362959395) (lf 1035935129162006586) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1564735) (lf 9371972920119112007752) (lf 1564735) (lf 1564735)) (node (lf 8121032745) (lf 891789698207891468) (lf 8121032745) (lf 8121032745)) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p38437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6a8b2c33f0891146638585189047208c07e88ff1029458e31f86cca2c310c41e3515f850209a2469c8f911a54576006820ea2b71c741aa5159846e403a473c8e70d5d455e01781a722ab039408e51538182004c0bf515184da43f28a7c0250b421fba87bc12b219d205e0e790f680d7240440b406980d60004034514d869611228a5c12b1fb94526401882f03f9451e080881991e220628a2c82311fe21e2453c8f9114d450e02280c9017545062308018a27f07d489ec82311fe20aa89dc2c9220520c64368830a14b1c2c85251398c7218dc3665137885e07ea89ac36d089144ce10a832306a944c614f81b9018144be01880a0a25b005c25c512b827a045a894c53102f5449e39f826aa24b1e4434151238dca1dea884c0312211448623086cca23f0a04132511d86ee112288dc5810a9144661ba844aa15f0c8c08d44ad895a12a48575117801e05f288ac0c520870a0482150ff806243fa889c0c520854446298817ea21f162c267510d808a032405e486991b621a2403c86d100d442e16490f8a2130a0405351078f1a1a0a417c8db105d441648088b0a20718ec34151018c7612e287fc281041d43f616490fb8c76099287cc63b04d543de07290f58a6205e2879c01d012943c638587070ae943be0ea8425018143b62e58680a1d7093c04250e981261ff43ff88ff1202208c3fb8161000a019a873c2bf0179439618b8214a1c7007403350e1822e0f8c08d50df830a434406d90a8904f236c41350dd8ece1db436650db84fe084a86cc2b504c9435e18a80188887110c1aa50d5859202f2423c8bf108d428e01290a2a1a709640a68084a1a3022c01181930125433e041808106f6054a866c21f1f95236645f88d8a1970dec0ab50c9896e15da863c1330a2d400e383842120051e6e383879aa18b1cac37f87a50cde1e1a861c31102120dc41964809901223fc3fa4899913212c2842c41b0895140e38285028ff323c43fc47278e0a1c9a486d08512194036382900ca183418c18d50bf86fe40321c6c5511e190576185815d071942f6185838ca1770cfc19d81d6a17321bc85bc90f121942d6382837d0e4142ce29581c902c142c61a58450a15f036c0b050ada1420252855c80b10f7240443d50a982c2429e7f787fca147428c04945038c2e140a852c4d70a31428e23290a1900e21b4440509f910e23c4406487590ea21dc485484d91f2213284ec0f70635217e487885e9cf3063c73c509b844a176284cc5af0d99425e0ee831aa0c31c141be9060a12b1c143098720a1271c1483050918832114283cc6fd06be41e2847c4250d01423637e86d51fce1c54451d0851145400611d8337200220d2845c1a51d1d214e1f082128fe31fc4429431b86120c6a844c7070e721e5a44ec9071139421e18883e506da1bc41965085921e23ca41dc8e31075420e43988f791f223da840c6ed0eed41fe41d88e311f541f6188836d065941ee1b486fd06121b5c83cc7150632077642588f483b307641a581dca0ef07dc83ac7ff20e7240441650718d821dca837c6f10eed41b63f88874a0d7106c22850698b2a16f2454c8a911ab238c46a50678e0a1b9c832833d0e41239638286eb06e61c823f9c7f311ca1aba410d055104141962ca85d8a0c721c4425c9071095400e3a2879a84670d6c184823320060c7242ac7f310aa0cda41cc8f91071233e48788cea0c31b9439048e191c6238282fc6c506a941760c68dd0a0b70c4c38387450d99416677e87531df1415e398838b86160e2a82ac90f1145414e39c8798a0a318d4132481b81fa21fc3bec8db10351de63be86b30ef12e9e1b2835f174d40ce38286e7207113f6382905088a71c1481941598d661b0c27e415182b20cfc0a8444f88a60cec227505186fa1ba4392504f81ca05e2826c6f30b79412e3ea841b0f3541261bd825aa08f00bc0504447888e10fc1aa50458536410e01880a290fb23c443e48598692112a420c3790e4d0ab61568337108223e442c448b88ba122a820c7050a070df439344fb89f61adc281503f8d661b0c27c484391c6210a81ec37b207704bc0ab503986fa1c9281bc10f09fd40d61bf8726a0670dfc3925031845216542eb502f8dce1c7a422c7ff12022112816c0bb017a020c040813708460dec7f1500f892a403a815c2b50d0140a622b85a10042119a3f7c09510021fbc43e8466a04f0db422650259006408e46d88b4a04318d425c501f8c5e12e280ec2890cb1406e3178658a033010480bc2a5015d405629884b8a0271d64327409581160252808c0d12015403e01e8066a01b1b9439140af811a02ba805c27b0145402615980bca00f095c04150058a161abc452890711cd220e47f8882a0070cdc4249001921e21527ffc4931ef93ff612580829ff7050c0fb4ff9808202ba7fbc25301053f9621387391fc93fd63fe8ff391fe20227f8c5610b193fbe47f88229fdb2094480880a9fd7236445f88049fd3100418583a107153f9e269850a9fcb1c1c2b587cd0f353f8e384822506a93f86210874507353f7e10380189fbb0ddc0ab467d8e0e19f47edc2290bb93f66335822105513f5e2f085f517793f5611285d69fa717842c785a69fa302740db4fcf86b20c241d9831884ab04bc28b424584aa09141aa4fcd86b20e7c21c4fcb8b1e170a387c6fd0e1d2be61ac836315f1) (ReplayFast.packedGroup 6 0x16742335251898642a2927c22f00cd43b631790eca49b0dcc3915235a46a468a8d6d1ad0659047e23c909f1ff1046608f800f0231492e1418212a4930a7c923c63504fa0992922c6510971490e29986cca4830b248e0523f91a222542d3523d851e09348d6523ba31a024a91cc62f246f0a3c32c5235a31a43ca919c1a109da23ba918c8010ff20192917c2830cb148b627680fca4573fd47fc52298ed61b32913c4ed08c9489640587ff012d488e26e856d0a2d48863a68656a43f10843a2879ea13316d484c521d8b2a175a90dc5a71176215a90cc4d70a2d475e26291d6904f209c25852178b3a196290ac237092e019c8dd8464a4270acc8e041658a4e0592908c5210a8d483e289813aa41b2204905c807012548264418878a40f16dc32c5205853e4702901c41d22cd480644287ff012547fe3778776a3fb220c3fa51eba3d647e28ecc03123b147ee3c88574a3f3036c0c68160a3ef1d241cd51f586aa47ce0988135003147c67f980aca3df209c40780aca3db08bc18150018b3e40028f5d145238547a613d90d8a3cf172c24351e5853e02ba8f1c04b003147862498464a3bf22bc2a351dda34e01fa04fc281013d476e2dc832ca3b309ec04f51d7806e405a8eac4b70cfd474e44d88d0a3a317cc2fa806690c3218443851cf8b7e4736282847ca3970acc05f51c98a42226248bc52702c521964328916a38f06840118098a38b12bc2a451c389da11a28d9c5bf0c3145be2df847ca2d7170423c514f805a092c03f5107803a024a86fc2450605435612282b30605434e01b80aca19b09cc87950b38b62171c2cd50a9806e02ba851c05121a941e643a875ea06f0144060502d84a60212800c1ff066d3f9e1528ff89f9b07244648fcb800a02b2487c5cb0915241e02880ba920b00dc3fe8ff3015d2406025845d236523fe00e900091f3011481648f18d7645ba477c08b214523b604790de8fdf00943f748eb804642a2474c457229d239e36b907891c706748b548db8c72441a465c02b21a5232604790b2918b1c0486648bf8dee40da43bc7011f95171638085c48b871c042e1446588ae1192234c45708d1119e22b846687130c2c1c4450b8e06142a389c7031fcd1bf637e87128e2f1bf438b47118dfa1c4238ac6fd0e291436381850c8f131bfc3c4478b8dfe1e2a3c2c6ff0f091e1e37f878688fb116423e415f811e057a0b2c08f02c9058e047816288eb116423a447b88b211ea23cc45908f10586047816081630234058431986120c6218ec309063902ae04680aa815b0234056447788b211da436c4011f99024e0458092812f022c04b409981160262432c87710c920f643b883c90b723e442d482990da20a240ec86d103920464368810903f240440f40e1918a0382455c8c51155228646288a083ff238c0ff48bb91c6232a447c8e3111d226e48388e6912f241c4824895920e2322430c90710c120fe487883e90d722fc43544d591b61352093c8f1024d002e478800a910f23c4443481391fe204a3f5c8ff0fd5224e47f88ba8d5f23bc357489191da1aba42dc8e90d5d215e47586ae89ab226c26a44b1912e12c2419c8950961207e44984b090272244258433790b60cda3f6c857066d07fe41981fe824f207c09340e190260382005c7ed00151fae3f5800a9ff312fc0468ff8a17f1c1485f50c58822431284dc7092135431e26f90c6a0a71c1c829509586fa4252833c60520cd41963849064a0971c1c8254ba786d22e9a81ac705206940be382902e90831c1442050398e0a40e2818c709206140a624b9028891b1174246448788ba121a3cbc7070f2d2be61b28af88f3f1c1c3cf47998e0e1e62271c45f09c51c9638287248e431c14390471f8e0a1c7a3cec7070f3903b618a80ec8e471c14391432d86220cb22ecc7090bb13f6e3848fda8bbb1c242ee45d58e1217527e7c6e11f9d3f563848fd48baf1c242eb45db8e12176a244c45d0911166e230859a84ab1c2c12a45158e16145228ec70b0a39145e38585168a371c2c28d51c185064142819c613206546fe0289008917b236c45e50a98116062c06d90a9013146f613b8264a37721ec3fb51b984ee084a8dbc20f0dea41f28dac22f0b3a084a8d9c02d00310ade15b8354a36309dc10851af857e1a028d6c033042546ae39f8268a34f011c8d351a9805a092c10951a780920d52800d0e300ca0d9c80047fb80520282044c86d0ff5021e043800d0111436631d90d8a34b1d642a451a3807a438a8d0c25106a90b2e02782cb0179467e376877aa33b136429b519b83960d5289cd1390cfd096612c835490bb0cdc43b885ca2471f9489187e6a333442c7f0913a904b24044125197850243f28cac63d04d541ce0fe88b1a0e622c28c9c6230c4216542ee5191816e1a0a8c1c531039e460a6e7cec71b9e06246f74ec7830a066c763518f846e01a28c6c7f70fff24043ff518b803a45628c4c4371e793cbe79487531e5d461e341826b1fc30c4c7f048b5916a236c43f51858066046a8c1c1792303004c05d517f8e861e6a874c01d21d145f61628354a2f71e4c1668682a2f31c2c026851aa2cb10648b281de87370c4c20f839aa2ef06640c3819d1bad45d616480c0a2e71d5c7ca51718846107c87c516f8d8218e42ec8686a2db2b0c55e87ad157d45ae254875722d3161c2a451678626)) (q (ReplayFast.packedGroup 6 0x7f483a90d0a7f301e40a8511985f644629fbc03d092601929fac22f17a54fce11d93f1a0fe1c529f7c033042d4fb6247927ea7d701dc10a53e989a613ca9f3c2f304c94f9622e84b896d706149664b6780a212225b2cb6516ce118c5b553e386ee11329f0c12f0a314f7e1a5833b02ad4f7644a88f4a25b44b40be53db801a08529ecc1dd06394ede17c844e97a700cc10a4bc994c629ec07b8a80978f07248694129825203b259fc6d50df92cf62b583bf884e1e721dcc3b9077e0eb45e94b3b967a0ea459d839f167d0ea659e83a307522f1a5dad3b7176a17a45d94bc5806e4c740334b3d967a2f141da8bc8a7af3d547bc84931b354f56092908ca7a709fc13253d1825a04a400c53cfa34e00629e6c02501294f2e2ff8aa0858f184410a42c385860b1c1aa53c9850616f27e6cfef1fe6130c7e653c7850609a29e2d1bb201d49fe012927ea78704cc00c53c1805a08529d1c03701554e869d193a0a77f01ec10a53bd8c8e2d0a976c6d725d94eee3f8890aa77323dc46f53b78bfe17b46004bbd8bd617f43008bbca76b00948568464a76712dc9d8c7090e0e19fa9d7c03700cd4eb625b8268a757014c24553a98066045290ac02124291fbe22b87ee91933fb446453a78c0e4192983c0330232045c1889306a74b123c26453a38bfa18042f98bbaa7434e842fa85ff17f94e865da85f117614e7e3fe8094a3e300dc8f887fca73b073c8a1539b837215da9cccfcb02c14e5e0d09373272b40942a3539390f6489a9c8c04108f14b2e0c192caa71f0e5c1cc8798826b04d40958080a71b1cfc9a0538b804a4c7a9c4d0230a994b6e01492daa70f1e042af5385808211da9c1c7590a9547e629391f8a7030a249bfc63504d14df645a854aa637191c321931aa6f720a445c5379916a151a9bbc01d006e42a405690e300ca103c09082d3043a23fa9bac39104d14dce01181a101254dc601e8476a6df063c966c025012520560a1818301b603f440a8ff31fde4b329b6c0e526d70e440be53698f3a1e5c19d93678d661c8a9b2c61720714d8e369870ea6c308a42eb535f8e72412e2b3904a8e771cec39e84b8a6bb0dfc0ab535b816e077a9acc4110f0d4d5e0068216a6ab128c025890ea6a71f9c3f286e520714d4631d91bca69f1ce43e68772a69b10548b3534b8db6150c3af534980a202f29a3c72b0f0d0d8e36d8363076e42729a2c6b30d6e159c28b834b0f354d0e1f890c2a64b1b543d793250df94d060b4839aa67f18bc32d533d8e721e6a052c0d10149446e290911aa6770004049483388b220ca99cc7910d094cde213879ea3a7474c2e153358c4a1d3432d500b8062402a999c14125494cc63178656a65f20ec427532b84764cac2d3532d896e1962995c895106d4ca60268446a64f1c44992d083087149f600f927ca64714c40d3904ea643007498fc19b01254c768f887f4a63712c48118544a47b16dc91e53198e0a186a98bc00b10014c560dd80ac906745ac3138832a62700f491dc01d24754c46293881ea1d70534875530f89860714058530d9fe64be2985c53103bd43962ce90e4819b03348ec53098c5e1a0a855c021097e124c86990ab08cd4c1e0718354a60b1cfc8b35303827a046a980c08900cd4bfe0e980baa5fb001403152fb8b2a1b32967c52f259d4be602084bf015920ce4438832a2570084232806509ca44aa97bc58303f54bd62ad850509114bce15280b091f3012c24588f90911405e2629016a5e313b491388b524214bbe3a985870a994bb61af8710a5d721fc440877d01124ba697480fca5c3009c01e849325c14ba60028064a5cf036c95652e58e8a10843cc52e3806e009c970d27d2376489a96fc1df083e05f2913c027244d4b7644b875ca5b7033496cc29501454b5e0e28583252d4b5601e801f092a45ac8fe927ca5a7408c25852d1a4224a3440888b8a59f18fc25c52cd806e12b2965c01f006e49f43fb87f5104a3fcc25650f7a1ee0202964c1bb21a5096609b851a818f01140634247848e0962963c7ff21a14b1640390d0a587130440942b781760adc05e52c186e20cb295fd2630131207640e88b8a57b118c50752bb82d209aa95cc0d7042a0c5c07d517d858245f295bc1d303aa0d5215bc423056d4ad626f8518a423160c90840c7818e4022959c7f70ffe441a958c0e70a1e138a957c33b03b54ab60de852b02c14aae21482fea477064c91d927ca55301340278354a2d712f48b5519b839a466a953c8a111214a96269850b09e6227445252a38a4e06ec0b0913d03ed4a8629381bb23de058294fc14d234d4a7642a88350479210e42182a8a537117480f5299837202b294bd28d03ee4a56417880ea52701541aa528d89864a32948c15114c512b60dd84ad01594a3e06d80fca51b0714056528b89224a02944c041097e06ec0c29287815a3fd404950158c5e4052942c37102ad4a0e01b8064a50300942d0927fa4c6024a93ec14300c949ee31d9014a4f309941348223083a0b3a93bc5cb0c3949d614d8031014d49ce14480a6a4e342848e1526f8efa200a926c6eb249949b69308ff8a4d7039400c5269822a1bdc08b526781ca2402932c09524c7428423352619016497e3ff8094a4bb18cc31886cca4b7196c25c874d0a3e152a92cc0db0316232292bc20f042616ec196525588f20a7c2df8680a4a7) (q (ReplayFast.packedGroup 6 0x483a919c28f240d135622b923281c30c3c07041ff861a07fa22dc45b09a9470e01391c291cf0c244734267850e099aa66c5e1299952ee1af94baa87700b4a1d5391897e4e42a53c40d294d17162f385c4a8631b5ca18537584fe4dd29aec12f26b923162f388c4a92f0f8ca4b53c78c6a4f1aa9fc63d0b354d0e3789342a14b04bc85250b38c6e42ca863c70b218d42563739094aa7b2b6c56187bb15b954ee1378095100a21aca8751ada35a0842a82c2832a0954e6248916aaa6f012c2508ffcaa6b127c266553381a654c625284ccaa5f04ac0ef552d89421332a95c59d0cb954a640192cc993f327c686552581a61332a90c417059d53be31a865a99f7094c0434c9f82ca327c046845703364c5c0208cfb2a4a0394046845703364c5c01a9521005653baa93c45d204119ce339855eaa4b451c63f5523a6da0e4413c93aca70f16049c3500781a6401aa2ac12f0a225152a90c457011a309401b819b262d3ff60168ffcaa1f09bca87551f8dea16f2a8ec62f214f0a6432c4165831e4dbc8538164a25b0ad48964165861e0c2c0b25317861e0c340129317259932c666184911961423e847867eaa331654a8c551b861e0c2401181a1020154663048fd4a28f0094187830926e613b48a35271804a49c49b951478342451c40048ef88ae23baa8bc30f061254560a180faaa270c2c18481a50eb20f22a87c30b06120664a8755118fae42faa87c42f07894bc60cb92f0aa1b09e41c782b104c5099e31a838f04cd542e14e80a2aa13160c29093969ffb034c7fe544b892249fa80cc041097e512c80c5507805a3ff2a82c02d04a6540e2db8212a39b16fc8e68576aa0342848e354ff8d6a1b9c2ee861ca9fb0dfc3915411819e00a402584a1282153ee0978488a9f30a24a2347fb819e1feaa7bd18d00d153d60828018a9e718d432c54f1806e4a32a77c45d003153b62908548a9d70a3c31a9206a9d309cc474512188be4482a73c497046e4c0481452e783064b9a947c183251d539692a87f4a05718ec81554e388b2148425d88128c731a0434284270c7215ac3cd4833892a20caa70c4c325e947de0ba91f684f709ec052538589264e122adc1c50986160c290855aa9bf00bc05354dda3ca0992980d3011101536e26b8514a587148496154d9892a45aa94bc1c5252d23c6478916690cb103439a838b10ca1e1a0eed4bb03ba4bb2a6bc0e502ed535622e80550031534e33d84b8a6a30ad49a854d18e621d7aa67c6d90e62191c3ae51778dc20c6a6e7d1771b9d4b0637b810f25815336110866b10ed532e36985f929930da43884b3f86d62cfaa63c3690bfe1c5aa62c85f20ad4c9e1b085ff0dae1f1499354c38dd24d92a60c6d10bfe1c42a5fc6dd063552f643a875ca9771b5c18c54b98fb252de1bc900ca96b04240d754018dae5002a59c6e50e3d52c639890bca95f10943ce51f18e561e22883d1f1220d52b643790b70f0d510e0c49442a957212c18c54a9912e23d2a53c7350f1152960e28ed8a567007401b92b300cd528e2ce927ea94317d493f549f893e243aa4cc6eb2931527620c844ca9370dcc196549986e61c9292ac4bf24a921a64348802a92f1bdc089907ca92b06140cd8ed6a92706140c98e7aa92320e411d548f8ff2018aa46c1bb037a397aa45c18d1ba9522622e845f27c124ce4998018a1ef1f2c806508586f21f4c842413588460204041813521ee05341118354a88f033ca23548780060582a42c229059d512e84f916a8ab7512c2ad548390222302a40c37b06a951fe281903500fd51f61f3844ea8f7066c04b547983760614058880b0ffe2094049800302bd51de016831f049e083aa3ac35522fa0e3c1315473872205da9b6c1a926d951c61938033041d51be01c8062a8db0c7c128820e978f130c5e3546b8062519aa34c031283d519e14b80a6a88b050c21781fc9ff7065c7fd443188625112343c63b0d0d43ae01690eaa8cb2f0c0308b14a8c7012c0415461872e098aa2fc3a503f5517609e81fca8b70e0c8af5459896a0062a2bc2bf2691030e13d80c284730cdc41d8238807f00fc0df80aca63b4c740325455a4d213e408b5453801a084aa28c4bd08f1513e01691b8a89b1284025848aa897230440880aca893149c0dd8162a88f00a405151fd807a125480791fd22d551163ab83c6a88706ec0fd882d105620947f980b1015612a40028160a883067489b543f80a2243aa1ec1a9102d50ee120820ea873409404b5437853250d631a9374a86716ec2d986cca8630d7c18e45c5843e163c2e2542f87d21de25e2c1c5178950b60e190d2a25b0e4413343958a6a0e54896542b893e13242b391e6a85316dc14d901aa4ab01047f9888324aa02ba061c0c30566028c00680bca84f032402290f722855096068900aa847149c0c48160a84306742c185212349507e14280a2a83b066404c541b804a119297ac52111263fcc2c1928d038a00d497a4479807a11e2a0cc2730129505e2328545916a1512a0ac1370a2d504e2db865ea8230204244812f219d503e0cd920b8a92482c45c40eb81d6138aa06c58b0991502e8538092a8131dbc32f5407888209241825405a72a025aa01c1250e2513de29e86db09ed1e163958784a8030d7c37e529380a64a4a9ffc07706f6053a9fecfcd0ff92fa60e7817e97bf2f7c2318be8a7f7) (ReplayFast.packedGroup 6 0x3632b08cd992c1f125c2498f76ac1b172c8f393ab0cfe423c28b86c30f35582e2618812ac133e9c6cf93551ef912c625890230a95581e3618772ac0b0f641345603849a55f2a27c24b289d58063a98f32824304840494c33986a30cc1aa55ffa526144c24655fd85165552845d08b1d554c7601b931cabf70c841aa53778fee202c9bb55f986220c4c1fa419f833e069475755f784ee0c0293bc49f24ed57d624f8f7aabe7359464e8d94abe30c8c94955ef8b3a46e2af6c869078d57ae09090f2abd30a2ca2a52658b3a4992af3c7050e0e1f9a47fc6bd0b79048626280370ffa20047f987f9015a02bc0908064881f172c47f93ab081e0912af2c4a509a123fe2e5890f0c424eac02a871d06aa103e15e87930d090486090840f054e23faaf1c27705fd40ae2e5902aabc3093418245b18b7216c43665565833645a2981c185037a55928b4c75322d14ab695681bd2605557675393131ef54436193955c826b0114064910d026a450a682ccb71a09458e135919522c5577e2ce8bd2abbb094c01684a31202041404255db833653b62c194ecabb3038c08e55d788ce57562ce9576aba70c5c1085543804a1684aa1538389da14849c1559f81c6567aae8c493234503c60788064a3fb08dc8fe55cf886e07f2ae6c31102354ab60c292ac8ccb19942ac55cb8e2e57264868786ab8f18fc13255c586da0d52ae1c59d0fdd3fde0168ff6a3d7149c8f555c181ce13e29e2c021205208dc9e2537bab7e4dec8fc55bf8a4e13b40c68546ab7b0c8c08c55bb8a3215f2adccf191e0a170478e55b78e161c1c2bd41918eb206442a455b582461c4aad9c7cf20a556c61fe825d07f156be20b844aab5b189c96150738b0650840ce9072a27f06f489f92e6ab571bcc27c545b8c4a516aad4c627097a204a802c4eb09ce4012975c0210286489c276819725d5569e117957c8f3b106c3ce55a5a7ea019a9c4d22709da065c9c4887eab4706f4295855eab43174c246559f81ca076aaced17d04c940ee863811d022e0dc481d559b87060f1a953c4d3254e4fa2accc0310502084a078c0f10fd548fe2c7923f0b85565e128831f28da084400d9252ab2b226c46888c4ab2709fc18f8216a60707dc06b9302ab231dec3f046878e0e1c241648686ab030534ac0558f87da0852ac6c41907ce1122ac5c6c70b7956261db81dcab0f03a400c46c986220852284c0032845090618886b90d9216f410a413f8056052c0718116824f093c120835480870364021813f0a12049aac2c1a902f9560e0958354ab030c8c9d4557f8032038c8be55458296038c09d413182625512abec27f28e155ee0de9574aaf309fc87e53ad805a093c9d6557784fe5552abac187226d55ce1669036aae31e4489d522d831200840a180db245946060e7918102fd55be8638018aadb47dc13555698a4e55a2ab5c1fd116215321fdc297064e06b41fd55698312151aab3c2cd03aa0302ab2c4370b0a07eaab1c8af2841477e2908583032e13b48ef51a184864682ab0c39104fe098a9d6c323041d208e0a192e70306036c4115117850a0e440d593ad222e029aaafc14315e948460cb9210aabb03940d493a8a42313b4908554f8a62553aaadc5b90d99554e8638900aa8f10642245545883e05c40ed550f833a160ca1088b1226d54060cc81faa6f3161c21981faa6e3011402884a6a5ff083400c524f8622085a91bc035249e514a8a3cfdb093e175a8a2c1b72a9e06d279fc04d25fd3b1e293818f0a91340e25b865a99af013c15b4cc3857602fa65bc7090e1632c6028848c902f06040cc81931d8e3cfc40b8e8c995f13b49bc922689af135c27c4ca9813242842324ca7a44e45148fc4c9f9a1e13b46404c9daa02489a643c635246d31d6384848c98e7066c9084c67897a4dc207dc14324fa001407d45e790021fe43fe88830976468c2f38478985b14ac0de8162983f0c54189817c983704c409593a891f3189491043c5a2420062183c6350cad057e1418c9f02be319a0b2c09910d20f120afc15f02ca551c0128093100a21aca878cce82cb554c0af8cd7060e32bc63a81a5006618d432c85b70b3a330c93f848f1962125c65b88f9183d057e0af859d060e50dcaa28ca924fe125c248848f185a059460d8c87193930b61838c2d190e340a0afd43702be05948a38c72990f00b447cc0c911f1057e01295450126200440c8ca702be06e48a18c2d2a265554643555981ca06a401983270239490e06495309a6714d49214ca9995205946994ca98b6e32a2661c5b71985480e134920304c93306259801898eb31d48a38cc0aaaf18d432e553b896e197266bc02519ae54ec6604c7398e655560198327042d554e64f921318cd502e008820e82bf0c3c1858025030a502c0af5551863e0842aa7c0e502fd55360cd8193190d552e385813706a955261fb816907f94c663849318aa8f06640cd8cd6aa8b066c0c28ca6aa8712442334d338b6e34caaa0c12b02a5545e2ce874d0cbd51561938210a64f04cca2a532586ca4c92256c18309594a860c492a0a3d7009c8f5526b806649aa951c18925452f1617293268773130c5e243a987720ea2803c4a5200d544e00f9516a98309d4a895385897e4e120eec35f03b951260c49448a83b1edca604bbd803a507240ac01f10292ed65de8bb4a6b7108c9ad520f80a6)))) (q (q (ReplayFast.packedGroup 6 0x949328c870a2157ae9f284a6a9471b943bb523d84fa196a739c7572235351631792209a870254400887d2c85144607d85112a663e8a288c12101f6009416885111a8635147398dad2bd64d447e1421b8436164c9954511849a00ccafe8121824214440cc94a2824314441ce80fb004a0b4491e8d431a8a39cc9a881291f8636b409081a51f6548f62888199247958763ab854c8d7b1af493f55f7806609348dc523d80660934af7927e8a231444afb923d2946066c7a0523da47a57dab0cc5dd0c3557de28896189cd7130c98e45118a2257dcb0e8e6b294609b40128181030a066c019963b11020224ae18da0ac7758ec7714e6bac3a57dc73594a2ac3b57dc07d8dad1ce65874117964525655876b23961d24fd591e07d964583363eca772c1851dc9590e23396418b3a321ab1fc0fb1f45528ea518c86ac7b06eca11563b81ca119c232859d09ca4cb432f817d07b20472b1cc53126d9586607d8f38a3bb052c8ee4e6b833639aaafbc26d049a51c2ae1c02528e208bc9d746bf8d7e13e29e7ce6301f703ecb0c46bd8b3a513a094c2770d7903ee13680fb02524f3c125802d01a6513c10786f520fa0c129e7c0fb0252570c13686410d7b092c0169463289e083c9d686f50b7a1af423086c10b2e480c13280e505624f3a94fc02b01064a7c04351e388ba478aae1c12901f6095c01695f701a6129480380872b4a0124023963504da58dcae18622ac6f0dfc0a95635a8c60c041828417088e4f8ab19d24d0e4658c63738214ac5f09dc1588300ac530d5472483032c43106c3415619abb203ea92fc02524bd57deafb80fb005a095cafed5ef0fdd57de07d802d04ae09b4a3180d3094a401c18083052b4a4eb420b91a69c930ae472455cd862a5732094c0fb02525766ae1944eab8b06a482755a58e121c14310555d86a60d040a954638622083a9dec1cf01754a0e158843b05f930ce2509462825309b407d864101a630cc941824b005a513ca869477041e0c4419485bd0d7a1b1c230859723ba469c00c937502514a0e125802d01a612948039407010e011c0a94e49857a0d52619c0fb0a23092cabe40fb9c9203ec2ef80cb237e4dda07dc0fb1866144291bc59d2bf930ce06582b304ee02fc05e8263009e013420f9237049209346195237856657da724c0250a2216842338881100e03ec9a8938b0d123692288c0fb0a2236626bfcff90cd64e42288d2370a21359e0cc819b1afd144612680fb004a024413b8d6701321ff44008ff310fa119c2ce821128a646e428880331c920a7c17f8263210e0f340db93bc9acf093407d81991acd48de07d92372c5e066c6d0523784ea03ec126962f1acf066c0c98d672afa35fa724c49f1aba3fe46c640fb8c82009407d85df205222040448e49019623a413682b3017e02f40068035009e013491b90e3045e0bf4107841919161bd447f4e49a0522204044880710f23fcc012928111d209b413a955d264243440c28e49006e4a0c87181e1045e434c262963326a23a9a724ce492b4a5584714555da05221e4440880701124a04474826d04ea3fcc012829f264243440c2955d1c9238c4ad2d471045e01a409e910d1c79565e1c88262aabb00dc94181e101554dde25384cca26700cc364804d22653226223830281f703ec06580251912025440087f90fde16749bb80cb006a40229bbd0e3045e58a207dc0fb26ee398401b923b1d45553618b95a4a6ef322407d8025012a20043fc87ef0b3a57f43fe8ff3100a21ac1688f371cc2346c68b8199006e57ac94695a51f4a3e6c18b94992c423e9c3c8858b0fce1f7c214874d07952f3611791b881f732241268025012a20043fc87ef0b3a4d4413b91b9246e084401983170a2203ec065962881f7009404a88010ff2127caae881905a203ec7178c8318fe57aa288c59d049a09dc1088311237200cc9a893190c3a188c37583730c8e46b45e6950d210e0f6417f8269055e18f431f83551fb61b34288848899170c44ae24c8984ea09b432080251912322c06582b3017a00d491d9377012649fc400859d0ff248da9bbc2b3030a066c9bb8e8f2ac239fa9bbc2b304c60c4c8de863d2bb23d02645d62f191209d4136819b032639ac755803703360094b19822f00ce1fdc43d84670b3a55547a04c8984da093464480cb2c313226b17824d04ea09b40cd81932c6258cc746826d04ea0934b19819326a23a9ca86826d04ea0934b1981930336060426294932a9a32246458c8d2ac24dd41c89377055e12dc0be887b01d2565c1aa563383364d44012803328e246e42ce846710f222047f980892506078486984c51e8958c6718824d28e23922b17c64924fd58b61599560a2070ad488155d9806655dc193957d0b3a41342de823f049249fc358947503025762b15d2370181436644187fc87370e6c86c562984ee0acca2980bcac4f3e7c0e78edea3630c5c8d840fb832603eab12c44505fd588e019957d041e0c8c22656218eaa10cc1e54f898efe45b43d787b5159d36c67c48db10922364a7c4c4971f11564635886bb0e0e56421cdc2bf21f244ec13c87450735587e189826aac3b1674af453f386d24fcab0dcd9709263dd2b0cc2b30601585e6ca84931ee558561a485dc9f13124c7c44fff9ffe367a850d1c72142470ab09cf9309223dcab08c4971f25583eb0796110922) (q (ReplayFast.packedGroup 6 0xc961288324a56314b4958541d808e5512896c63b2259135e37484d6a6b70da4a0e52b582564d6a099c133256943a604790e8a5d3007c97452b9801e4ae2b8ac74109715c4e24886bcae2313ac91f533b8de2085297ad2f50ab61ff499d570f8f1a19fab86c0410f225c2e341867f053e16fc08f57098f2247548fd57079fea4c82b82c49f09a15c0e261808d1fe6204c003928cae034ef40d956ff8b163cd2ad4c4592b515bf60e883972a9d5bee3fe8801110621f49c885e108cd5be623388b50a91166e2e8859aa653439c1659328aa63033ca9856f78cfe423c8bf54e589265392a23c281288d5bd62499254ade721e44419538ade30e0c9e356ef893e1322979c4c525e5463e24b918eaddb032c05e5219890e4eac90c512d84f244b2b75c7532dd31d6479e56e784fe09a28e3c4ed03424e548e34a9385ca2a4a780cf011ece3dbc34d8efc9e035b9c77d86951e015b9e34c86971ed55b963bf8558adc7413437986c709f15b861f396df87a209a2b6ece5509223982ac7d58f04255b6e2128798adb303dc74956d7883a09a2b69c7c52da55b563d587b30f4a2fb2b69c7bf18215b463d187ad17c95b3e7cc8f5909da3aa2b66cef71e1613b474156cb868e1b2c28b56c985de0dd4ad74bcb8f561ecc5e55325880e4c92906c025241a11a2b63c19725ad4b1e963880a800331cc0cd92d111720004b62c807263d4e0e0d1938281e3007c07856c382864a5a894d14522515b06247940cad7f14c49f25273805e49cab5ecff3202d5aee01284570116149c40987fd2d255ae612e80bead6f073c2bc52fb8a5a14bc25b8791267e196433f876b25f55ad614e96b38ede4cfab58c0292a153fae7f5947aad5f034426644cb920e132c2b48b66ad5b1594267521b8b221914396921a8cbf0a1c32f4b37966e02745535595803a0262ac4c1bb25f1471604b88051006236481191c50c9d5606063812096bf0de437387dd0e450f163dd958882971c042c79594821f13ec07295810d7e2cec81f802d234e0f14087814b024e085400c86f322410f1627d80e50d7e2cec81f926907891afe35886be96771b2c35c84f887532cec1d48b5f16ae0e845ac4b5f87660e9c5af56abad565ab45f187b318155ab63d887c917dd5aae3e287c30f562f9ab54c12b025a02eab53c7a315815a967c48ad28b3718c42cd56a3a6a23ceab50c49120315a7e05e842301755a6eb4d8e132d3b064c755569b832e066c6e456998e6a0e2ab4bc2df08715a562b184b8ad27063c0495691806e06ec95080032639573e2c395cead1f137c09980ec95371ba43914a9595360b7454a568d883610543a5568b80a2122a04dc34506725a2404d85b704b5026e1889045053649d404d8216ad130c44018829b041d2a8e2f485ff15455a0eb418d1ead0f1b2c1a38cfd0a2e2d9ab42c31322150fde14c83f6ad070c4c9e3568184da59f2b3fc2872cfb0c4c9bf567b84a616f2b3cc42f137159de1408aff868a0d0c189826304d218ec16741e195fe07a40f08b6895ff2bfc0f28ae0a7030c4c9c0567584ee098ab39c2f304c54c36b388cbaa6170d0c1a38313062a05dc9858c1ea2234c343fe4c31a22230c2b38c31304fa4dfaa75c277049653aab37c143190159b615f862f0d01478e18a91e2a30314c48c050c186b20e7c860886ca22306e4888566b96de0eac5af566986720d1c0ab566781b64a82b32c11706e20472b31c33d06921132ab7c05108ba55bc5b356618ffa4e2ab2fd0dd0f2b1fa43f2871d0f2a0d52b2ec5990bad596e4478856acb31bd43665657832e37ca192c3250b720842b2ac0e50369209e0c28ecc8a5714ac4138c2ca4134824a6c52c58ea6161c2a692c51171594e29881cf0aed59463a6854ca9b300f4a6c559784f2565ab27c38302fd59362499312ac97141463356498a62073c0bc5647839e553aac2c0e52b095916293818922d120ce01e84bd1065508e3aa9422ac870e440db563f86d208ea120d463051e0902afec12f0a3545be8b7861cabb30f3c0be55c39bfa124470454eb805a518a772c19b1dc951860c28ee6a86b137428b48178336205a9e7c5690a2d417e0bf817907a20f6c1824da384f209925e6c6bb20bd1af635e95d9279e1af45e680fb1b452f3607d8d9b0066009404a880110fa119c2ce87f9179a4eba93ec03724f9508e21983c6a46f4c2c0be51b787da046a6a1c24b005a46dca274c9189da3e5235ecc91246e350c35e5237992203ec9e78da3abfa366a6a1c0fb0493064c752423f849208fc1aa4c918242177c6a1826d192204a26a1c033279e03ec6d18d431b353f2e15894609e8706ec7e594229a8749fc2ce8d429b4709b49e78da301f63a3e0cc819b1e85368e6d1923724fd368e193803301f600946d195c30fee21ec233859d042d368e0cd8da29a872f349594c91849651c2090d4eb192204840128d4304da321c2ce927f032606640c28e8f286a39fab1dc04b09421222a75cc912c7d4fee1a7833d02a53ff600c822706a93246a75812101f658ec12b93cf01a632442528025012a1ff4400888310fa119c2ce861d0b7e4e44a9a8f789923095c069826d06020c1420b84a5010e0ddc21484d10afe04f4ad280fb1922064c9fd4c919922469c7fe563b81f6366c09093cf2bfb00dc91d80fb1d49499629285488a2346ac90141218242) (ReplayFast.packedGroup 6 0x10fc0848c6f035e01e48054c6f86e234c2241c27b06e231b4082810929ae31bc0638156819b31b4066818104f60414a6b8c6f0196120a066c0cd00ae3532066cfdd03020dc40ab80cd17093f76126837121861bd41968fdd04f640c4b394e39831238e27eec1052062060413d837106220c0420b8fdd1915430e81883712186186c8d4c6eb2359430e818843f1a763114180503185f20604861848386e2054c0c0827b06e20c44082904709062e148188c8aa18747646e7504f843a58fc1b486d527e140c6a6b8cd718dd3f5e13d82629647155ca01443f887e1bd41b8832b16453b262db8622981f303c7978f38981f1d5c3aa8f5e96f32e643d58b9c96eb2e643e18b8c887f10fc6074b7396e62de429e8b749a9b40c476481891e81303e60793e3082e09ec6a6962e981f4f8c20b827b181d10fe1b8843f0496055a21fc057087e569468e443f86e20c4421f832d04f64a147eb929ea06306740c38ee29fbb47647ee40578bbe526402b4fdd9b9e335c0bb405784f6015c7ebc2f31a9b0be41314b978ba618bc115868296672e5c2ff85e916652e5e59a85ed172d31be20c81d6977701cc0ab4aa389c61d2c366422b8e0e106c6454057954631bc180805704164f2c1154ad7820a4504864845d0bb12a8e1158c6f1a762a8a115cc6f045634ec56b8bba9a77105c384822919152b5e1158c6f0bbe0dc41888d3b154a17b456b4d3b8e12392481841d782ee075a241c41929ae373a115c27b04c631bc02b85df06e20c441058a5127422eec3848c6d0456432424185d90bb618dcb144d318212053a637c24b2509015e13d805705de303e17a8262980317842f985f11801015e6078057188b01e47ee4057981e167462282eb17761c245e68c6d219208ac03984831916015c20c80be979b16742f88bcc98db0dc40a94c45abde00cc8d44c0f8b3a4e825fec32d0d6e03b25fdcbfb0bd617f46074bfb97fa17a45fd4177a46e05da61fc4b504d52f364d685f514a12eeeb9c8fd71776303a5dcc5430a8228b2115c22b21912ece02780bc968758fc3688b4297632ecc5d885ed0c022fea5d8cbb3176217ac5dc4bb38bc217d42f98bb2968741fc3874b2586d21e2a13dc371082a112413b827b179a0abcae3427b882a4f8c13d8c3f0fb61c1c384837108922c9413b91a906562d0c102935102ae03345c28c4518da01cc864895f12f225cc4bb865b0c9619a46a64c6d8e0a1c243108bb51a39311625a8261219201b4180427b86e21054224827723520cac592827b0622448486491a7229530fe20a8371089230fc8e082f3099d30fe20a837108921c1c382827723520cac9f1877b0fbd2d0e2248277235a513c8654b2586e2430c08486f51647513c0a7427b84f60dc420a844904ee0abc8d495c7164a4d3213dc371082a11249f1813d19162f34358934d065a430c8278277021a12cc25b853104ca432413d82f305660bbc01a91b90b3a2e14267857f0fb6340c6988b4318a2311461f8c59038a1d645914b4396864a5c6364b43a52e31bc63182750eb22d0a698cb851e6a314c6988d3b19b309d43ac91c4970b2e14628819d18892e160cd819919b12c961a8832b0622413c25987490a662c9486486cd041608aca9f4b25896612dc864822704c92c7658e8b251706155c5c74b258aaa154c5c24b1d963e2c742a88b24aeb711fc28c54f586d242328d4c371065a053c37a91a8a1930434a7a42d588060b5233dc4b70afa432433d84250b161e62b62d6c511714b460cb92d0aeb3405479a5757806e156a9cdc08d1fe6204c056851f27355d5640894f09cd7071473557539fea4a32930c02524c24a322f3c5e724fd5d463318478acdb18d414193c70cb2196c2dd85b30a221cfc89086cd0a6612e2931c02124c643ca9d3c62f05960afcb3693a7017e1a0c7f28656ae17010425f970aae9f1c7c81786e50cad5d3606584cea2934c840cd91489fd30714979486195125d34ba58a8485ab0b547f4886108715d36544974d298e29daba6ca89040a500453d574b8da617c4388478b8cde1eac2088711121a1e2aba4c7410f2d5d1e2769396ae8b088c16754a5892e03ea8bcc90722f202eaa46d48d294a38f2ba1c6d725da4b7696e88f4a4071d24901402f805e40425dfcbbf0f562f0aba0c45d094d5cfe36386c10a6d16162c385851f215cf636386b509f15cee095856b03b52eee2f68bba90eb21d438857398bfe17a42f88bb8ae6f1cd43c357358c1a426ab99c6692e555cc63308fdaae5f583c7a94485a18e006424281390a355cb6337972b8f0e1a84b94c8e112255c9e33586a111be234c47b85c30d4e1c42a6fc1ad29bd539e01094e6ae4b069c8845201803a48049c857238d0619fc11485d8a5eb130c0cd92f49f9b06147e687fd16d5558e29095a92ac5551642f9544ae4349647f68bc6ae3f13b4a84571d8c6a480a166c2cd0181136e26d84d902f9537e14e94dea7fb5a4c0c793fcae37234c46f4875a7721a823b1c7bf074a10e443a94ce85a70874169823a8ec31d843528762ae330c441b78354ac031ecc6065173a2e6580479c51738eaa45ca1ccc39922c5425e36b909725d95c5e21c908325d95b4619e834f02ad3a360cd81931d194a0e3d796d084f309e494140438382010a411c01f1045501e1459406a28f08a48a3459b8b66166aaa2c40d2d31))) (q (ReplayFast.packedGroup 6 0x22ac48a48a188521f84b698f3c90a31baca4d484f82d202dc0ec413982724f0a410c8bb109d052609184d301ee143441081488d570f7c98244f38db60c6c42887f11142242c27986ab0ebd2fd608b811b064e06d25f4c0c9099d2e6625084c8972f05dc6714b938e9a482a0bbc177261a347a58dc49302411b2e24984788997036c95141779976509465d817701f631320bbcb951976123c26586cb173230845ba802506860d1c1898315182e4a240208c1d02ee060496687fd1fe64a3461892f88d9730542498c4a899731342478cbb17f21b2c58d80cb09952c6e64f8b1b03024c2c13d4b1b804a2fd45f48cbb06224b34400887d08d216745cb46cb8d721b2c2478bf909fe0d1c5ca834306260c54b658b6703be327c58d818103624b340bf87fd1006147c7f9902309922e4c2bf8547185d2c6e1a3834303be4c2c13d948d16352fe635c86cb09f20d1c5ca833902ae0c4418a918497eb313468c8cbb01f62e5424b8c2697e70be43f44be984ee32ea5ddc627098a22625ccc49319f92e5e1268210972b53ac65d4b939a2653c46344b8186260c542988be896ff1e448914a75830a06ec53a4b75819613325b9c2cf04d52d86a328c0696ab5b54b698bf0920b24148794b53892e1af25a8c01d23f92d3e28c857a969b007404a918d2ba12d1e02096bc968321cc47b871696730314b3b4b2d8bde2942567cacf15a21e8c5694b2b96562cd43008b76965717fc2fe8b2a964b009485684689643117c28040cd964203345c54b218f861ef45cc420d841a1bd418892ff28b2330456bc74b22412a8e3d18aa895071e945cd4a79882e0bcc2284913a952027a421c68d0eb91026204838a904f209c6f9478988361e6a2a0c0a701a9138e20d87d308a110fe21f96571b8109eea49827a89072dcc24185430a7e2fe2241cbf50a822fca21fc19b03263a52038c02300e10b5e3118fe30c31015e1b882d700ad102e1a88cd68317062c0c7818d1b99062e70c818b1d5d0b5e193815284f7370ca458e0480e306849b9926f0205015e1b8805700e208ae1a4844882bb249416d8920820b102c0ae409f8762534203ac96512d625e44b789750daa2432038c4e30bbe52642718bfd013e52d421f8aa300ae04142ef904900ea01c403e8205021a05542fb8975003105564b88018821b25a400c410589c62ff404f94b51546120c08286f50f1104165518bfd013e52d427193a11666177c1b88105065a1ad42ec8c4502aa00b46194105821a2dd41a6822b04f64b041b88bbb020904362718bfd013e52d4551848300ae1bc48438b470f120434600848315462ff404f94b509c61bc484380570f120b5c086c10d0bbe4124038807d15ae2fea16bc48316ea2a8c5fe809f296a138c3788057168e1e249d082d7083208ac6228a7915111e262ef8205166641942ca85d7172e41a216bc4e317fa027ca5a8aa316ea10641ff848304564b0459c86a505ae1b545bf85ff040a2cb216bcb2117362d445c88555041608143d8866f0f122d0459a891305ae087442144e397fa027ca5a8aa300ae0dc427186f1168e2c9454192c1169a2a0436a8a88964b1f643914a8380ae138c5a38bfd013e52d45518b75083208ac13d8b2515062d361b88b4982ae01e42644b178cde4d62541ca8318de2c5c53e4b478fb6113a592c057164a1e842274b2595462dd45fe809f296a08ac13d848307fe2d841318b9b0e6a08045924b398da61b7c5c04b17921a2a32271c27b0456120c5ba8bfd162e10fc9428c6d25820d34082804b06564b041a68311167209ac8b184b709c52ce620c93e12bfa13742bc4b179fae082c5fe809f296a2a8c5ba841907fe120c115805704f64b0422787a10fba2d4c59c8b47162e2d545a88b4d0dbe080459394c911e642dc8f893470a9e155c330866916922d3c12a95fd0d8e11fc31185d696734b041ff820b16a62ce45ca8b7f1722431469d8d4c96730ffc1058b530db20dc45c98b9b04022ce410e836929920b6c47d883b047a2e7602c81569727191c33790c51226238434e4b5396c62e745a98b9317321cd43378787122223dc9b150318c8e5ca434f490d8f5a2432805c07702ad3f765458a8d0f462a227ebc4831fad36ee30894989a771b5436d8b98987f52444884b2597362d4459a82db2e5929e653c8a8d18de29dc54285f11649027e5fe8d3b18da043404f8bfd250a09ec241843f00ee01b461f92ff2b31353648888f70e1d34ee08481b297fb2dd420c827b06e22ff425b817b0212054a637ca8314ea1554546490d8e1e2434a534c0197162e1c2fc8b2e97fb120c13d826a97f730045fd4aa383022dd420c827b18da535c6e7818118da0a0408680a6820b0cac082810d062243248a084b3096a52245514b7580ae0dc4224448380ae0dc420b8448887f0dc40828bfc85d70154ad0422d9ed6560471041af8f6e2de2066c7b716e901ce72981211b75015e0398483020a04340d780cd087e015c16892c106e231bc10282eb12ba25ac11686d51a764fcc10f897298df120c086843f06e22eec8dc824d00fa5d0486442eb97760062116c96112ba413c4b5407389060cac086843f06e20c4463787052932184430b87230c16111c0ab821300e60bac1164c6f835e0334637843e9a634c6468e4c6f86e2055c03c8a8889070dc40aa8371065a1bd4a2741af8906) (q (ReplayFast.packedGroup 6 0x2f741b288a10f8a08049a18bb7160e0b945a081e708722e8c200938d17ad2b1e1968c0517ba0d945bd8ac7180e1b443dd8bf717aa22841ea8bd70802467c38888f311ea217c44b94b10312027a8cfc5ff0be25c6a5fbcc05065a2dec5638c0717ba2fdc0f18ba297ef1eec368940106ca23ec47a883b10960c6c07780f3160e0544aa0805906f62edc17285ff233d2b1e5bd832d180a2f749608ac717ed50c60528ef2a5832ffc3e283650daa1c4447a88fd109641b4a9f8bd504020fbc5db82e52d7a5c047794ac797ba30143e2832d06ca2b1c5ea8bff212e4bb407780f311f62c1c41d815103c601645d1954106f62edc172919f978a0ccc11e4bff8bfe17c45db820317fd2b1e1f792c1233d0cb65ee8c05065a2b1c5bd519f83da2c1a563d673180e0e8c5eb83b517aa1cfc1ce83650f8a2f445ff974b11f607b441d9677160d0cb66028bdd2ce6301c1ce87c5065a4d0c5ea839f17ae1cfc5e88bff158e3f4407783652e9623d4425943097a319548cf432d980a2f741ce9673180e1f14583972917ae0e7c5ea832d160e5ca45eb839f17aa0e74191861f9fa22b1a196c201176e1bc41888b07180a0d94514820b065a2ffc1048107299617e400c88fb10760b645e8822703ce2e8c21191f3183a588c30f8d1cae530e74b398c07271a079c5d156738f760edc1d28bd517ae59cc1008bb6ace7107ca6588fb107617e41b282d92ce559de1058bff06ca4d0c1008b7b176e0e8c2fc9676a0af100482b571b976e08145ff570197a20bb4563441f84162ffa0b4c169083e1aaab7dc6d30e215be61ba82f508915b0e2f881dcad7b100c21c56a38bfe0772b4bc36d07c21122b3bc2d917ae59ce12e8bd0acaf19aca66971b0d41402e095900a9cfb5314a5f4ddd8b023a040c98ddc9baf39f40c98dd6a5534aa406054bf86ba52fa4a2c0f901ea2512b1ac0c504f558bea498df0a98b5314424562986da0f8422556238e1208a41aa561da176551ab05c67f04521a0aafec197033a36fa8a0d1410bb1520ea41855ea53b100c10e8361253957be317867e8d4f161cb0e45ad8eca195a2d4c5a90d4e16b26d1c2b51b4523c631d90f91b463f8447855a184463052accc2870cb5560e0129418a077243c8f3800d20750c861939582856f0c8415b5583850e0ff287dc27f21f5560624986bcaaff1c2c3848486a37746ec8c74c0da8323fd480b4c0b981630343dd8be6aaaf0cfc19d81deaa7f03e418d54eb8daa154448651b7a36e045aa73c76f29930a1c99f41ad835a51aaa5ac533286552a6b6f80a6a94f0db41ba8214a93712d4a48c4152917105c1355465896a0a74a2cd3a10cb5513e1eb8268a82b0a64aaa53ff86be425a9f9c4b508c2117c2dc86072e1e1b329f8d1ab0d994f2e37784f8a78709743a553a78eca1dac89053a18ed21dc4890539f858241429c7c2c920a14d8e1a4833b04b54d6632d86590e9a1674b7c456f8ade505299ac21d05b658fa985c2210cea21da90bc41903bd0b6610e82d9047545ce1ed95568d5f1b6439685910d5d3fde27684570a8e22bc459881310fa189490b91c299f7441440f93350a9131162908c44814b3c9c0528f391fee034406580d31bda391c35e8d7d294a124c79b8f3119f64c2a7fbcf27014a3ce4a128ded052b03ec24784cc825b03ec2478b74814b3fdc0968ded01a24b640068295014a4b6c6be802f1d163c9c26697011e66123c9718e469fef3cd40968ded25b635f47fb8e47006e0a540528181005e3a2c79985832d853fde0968ded005e3a2c7938b75091e4bc4799412d825a484c723412d9fee123c79380a9024204b46be84a126b104b67fb848f1e4e02a409085df004a0164ba0812d051e3cec80d859d08ce49fc43c8ff3030a53c4bac8ec49fef5a8c5ba8e4719f73c9c096d4251bda33548b98d7d26c6034c016824b094a3fdc67d812d009209dcb1a5173898a1984a128ded22e6202c3ff938b1e6545ce13b94251bda00dc05490a9053e4704b3a8f390d7a52942478f37049a53c498a84c905fe3cd476284150b164e3c79987791e7a588c226819b22e606dc1bc8b78a6c73cdca9b93599e623c9c7998491004a5bec9c55319acda3ce2986c55f053e1dfc34144a38096128c042530ba0563cea288c5110cb549ce0d39272a60b0d84b4b52ff8fa61e62082c73102094a8e05b80d4978f0f9c22648c991922f1a942d57d01c6049a937c63f07265b9a91bc52d0971312e2da8c4b0cb5486626e9432a3fb143c2c64b9b97362db45b887ad16d12e6e8fe8b9b0f6a2e2a8fec7af0f8e2e3a8fac49709a9476636c921aa38b18d49e391c124ea16dc20e86ab0cb946a601291a88ba75a7c0ed448b806e539a02ac0550ba6122a8d4d255273d4616a7293ae901300dc9d78809202d43262e59218a187033c26650ada7a2054a7f1c13d00e13f5e34185990bb1353624880fa99af5d340658b75057e4d249d34c6f84a655f2636c7592415312e3b486cc988b0234b054c3394ee0b9453f4c31806655fa399d0b70e661fcc3168786964710543ed83d30899228e36a8b2311461bf2617c3790e4130861bc87dd153505ee226949d082a05ea60ec42323e93056211958298031b741db831897fb0dcc8d44bfb8dd253f25fcc52f0ae92456015808092170dec03b93ff069e07742ef825a9157155c2098b2323e2) (ReplayFast.packedGroup 6 0x396c7c18ed5103f13b440a40df892600f49e28f631c6e325c64c8e811d5e023425f95890376149cb4892a1101642ac0f980df220a207c2d1921b0a913d8e9758ee9259639ba7add425085e3c5275bcdb51eb63ee473b92e31d6d3d6e7c684931b693be64ef83ab13e53b3627d96cf14113a3695e8a089cff042c27d4e7980224042726c9a90bfe294270fc09d04d138464ad81e7127d37d66fa83a1074a27126fac9b9075e285a1d3cdf513720e9c4ef4df587420e7c4da4df383d2079c5064ddf896a09a26eecdd7136e0f045014dd7874e0eac4e24dc98022028c1f380a09b8f0044a334dc5a35644826e0c4b50b6e40726dbc927073e24a269ac4b51a6936162fa84669b0711747be4d53896a0a4ca2c4d51a012048269ad3b11aa133ae11b8808992b3dc42e08936991b475c1398ff521e531f636a870e98af004400a947e98ab1bb42de4c4392ce27cc1d88a168413082400c4c19867e42c25dad66b16c70e7c1db8b6288431084212826a91e30ad44784b33802e05e41ed817e963b0a1c13440ad897601040e280ad11934a5489b473d8232570408a46518b6e38222a2c5b30b7616dc9e494ee833f145cb5f85188317151432a86512cfa062c3b7800d27ca48640cf45458b6e151401684a68b0313b40d1c0372429067e24687092cd9062e2a2848f006600c400d85b70e9a062c0d18c551c26315c6e48df71c4213b40cf975d1c35068e0c585450022006c2db86510e9a16740d1858127da3dac25c851f2e011606247927f1eb9068e01985b70ca25a740d08e7e831700442a2859d0caa1944247818b2cfa12e40d1927f006600c42c0827b0e7a064c64645818a8a123c2ce819b24fd062e0c581a30066004400d86510e9a12e42c0851f19d634d4b8045818022194432a84b90b0259f439e45818ca2004425c851f0316068c2c08033005a006c3a68dc51192360cbb08d84919300cc0d18dc50022194425c851f176a062c2c0801b0e9a1a6cb808f5b1d2a3b3477c97212e9a39322c0c033040e00c400886510caa12e429885811b8a2324b3e975c91931c2438281b1166516063288011097215142478033005a006c00686550b3a59f4233927f2ebe5d8cbae921910f2064c2468883183231f4a6c8c9483472ed401980310022194432a859d2cfa068cbae84b92b6e31446208c490a6206e48f58c42834700c42c08c51034631222c0c6550ca259f40198031002216046e08df51be612e4464873d20b9232601680311aa600cc6e086550ca259f45da801109721cf46e88ddf01b65d344648db68b031954b3e8bb52cee00cc01885811bae48640d18e112d6e5d3413d81b103b22c720d1c18b0a8a123c01980310022006c32886550e9a1674233887f2046068c88d925b09da371a6ebc0112489160632a86512cfa004439e84b8834700cc01881971b85067e2908581282d062e2a2848f006600c400d86510e9a16740cf8c5d1bf6317c6e68e1909da5d7470f852126fa505c0c581a31bba4dd479e419f8a8a00cc01886510b3a3d64247927f0316067c79e8e7926ea375a73cd27126ea3a0239ec73d296937160c98e791d292ed65da858c9a6b33ac0d08c7a976b15140168011001a16dc32886552cfa5d7c25c84a70ac212322a2c2070a8a132432a8f630fae2ed4b3e8d34832b3a340cc819d032a37127b1c545040e16dc32886552cfa34d4ba78bb49a6b34d48e04eb1ac16419433f4d358b6616dc9b082291a6a41922a2c4c9006600c4008801b0b6e19443a685451d623d8c62a8c572eb13d8e2bf84b92d36147c9054eb18b6e3e4a2a2c4c9006600c400d85b70ca21d342ce8f930afe15147588f631d2e14840d0920a9d6315fc9388eb10a42482c73fc18f21164dd473f45459c2637246fb8e1b0a4213b42a291c2aecb1c243828bb49a6b19449f293b31a695d8eb3b86512ebe19fa69ac6511a6a4f9439e9432a4134824233537da6fa470abb0c58124155d7e384975d80221944bacc4b90e7614b4a1957538a5e50cab9cd27f1c115ca679e826f1e295c6e11b83b8acef1954b3e9676ae03161c90556778e721c1c00886510caa50cc91b967720064dfa6efc0310b6e37ec6fb869b1bbd5ade01885b71c32384c34d8de2acef1c1c3b7966cace71f3426455fd869217648474d35801a122426e929a991f34d46478c5509aa33ba90cc70b0e7a4862562c1f3158913f6a4c84fd023557b614785bcab430b249545587aea64342a58c077219551de1bd95a0a0f30d8483c87baa79f1ce437287cb0ee91d6e47a889711f622ec3d086470be21d6c35485a68f0b0cec19e80b72aae0b3c2a786610f094d2e1af974a91431ef445047a38f461cac9a5538da1065af2997c41705e64472960c42905ca2a528cfc27f28ed425e39f877aa0af36f40cb8de29d1b3a34afe8dee97ff011cac34bf7a71609bcaf64bd78a625ada5eac3d12681136626c84f8976f106420b80be9747105c177845085a71b7418c932f05a52d061f1907c958f191c410c31910423f4a450c53d0ec11eee3df82e50871187e09b93ce883f1784b2b432d980a2f741b2832d158e107c5ea8b410f76301c1f987c5212e03bc30f47bb9682107c5ea8ac7065a30145ee874d0f762f5c1ed88a08f771eec97688f310be415a5a0cbff1809107e6028b4104022edc2fc841e96832b1c1f6832d180a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc79e844f2cf104fe06980150022031c25a845f0d7a196c125914f060a083c45f8057210e4d0c09f41f786ea2e8a085c96f12d2131c48e407381be383c039810b03ee1394b6782958966004400b958503520f5408e41f783ee01cc64a810b1a5609b47ac93cd1006408c400887d0022506c247829518e634fc6a08134852b34dc69c813483ef3d6422e8fff00e632540858d2b052a36ac59981b904da3d649e68803105e200443e8011002e4ed42728da70336489c2c18d69195607da14ac0731b0609b47ac93cd10021fe40128011002e124cb2693f7276a04f427291b71d51042e6c18c951eb209b4008810b122a0a549da80c909ca32b46b742958216360c64a8f5900e609b40088915276a24b42728cad1ade0a542528f151dda53a414c8ef0995b042c6c1826d1eb24f3440087f9004a01cc00880172c9a4fdc7408cab827a46da48accad1956123c24981351add042e64a826d1eb24f34400887d002a11740c28d6309ca506c2478d7f1ffe032448e810b122935fe7ac8d8304da4f34400887d1ac61394a0d8493030a3254401902310321ff47f7802501be35fc6a881b11b1635a26bfc1851b09358e0c28d631afd362e064891c9b0b360c64a8f5901be06c4757891d2c9a03246d34d7f81be06c4b67896a9ac706141368f5900e60e740778d63164a25ac1f983ed07ce0f6c51a89e3141227dc36c835906361004a624d638022005c03991b71f323d64012826d279a20043fc8d83027a4fdc0c28c95100620bc0398d630a7a35fc064891d07e624ea6bfcf5904da4f346c1802510021fe409e93f71b3d358e0c2813d002a07dc0dc80bb0192367a6a8d5bf251e07a48fc4d2b839e2cca64ac45d1efa399c1368f59279a1ff47f9802500e64a2497c81b91dc22cce2598b32852b01cc1498f59018e0a546da4239896652242be422d8a4e56a2039c0731eb108a664b8fc680e70054695822905da31c4230807308ba3f6c1748d63099a123c6a8422980e631c46958d8301be004400a96ed0472034c80384cd0452123c1168e9d192908e600a8d2b2dda01cc6388d831e7a09b411c848f1b0a362c7298f71177a1ff47f988831afd36162478c711a5604842ef97409ac7177c2308e75135617d42ff8a4f1ac6295a11cc0151a565bb4638826d08ba133417b8f59279a200443e8fff004a04846c289a080e73d646c18d2b18e201cc73c80151d6e37ccb7684b50d02118422e909b0bb20cf41a4844d06063b3406982d1092226845038239139d3b3606997409be71184008801508ba0bb417482b9099a17646f9903500fe5d0273cc07318e234ac7b58ecd05da0afc1748e7902413b367b584b508c2005422e96ed0d02048484d8db101a639e2039ceb718e234ac6c18f3d04da037c008801508ba177c8038ecd2dda01cc7ff8f589dab0104930407380e604849c88d8b110a1ffc5de4ecd802a004469590070bbe3adc6388d8301be0a7c17682bf099a123c0398121097e4e446c5909f21513ade6388d2b096a16fc8d7868105da0ba4266848f1d6e177c0908f589d6f31c46958e7502423daa73ac4610bd217b42f089ad1ac626a272dc5e90bda26b2114c4610022005422e909b0bb201fc1a4822927c60c0a6f9c4b50d02295c1748dc18bfe26aa6b1c6e72bd934ae638844f1e2a360c79e826d085e06644958967186e03246b1899f00f6281c7ac93cd0922201442382e7053e399c79e84c90afe06649e68803105e44dc0dc87fd1fe600949448fe71a6a037c25a846108be3e9c6958ee11f5a09ac3418397036e416c9a2941d048d358e2278f151e7a09b46c1842f125630dc064819905b6358c72992251ff1358e16d822f0022005401293cd1b8249b44018e75105e129472d84c8986f113c78a8f3d085e066449580df08ba035461b8a07099215fc6f988031ac620bc0fe80611ffe362a6f9cbbd279a362a6b1c42f002a20144018847105e0b9c8989136986f123c61b822f1b3e30ee5de918d234530de217892b098e123c0cc899f05b6273405b89831be630dc6c5801d007a48c45de4c379292123c4b3927f0b3a00440a881098212085211ccd8304da4f343fe8ff3043a100c1b08f151d6e30ec61b8d63097e00fc11c4eb789263a7614786bc9cf3004400a845d091e020c6d84e5b810a15fca2e4dc18c0252826c9c2250bb9325e49b8669127931c670780dfa88e037c6388d931b82034464b4dc18022028c05092d928f931c606f828918e1342e1ef826898e3004472d80df0146034478a80c5288e3d6422e809b1b8236c422e94651a1634d46a5901918e1396e00880a301a23c542178f3c9b27037c6e08d931e7a037c25a80111cf2028c4dc8e5b01a227cc78a8659074e0b84102899e9cf30a6c06f4e5b8626511c06f84b50022117c05189b90cb6034439f8f150cb250cc170834106a2096c4cf4e37a89e083a06fd4471cf2325c78a8fab01be38dc79e8271050226e271bd4471cf2325c06f8d93835a3b3264bc4b509660044227946b052e0f8c1e883eb2816085c1ba8451069a0d0c20d93630e9616e48904809804211747c684b5230a20247e440dfa88e3d6422e94251e2a037c2178f3d052e06b48898eb681bf509478a94471eb211747ad8f3d28d60a5c88b81ad0302444c06f8d931ade369c6b18d6901b612fc02092a081bf115422e80df1d3a) (q (ReplayFast.packedGroup 6 0x118400885bd0652083a740c31d1e0137ce53c82649b832c7418e8f0105f625742f685f50bfe25cc4b889750dce41a261ec31d187936c6142962e9a6b0f4c1344b1d863a3d9c44a8b1d187b0be47804b1d896a00440538df7119a257c1398efb12830bcc8de48cd83363d7244ac4b52dc11c8619e85d8863b0c744a08c3d1a6a113a18ed3c70e420c746778cf1128230f46f9825d1ced1fc625a8b1c8c070f3413445a9859e099218ec4b5063a16962db865686630454b178c94863b0cc41178dc1128230f425a83e9063a0de46d8431d987a25041f48603066208bc32a87210c8201cc230845d0c3616942ee9309082e56bcb14835706ee3bb418e8a550f56294218ec45f0dc216a446688950fe223d418e80ef1d023adc7664eed93da1eac4f84ecd94661eac51b4e8181ee1c544ab45a5866208bc4a08c3d083658a42d24dc18022540a4a0c9410662370414182e1137137ee50b807308be117459e90670f7a1e945088a0d143211bc4048a0a9b8330f477b4dab940e184459e4941987a250477b4b5196a2289a4a0c43700e5231e1f796048b4b00442db821486633a742d286e50e0a0cc4008845f002e403492690bf06720df44a093a113363a0427c899d1346046c1cf80f71d1116961988e9d238236ac390864100e612d4230845d118e370433e86590c36186412e82010f8a117c5288a57140227b42c78359073e1b842d288cd0fe245dc0778dfb14663ade37785009bf703bc07b895700fa05426e0c0731b822e8a463cdc100e62e8c74e86551b5616d425a846108be416c13443319d3a37046d58073096a117c4cf83311bf62e8c38387390cb259f484c433588de3d1a198cdc1133e3a7403983311d9a2e8a198cdc11d3a267c10089df0caa283c37091c10e421904039846108ba19f42128a1120a64cf42c786610b4a231c46785c306620cd475b8a131d9b0df48064eb78a9e117c3e18a0d0ace282c84693cb14113a768e08e7704ba4f1a740c73f294539d625a86130cad370661e84b51b820dd46d88e751cf30a1c73bc4b50cb539d66e08375187a12d4a4d8e538896389e1e98e2587d209a26fdc4b50c2619626e0cdfb1362370403987ab297226b26fdcdfb1b8230f4383841b08964e841f4967c9bf7370461e8341067237ce9d0844e9b8330f403989af0f6e1e944d689b11b6b0de4271485990b226ba6d8d5af1a56112a6d5c7211ea534d625a828704c934ae20a826a90b31edc4d64603867a21622fdc5fb0c06294248ac46108ba293c84d89a89013159c28a47218bbe12d4ba78c3d00e61a6c65985df1a561c84230845d122a2cf45d193a11a6a369c84d8bcd1012283a6d3ca570be2293a48ac5df187a01cc34d868f1dfe35a4390846108ba245419e83750bb236166e08a569ad312d4230845d2bf9245661e84508e43178403985df1a5636143908e5b0b7e30f425a869b0bd232cc6b48a1314a2423c1ba844b040624526c1c2030cb534ae25a8d2a8e43177c3908d8306f2362e2f6899e9b0b177c25a974f0bc220262148c3d00e633dc4044d8386fa1c82404c45f167a294434d8ba3196632d44044cf78f8a01ca600c7070e724482596c359180117962f28b2d144117962f28cf69aff00441094d6f8a7a25ba2e0c45d19be170467a4d6988ba3bfc2e08ef49ac729741dd8a129a7f117479285c11e5933de2f18a24987b0b445cb8073187a34fc6b18cf72cd9358e678868f19e9355e0088d4b91ca352684a820e9a83275c3db89d89a7f33dc61e84b508ba48e469f8eb08e4312d484987210dce195a69fcd35247934e651285ff134134de17c80de9a6b1ce48404cf7987a01cc25a8cf71a5733c43478cf9a76233d267bd67f1aa532b625a84b306f25a342264cab98e229243db8a4a992b25dc3db897498e31ef43e18a5c98bb287c3de8a26987b12d49194ba397461ecc3e28a5e98731ecc3df8a60974728643d58a1296a301844ac4b3d860a285c3db8a12860b1f143df8a5c84531f14524413f80e6037e49c87b7127501ce09f8ba31ede33e467b966d00e62e8c09f8f6f19f233dc6a9407381be04fc6fd8ba31ede33e467b8073096a0c1209fcba31f5604fc25a8073240d04fe09f80df0452355c0108e211746389462f8c5d08ba36c46c18073096a117c32c865b0b3a50cc39c8eb12412389a404c739286508a61148ba300e612d44048d491a963f14182d4590609202609f82291e2a009422e8db11b0601cc25a88090cb2196c2ce84671102201c04493cd22b25ca461e8c392741202609f82291e2a11746d88ba31b0601cc6da823716a220247e490fd1ced08a622e813f1b622e8c03984b508c2005459e8fc50242196c06596ed2d3e335c8298fdb04512cf622e813f1b622e8c230801518e21af406596ed0176439c2678fdb1f922cf464b4c719b060b440bb8c95007a009422e813f1b6201cc25a86590b3a119c43c888322d634d46384c95974604fc61e8db518e3354cb364ba39eb231c45d1813f08ba3ffc07d4c37838a4a1a5d1cc711eb204fc22e8fff1e2a09cc6c1813f0fde4ed42ce8c3700e65554b67413f88ba3df40398011002a31c45d190071eb204fc2488fa6974712d4039826906263c5463880111eb234bc182802507223b840c292891cce032409a8923123a123c13983df24fe54ac7d54915896a5162182d7291e2a) (ReplayFast.packedGroup 6 0x315a18ec6f70a010a464a289e301e6253209fc073063a0fb41488ef5077a0f647aa813f14c21d4c74a84fb0ee904fe03983d919ee0fb40c083bd1dea04fc3d489ef076a0cd44ac80f31d120fe41c88efe866b3b341ec801106fe0cd4b194cf787da3b341ec83bd1dea04fc18e8073142e277c7aa87531d2a03cc07c894917f62822607cdab19ed0ff66d58a0c877b3bd476683ed0302004400b83bc85233bd476683ed0302004400b8291077b04745fd8114852304fc1de829113be285c76683ed03020c74039846108be303c1fc905b0dd228242a18e80877b3b3418e8dc085233b341f68181063a004400b8ef5077a2fec08e829107da06040088ef5002e3b341de8bfb023a27bc51a83b501f23a2474a853f1496374477f43bd9ed60fb40c08ef50022005c08a831d05233d5403983ed077a3bd40c0813f063a3cbc1fe843f052210dc82c4f6b87da07b44ac4f63949607944c94f5b8f7e1f245254ef5a49a3b3609f807307b22cf2761c26b1bd70a147f04dd18966005c0be88cd02f10f6677a831d07b20fb400b8181096605f425a8ecd030244246f58199030e37426f5cdeb1d853bd677a83ed0302004400b811d1e4b1bbc780c45f09f13bd618e877907da06040088ef5063a1de41f681810966005c9b54eff8302004477ad4672c5d3bc64bf80f9130d1dd651b80f913e10f66378873f07b21dd26f5c1851bd53b361f782689d0303e474a4e3788c2547a6d5c7c90f6629326a4c0111a92085a114c7c9045135c619c900c9aaf493410a4cf78f6228621f6ccf71ae212d409f83ed1d02285a1f6c0730e9a04fc59e8073063a3b34607874d027e12d43de87a5141a28644048a0b1aae0fb4a274d57827e0c740088dab1e020a2c6ab82169b5701cc0088e371b56281c776c617042938de0088dfb08de08543068a109ae333dc039831d1ae2303c13f8e369d9b11747a687531e91202622f845d101138de039831d181e12d40088e3700e60c7460784b500223b3484a944f042d3b36039874d027e2cf26b8c4b51ae233dc740c31d0ef2389e1f98d0a9ae335c409f8df3967a01ca6b8cdf31ae2389a19ac37d08be117439393e10a0618345208a27066a2962726c8cf0d1623126bdc6e909f135c618e807308c2004422f80151c9a082c84a86e713de26bc2de86111872416c1728a03073e53f45a880851af60a2c6b84e4d8022005c529924d13de08541be8a9b146a39344ac811b2db139362818a270dc20d64039845f08ba40d4126860d27c210cc52c8a41104211bc34c8ef49c4f37cc18e8011138a389c52982170426239412682e30c923bf2713c011212a49341074df399ee0c7425a87790dca1dcc39f83f304d134de23085bd0c26502a67bc13f063a01cc4b38cf712ea34dc3e087b512ee25e46e0c6e50e721dca69bcd3712c633dc92689749a6f25bc67b8975027e259c18e801108be005c18b83591a6e24fc08a8dc112ee1de4372839d0a021dcc9a7896b0e7e25e4371909d12ca55144244dc1862e33dc4ba813f12ce0c74039846108be1d343d48c0f12f20fe47aa905b0ea61ba474a80f712d534de67b8975027e259c03995110f7e25da67bc13f19ee259a64ac6e916410ad63de896e827f0c7409f82b50ef10cc600886ed26750ad609f84b51c4d05ee1f29026827f05ec926817b06da0cc425a8dc1027d05ee19882b500e605ec69b824d28150f4625a8239882e58820bdc23902f60cc415a8c9506f212d42598011002e1c8c54d86b302360f4430b860b0d0219fc84782f30f1211346e484cf036215ac82f43d1896a12cc00b84c9099a5abc2c68a79036e06c434183d10ad605fa6e0c2f91be5325618e80731eaa1a2c7ab443b86f2106c9b38798847308e41bc817b096a58dc1a593e3178e5b7a11cc17b06f2225411c43958c8e26fa11cc4b304720cc401781b48473069c0d4844d293a10548a2417b84720e541bb84b302f6005c0be83cf02f20cc415a80112296095c1074239866236c403983950022005c6e0811d17f6325465582b5096a00546e7903f0b1a10ec803914b0472368c3cc4dc186620ad40088015200e05421cac3311b620c740398011002e04546e083952c5e25dc4b1893f0f7a25bc610896b01ee3a543a98e98872b0de438284b50966005c60f817d02f60e541e791210dce0ae26e0c3311b6201cc21f8c949b63004405082f9014d0cc603984b30022005c227833128fa0f841e783e902fa3704228837906ee325408a8db09b8312d4a454331896a0cc4228841704c90cc62278331096a34d2198c44f00220db41bb837900e612d4a5484b50022005c13483d107220cc26b4c9c50f6e270a61ec6ef02392c761b6940a8e4312d413242f58b72416a15ac2b50e420f4c25a82f504d123362b590028e43210458e813e85eb210458e82b51b920c7403984b308c2004400b83e107ce0f3c1f4817d192a1c8408e904d1e020bd45e688cd1bed1c866e4962e8573004410b42b5896a3a0415a96c905ea099215ac073063a3a0415c8f670d163da415a872085732c74039831d1d02118422e86950d1e3db46b48721089a0ae41bc85d91cb624da58ecb1d276e12d49f38c3c8e4312d4230845d1ad21a04390844c987b113c58ec4b52dc22c7418e8011002e30f40538dc11d020bec1948bcd11ca30bc374811d087d2f365e68e4c8653))) (q (ReplayFast.packedGroup 6 0x4472899c20112c5279e52489e712de4ffc077827a87171cc420083a5071544c652e96fb14a543065298a0f14a20f144f445a7a1621e8449d8937127224d449589230da20d94326858f0e224f742d350b1928a037c50b4c3981be30e4530509f896a118437382030cb616f21cad093072a2712849c64b0c92294a845c6b30f313f1e7e3893b2126422a84ec5df01be1e84230845d126a186432385dd0cc21a7a849c5df01be1e8416884cd0c2a185c3078935127224dc32396570d46249446f82ef11ee24ac1b2974aa11711749bb824b1f8d41fe3238fa29f8f0b44490893b1f8e41a649c845d26b617fc47990b720d208f402c84cd20fe129a834c0df0f42118422e8333043a087c8348925126e24f47ed8661268d41fe9ad88fd20da23ec47085ff0da20da406f87a1099e133443a86a30b16198432389350c0e325c3ea921f125640444944fc781be1e84168907f0bbe133c26687dd0fa2182c495893d1f8e24da83fd4990022005422e84cd094e01fcb188452a0d3118422e821d043e249433e8936a0bf037c3d08a2513ea27841d593fea0bb154c521423d86d208f282cc66b14b540d633489d4a06323f48369010a04f0edc1d289dca033280486089ec847b08f483f935aa0230d8420083a50f75402e2ef80df0f42118422e8fdb0c0a198451090310f0d3f2620083a508713f1e3958fc5880e5cca7c6c99b076e267a7b5c011042a52645e64f5b8bda293a169c5ff05a53cbe2ff897488231044b964bfb868e2fea56bc41b15ad303e2bf8c0e9a6f1b9c69b4b63876a2d8a756c02127ed16b631985ac9bf71b549f44df38dc654fa6d8c45f246d368e14091c485b30d8416c4d698bfe4cd26a4c2f325452ece1608bb29a871eccb694cb3804a119a1d8c37b201504161d881048adf13742b74cad883656ca64ac1771965037e3a680de98e306149564795abce1e5262ec4bf2e1914ae047852a98af013c8994bfb867e57fa5e3c457262d2d06ad29192945b007ca8a494984ee350a496c7052b2120de02595dc8307060c89f4809833a4de215ac0df128a285c15a82f312750ad603980df1496251450b8c71096a004422e868120ce138c15a82f90425138e230845d2e690ad649d80df80e60ad406f8caa86af05f413d42d388c211742ef8e5b0bb2295a0a4c4b51681037e15a80730292131c06f4149856a052461c813f00e61184008801508ba138c20d892d144a2524228837506ee21644ab80850c02018416989d70cfa1884b0742d3856a05240398c3909c6106c228836d13da0ddc4ab837510b20d5c227839d05b60874169823d1ad220dca3e884b101225d24a4c92d029212d44a48a2d16830be41324a2d856a24e24a4c2f3099924b63db8072901303cca5f44e38f6e297a21dc011294d0cd618e813e856b1dd40a483790e0a30e409f846108ba0ad4656844d06860d2420d841507a2448492689f1140a177436786e7075627442818808856b0ad40a48379187212d41ce843b066a140c3058611249a1c8c36786b31012106c2718da325fd20264d88a5b14aa27c4323835b104110ee15a8775029230e409f843b16be274221dc14906f2138c40484b508ba133453c82f90876315c6bf48098eea04fc84a82fb063b24d44968463125d0ad615a8c9500e6052461c8f2f06f2106c22682b517f61ba418e845f08c2416c25a8011002e04545e38268863b117c23086e920b612d41f08268856b01cc18e8c5d02920de461c8f2f09c6106c226880905164254a388d490dce12cc230845f002e416c5a0817d1b6209ec15a4809827e01cc3de83bd877a28b218ec13f02920de40398c391e5e138c168817708361c1425a84b308be117418e884127c21c8c30586b30f121e642bb86810256392218ec14906f22a6c0398c391e5e106c2268011063a202447283e10c2e184410948098f7a279a18ec31702920de40398c391e5e138c382841b089a04fc16881771aa6004400b811b0f7a28b44a880f7063a2ee44b78bc71a910c7675686470d2a29143088eaa829325140398f5b1be6251418e89df0dba01cc0a48a07066a140c30885df0c16267c5078a1106b6087c323858f26561a4c91f4149928a30e450c880914161dd4504813f08c6283c84a86e71bf6267ca7e835b129201840a4431da49a37ca089c45f02260c727adc7bd14193cbe3de8a4c9dff08844924c3980e630e47664ef58ad2076a776c36d082a0f34226420d879a083256bc4b509660d3420a8ad6917f117c45f4ecd8f561e9452e4c39827e01cc0088c391d9a1dd4776924d1dfe2d7c52984631dea289a77fc7a500e53bd628182149ddb1e9451a4ecd8f4a1ec45254e8188de3dea726c46f147530e64a280730f4a285a4a2c073128a1dfc61c4dd1946a118c529494580e610a44a28b3c9b8352245204b51a0b6280a4a2c94514c201cc230845f08ba370484a86e720ce26bc82d8a591eb60d84172821f14061c042f6880929fa0c2c2008a4112b2048c42a8835047a2d4430883349b83251409f807314a63d6c3ba8a350dbe118c51383350a06177c30589af14b20d84172821f0b1e08ec9958e4d106936ae46788c499ef004410a4c57a0ce1a024e8ca2914aa118c51b49458f7e01ca3bac45f1af514064e9846313a10fe64c68463130d0fb6213973a87b3184477643bd88c6291219ad741098e) (q (ReplayFast.packedGroup 6 0xb8c4914cad8de2004400b86ef0eda06dc08d86ed0d721ac4259821504ba51dc8a24a4988c2117c86e86130d9924ce165892a8da71b4c2f187109263282c2a88a18923f13f44d8490d88c2117c309878b0d9a0ce46dd478b86820d3422446138966005c39f817d1b9d183e3d887ab14910cd63778b2086631bbc60042cb821e0b2c22f93cb125d0c763d587c314990bbe230845d204e1752165c2ef021e1184008845f002a005c1658073063a1c1c39c841b066a24cc19887c30d9a1b9449c4335821e0c747f2891f26be24c4092841b05964cf42a787390e0e0bbc117846108be0cc436686ed0dca2f34a7a8938866304fc087833902ee0b44170844b07d2248a18ec2cb00e6043c49e87ab297224e2165c2ef045e043c230801108be005400b87cf0fb61f6449e8933127217fc1b486d505961e2c486892512520c4c39f831d06621b3218ec93d002e004400a8933059612d425990f12762118422e8fdb192e34f2165c2cb22650bbe272810f12420bbc656893d063a1f6c267431d821e01cc09f87ab1272418430b861306390bbe49084e5096a0bbc813867f0c1e1332177c3d105de0dd408784b50f9e394a177c10f096a118422e82ef0d061a043e7909b0c12183c19a4dc98cde41620ebc4190256075a27ec4fd0aaa25ea1a8c351068a4e9a6ddc34308912be6a4c821489fb153c2a891b713490b2e2a78551236e24c20aec8cf0cd22312087c2cb021e057410584fc8def117c37b84f89277191c51a491d89f228aa0aecfc702ba0b2c6218f1087c7234c4bb410f87c642c4266815d05963f1c25a865b021e1f846dd83951e21043e1f190b1099e057408787d120d10f8e25a82cb1d9a0f8432d83cd002e12cc1f1817d1b9205747e3893b15f224746f381851d813b36165836d0622043c7e3846108ba11241a5834915ae0f4402b86f50dd6177430d9236988712d432b820b0cb5057608789210596043c77c8fc702ba0b8420b969712450b2e0878921188624e4919893b124e0b2c2ef80df0f424a8c170892302ba3be412e89290e625d0c3468ecd243624f2951d233021e2484170892302ba249c49d83ab04ba24a292dca1113d60edc3dd52339886043c834c92120d224ea89bc025257d2cce36b91c48597043c67b8c43021e3f1c25a84610022117c00a801708ba4a8c77c893b01be48cc92d807f1b0a1c242ec85d5069e0d141a4960b0f221e341659137223a1b3490b9261255a1bcc5998f2f023a09ea92dd2a324b6043c77c8011002a48cc03f83771f8e4ab4224841702b94ab61f39260a4b71e846218939124e496c0ee52a39f8e3c3c9518c4312714a8e08785ff12413cbe797895ca4c312d432d8328a4b724ec49383c312393e367c689ae9b0b396c6c25237821e004400a807f24675d0426642d385a6396c4d552098c8e26ba27ec4fd127544ce2aa891ea183191c5275027896a004400a801708ba582c8a0867e9df32484172892a9887043c00882150dce005462184cd2e82114c03f4c43821e004410a861109992f5606f87a108c211743238a5113d207742ef909b1b4d2d8e4da81dd13852be6325892291a7004400a80170c8e0552410c46108be0c44b2c46f993720edc4da45a7a04e3be21e2c7050e0e1f82087c93b01be234c7e384b509661184008845f002e11742668bd5021e129c2ef86150c2e195c3f08707084a0f141bd966902a2055cb548c1b2e8a410cabb878d1e721b3419586f9042e39fc12e817d18862d8c6e79132878b24ec4698223099a48245ea845d021e129c2ef86150c2e306c2d3820121821b6406f87a1078a284450989df1fa64f749a543c58db22be41e28a5713da0edc41043c58db2037c3d08711078a23ec4f588bb1fa5306e1ca82010c8e430227ec6471269043e12784cd00fa12945ea845d08be133c49d80df0b1614544698223241212d400a80172086306c27e87e10e0e1094919826906261d148b3812702764d040879307032a2472919c20104060a0c83fcda720fe43026d3cda7158f17842f48a5089fb004400b909f293240e427e82170d9e06540db825d127e25cc4b18971176a0d745634c1b88ba117c28a801104fe306c3f0909f2932085a60dc4b52dce0e3c189937504fe005400b8707243e0d5487e81d902752f56267893b01be162c4698223099a48247e384b5002a0dd420b87d5089219fc6e4952101765b9c9ba926f17aa0f340ed8c1b04f62472904c46108ba4822766cecd081a48c639a909dab924bb2469c4b5213a1a0c90c893b127a249449b87a5218a244446988f7299a24d484f89390bd24bb41028926a13f184c84f509d9276037c84e921b8faa133a90cc46108ba364a84ec93b01be24ac90c909d0fa2133a84ec92505ba100c06f87a1096a118422e89390da20d9490d8681044a17642ef860f0c121c449dc909ca4370d9436880df0f42487c49483a50ec610e449a88732a3223dc49b85e90e21486688780dea42b0894904c60f0bb117bea3481b2826b004422e85ef1a3a3e6c7a98f771f265cbc23784730ab604d4b6e5207867e0d3c12d51f98966117c22e85150a3204dc2bc51c586be4f64a0051b788be117409b851ca35f12cc00b954702fd464e23086cf0da21b642de8a50a30b1b7436889eca2ef0164253516b8a7a3e428a7c41d278d44fe2f28915144617dc52b51379b92) (ReplayFast.packedGroup 6 0x15c5138a1b025e04ac50e88ab130904365128a290f5601cc437810f0022005400b8785140e0bec3ed8375144e1b44395871111e623d442f90b7112e43144e7841708920e743af875d0c9626ecb4b83cf07ce27d482f810d081a063485e4785944a28a43d5807310de043c25a84290fc2248c47988fd119e217c836878511be27d4189873f1252278448882f1237924a646f89f50e7e0e7451484b5076626ec12e8bd10d06273c51092192616288a488ca2510de118422f86f106de080436689bb040a0d4c1a682e305ae331246fc39f0742278410089ba8f0b101c3d5843905ba0b8c4e789bb04ba5a644fa469f82ba05ec512886f0f0a1e843e687d5144e281c36883650e2223f4836869f021e0b4417b82f11376273c1dd96bc90df118422e85df0bd2426c511469f82ba05ec51287850faa281c08784b508c2117443780770d3e426c8248a23044617a434089cf05ba19ac791469f82ba05ec51287850f9a289c3ea8a070da20d943d085df0e221a7c46f88fb11c2080c4dd82e30d45237e325820313751a7e51286d106ca177c38888fb11c21a7a437c17b144a05743c287d5140e0d943e68a270da21e844a5886f1436237c2ef871111f62384488869f9442191c34f491182f628940ae87850f9a289c36887d5140e0d943d085df0e2223f483688f5112e23cc42f857f08c2117c379905b13ea1cc41d294d11f92100485e81e705c64dec4dd820b20bd237e51386d1096a118422e909b144617a438888fb1176237c5108d832099237e22e84612136288c3238fd290df252c5038a270f42289425a8b3f11f623d4470884b06c627841028a210cae191c34f85f11f451a7e230845d0bbe186433e9219139e198416e869e8f0b043c03987c5140e0bec1ba906a82f705ec51487d101be2444513417b82ba0df40bd8a270d4b1f5c806417b896a0574271877f0cfe288c334874d213e288432b86471f5105764d0815d144a05ec51380df0f421f743e88a0714520d8417284070d4a0bbc51186690bda087c61f93468d4b0574512817b144e037c3ee8a070fa228a4203872b13420b941b087a10d4a1eec43790b7218a1e1c4e786692016288a352c9a102f6289c0ae8a2501be1f7450387d114521cac20387190d4a27842ef82e50f420eec4dd820b0c3a402c20889ce8d4b0d8406f87a108be1b741db87bb20f221cc42684f9063613b450d417b82ba289408784b50fae01cc4888a290f66281c1bc8a79164609aa0aec9a100221c34352862314421e14513815d00e61f143d58a071452106c0bd821482bb1e843e694cb14520bbc479815d14451e1651085ff096a1d3406f87b726b6191c32b88fb11c21e143ea8a0705ca1a8a3c2ca2905de409c51186691f851a964d089290d4a1e1450388df0fb623dc9ad8a26925301cc06f87c50f56289c5038a290dda106c6008339124f05dc16884508f0b26842ff810f0966117c00b845d0f421a9450387db0faa289c514935b11e642dc86289cf05e6105c2c58515143a249c4dd8929130a02dc3c281d908925634aec49298826155c8f849278c960b8435146a58f4226841b485ff05ca05dc3528a270f9a28a4203892311fa41b421c8927274e24961ce86ed124a2784105909713760e844fa4927896a1c249d895a51a8e19a45114925873a1bb41cf83b313ea26ec32a909692471c4436a8f2514351a9621487a10e1a1d349ad83c50fc223f4836901113ea1d1441089e1076e5a8a174c45f2b550b2e5198a2508c62942087c2e900e60b2c087892b0d4a1f1449c89118dca3004369c33921ed1aa6230845d24291a961748073059624ac3d9893c85d3133c165810f096a118422f87a10fae1f3449982e90b7e19fc49283650d520c443788927125e24f464b84070d4a10e449a86cd0e521cfc3c3892912220e8447b89230da63f1a49accc71a8e0934af0820b0c3524be2df8e5b040a369a352c86f216e21cc47b8933080e24941b282e90f421c4435286690f0d249e3548933059643c2354c4cf021e1f3449e892505d216fc49984cf021e1f343d084070d5234f47298735124e325c2f4909c8d53249417487a1125e249c354891111ee17a497646a99266101c492836505d216fc267810f0f9a1e8464b89290bd21e1c97697170d5223cc1d988cf1246170c12e8efe925f24cc49287a1124e0e7c607886c924b133c08787d712710ba6267810f0fae0ba449c492186221bc436642e9a0d2418c49b892f05d224cc267810f0f9a1e8449e89271242101c9768bc511f60ecc6db883b124609746b4892485d324bc77c87091266133c08787cd0f4212d4230845f243218243418b9721ba0ba4493893512460eccb6142e9926609741748db71de53be649984cf021e1f343d082cb1df234f490c8e53127a249c3308401246143c677c82011a7924be267810f0f9a24cc38486f108c2117c18886cd0e7e36ec39487a108ba24bc47990b7127a2c5c3c39731124924be08787090de2118422f83110d9a24cc1b287a10e221b5481f892ea0c7133c08787cd20c541a6267810f0f9a177c831c2ef126d41861d989b6a0b32954b9b89fc9f8f082c49a4ecda12e09a2760d683274d394e494825d05ba249269bcd37042d379e4f683b31385281650283a1138d36ee20384011409303e83194ba845308a450687c314250ff660783fc9a7b)))) (q (q (ReplayFast.packedGroup 6 0x584cb0780cf010a570c84d92cd1006408c83f854c85eb060411e877f00ae043c2308011002a005c22e861905ae19f409d81b905ea585cb0d82170a4209b404e94050a8e22bc449855d0abe11b46fe42f5896a043c06492bb03b10b5619884c90f9a01cc16a823d0f8a0b2a16ac7070e720d8c11e805705ea0b544f4846313c60cc659d833086c7118422f892085eb08f41658a1305ea0cc216ac317047a015c2598011002e0b541988e8d0f9e01cc3e183bd1fca0d641e983eb07d205fc08e80a704f61a7a1acc10f096a4edc32c877885ab0d7cb39817705a20d0c19c831300ae12d403983631c4a112a11ec2d5047a0d643e283ac86b30d6402b82d5047a063438387391042277c1af8363075b59cc03943638bfa0d0c39c87a104521e6c7f285670a9e260c5058125211a2cec5044359847a063417ac7cf05e90b5611e818d02ee0b5417ac07302ee1a64b4142d58f9e284c155c2e505c61eea11ec2f5047a0ba4519423d80ae17f402b823d09920b5459e82ab073a077217ac2ab073a015c11e84c905aa2cf437183ad05ea284c2fe940127fe23d427680f9112e53443b0896713e6192c1ed89b885eb08f41ac805709920b5415583ad073a2cf418b83bb05ea17f4b8b840928024ffc202840111ea13b407b80f9112e1d8432583ed06c613cc1ed95b112c113ce08789cb09e626021b1c10f136613cc4be42f586b21b8c1ce836312ae0bd44398871109a225c18d8df309da25d4a68876114020f6c37c42f5821e0bd421c89d7080a2644279c56b25690d8e1ac86e3062e043c1b180f7109613cc80c88710a86079c17a89751322275c2b5884e8777015c11e84c905aa0aac1d68b3d05a20b9417183bb0f77270c10189ac87771b8c1ce810f0bfa50049ff88f501de13b407b80f9112e53441dd890b07db250c49f83db128d0eee4cb895d07b626721d6c39d167a043c52e8a170bfa31f49ff88fd01de03dc07c906d12b225dc1d682d105ca242c4d743ad86be285c1ce83172e2e21b42028a0313260f6caa483ec85eb0b74b5e42ab80ae08f426482d5167a1674230845f05ea0eec52e8a170bfa0eb4976839f076a23cc5018977107e41543a2905b04ba4d0437989d9132628d416e840303ce256415594031b810aae2a781c5243e198415543bb85aa2cf4858846108be11741dd8a13076e162c28a8a3f1e6250c423782dd14ae19f44eb43bba1620c5c2ce846108be0eb41db83c30b4e259c82d85fd0de64bb450488fb11ea238444e810f08be11742c585151fa2487c50580ef0cc237ec3ac869c875b11747988f33092612446be93ff1e6e54c49388dec85eb015c11e84c905aa12d432d82f507763ce41d686f98c96270a1ddc31707821be21d6c057047a132416a8b3d0bfa07721c5c2f104c90bd659e810f14ba285c4e283650bfa0b8c1d996a32e2e3bcc4d7840305e2276216ac10f08361f5406f8a5d0bfa0d7c16a8a0305ea4edc88c8dd7119d0bd61ce85fd11cd0b563ea80df08c2117c3a2905b2006233482586f30a9e264c52093d5146908f61d680df12220eb4383823d13be20843a289f3041611346fa82d4847b0eb417a89ed075a0bd402b85fd04790bd6105870710421d1422682d507760e944db42a9867a0dbc5a0423d875a08f4230845f0f760aa41c582f50b4d0e2e06f87a106ca1b4438888f310be043c49482f71de60b744e4825d07151eee25a865b136a192c1dd8f388553037c3d083650da21c44154820313350aa647e906d11e620fc230845d05ca40444ee825d1392087420182a91fb219842ea925a847b0eb406f87a100ae043c22e839d107246144ef89ed0bfa0d9438888fd20da24bc491899b24c20b943dd84090666272411e82ed09263c22491c0df0f4217f41b2871111ea225c230845f12461cc44ee905b0de6278c495839d01be1e8425a87610a86258c1ed865b1f4524be02b89ed0bfa0e74230845f1252248c39882f513b9248e1ce80df0f42248c495c64b040626d21c5c38b13b924a64f680df0f42118422e899b0c420b9433e8409139120e61ce82d51071248e368836525ba1c4216ac0df0e0e20843c6921908ba118433e874505aa27344eb89cb133240c49ad42d581be1c1c410878d24320b5416e82db133d0b5622e846101be1c1c410878d0baa177c2ee821924321d1439487a105aa284c5a1899e85ab037c3d08409140226b41b082d50416270a204c6d106ca4e3438843ad8e0e118422e8a5d13de20841d690b1167a285c3c6836508120e7441c867d243227644d782dd2d7a420ca634409881220e6105844d8dea12d4230865b0b7a081431044098e0e2084858878d142e1d14501846108ba19f490c89d905ba082c17f8df51de50eb638388210e8a280c37a805714ba17f4230845d0812310c10582050b7a27144d78621075a0b8433e897713b2525c8278a3488130db420d870710421d14501872914ba043c230845d122201cc226867d1a82114417d89af0812218c41c8d6892231f54264444d86da0c44087844d08a20f846a982fb0c420ca2467d07b135d1e163798b208ebf27dc23189fc8d3f25ac2318970831b1bb4600417b8dda1bc410b415d88c2117433086691fb6288a0a4c10f05e6052202bc057099105260a4810e80af05740bd8a250d3e28a43d58073021a0d941b5835f140e252c4f087db117e) (q (ReplayFast.packedGroup 6 0x46c2fb85fb0c1e44ec2c59617291a261c4ad85431325183e05b961c8bf712cc00b825d02f917de7e8810e8bcb043c17c844906721e2c25a84b308c2117c37993c30d9908ae19e822a847b043c25a846108ba4cbc88e86832c29083608981d903ae04d402b843b0406043c3f082f9096a004400a8085265e34ac88e41d783b204d40898057047a075c101839d0f4208342d3c6f50b720bbc2d385fd0bd6295a2d3c4b50cb61e845b18fa30a82077432589ee8a831be452e420d896a196c230845d0b7a08142ef82530c122d8c33f854103ba297452f8a570df208322a0c4b50cfe11744f789f113d6192c106c6691f16124c6d941d783b2044c11e87e1026a015c00885a7041a518c18887a109660f9c60f8b3b0a8217f40eb86d10daa28d22d3c4610d6256942de829924c108360ec8113047a1f84222843d0f4204d402b84b50966118422f8017041a0f9cb4b83cf02fa1d2c36686cf0de615042fe81d68a83004400b811d12ea371c13d41d7879e0f9c08289e313de27744b18c7d0a86244a082c3e70022005c08e84b3079e05f41ce810f27fe4bb41af88f311ea217c4258897081237cc148963513ee28d40eb81051de110264b2896b12ee13b4a68420d83b2044c11e87e1041a04d21d9c9bd138626d44af80f927fd0cbe22e82d79e06124c6ba420d802a005c106940a847b076409a846100221174376876f0b7a0b5c11e82d1049a0a2cb1281770c425694a368e491fb508f60ec81350dda11843b785bd0b3a004422f8f25065e08f4ad290dd28c657341368297193e2c94626432f9e4a0b5c37684610ede16f43b3810f0022117c00b94b12b4a4374410833928c6054c1f9811c85af118422f834706a6437211ec1d900ae04d437684610ede16f408983050776117412996170b16586c29084b50c1219fc101857f1a1600443b7874d08c2117c05395f921ba08f416ac025281d08f662d8de10d1a31620ecc1350226043c2308011002a01cc61c86ed174608f40ec82fb03ee0dd4228844f069a10641f583e927420304b3d854083b3044c0398ba3026a30e4376846103b216f432a940b1dda4f1a0ecc073021e2e8c61c84b508ba076422782f30d06598c5a0423d86720d0c49341d987d20f94a054135822604d4204810f047a033c06480d300ae0ecc09a81130022117c00a801708ba13242c58f25167613ec27c94db0fc20cbc31182d5119601dc1e882d724d21124a0e81a903b10cbe25a8f250cae1bdc27d857f09ca005c22e90272c26570c7d185550a42424ca028181065e4ea22aacf851f7e3ef478f8e711c3609cc279c2a508db0094936443b88ba583a210cd07092630d211ec1350226102411e81350226015c25a845f08ba1e84792960f09f613e437b87e10cae188c16a80ef0d9e4f5c1ba83d108920e745ea83ac847b04d408984091e4a08f43f044099e4a30e218ec60f063a297a1deca1313e6277c1d393fe877708a43f380728767118422e85df0bf6179489f8915213617dc4d6432f821e004403b88bf04290b2e1658a4d20ba2652165c2cb131615444c442cb8aaa155c51c423d896a195c08782fb05f22f3431183951f4504d608989d10596015c25a85fd0f5608f41978e8d06ca101c09a866127621a0c1d984632e9623cc47a90b710961e1c394873506c61d7c4f1825d1f9e26f21d9c40706ca1eac5178c7d11e642dc3c390590e5209741b189bf13d20b8c1d99716826b044c4e882cb00ae1eac039832f0fce17f422f845d05aa0bbc2c585150776118c5278d1902690eee22e8a31145619a42378f86865f08f408989d105961eac03983058fb6132216ac6232432186211ec11313a20b2c02b85fd096a195c6e8823d0cfe18647d18647149e19a47d2423d8596015c6e886d10226274439587ab00e61f8408782ef0c460dd417d92190cc20f44224839d047a28bc323875d1212240c47b90b72e960cbc9a3423d9ba21b4439587ab0bfa31f447988f5216e225c9a3875d0f46104c1ca869f2b1a0fe2089c057047a0b5408982cb09920eec6e880df0f6e1f54746830506ca2514230845d0cfa0ef416e8500860b12d432b85fd1f46191c8c9830506ca108447e906d11f6238421484090cc221d41728c1b1351102625a86571f463e941ca86470d1a3f24204875f04ba274a210d13123261c42204c6a30d4219ac8608a58877b05dc2fe870708c2117c22e85d50cc21e341de43eda41226a21ddc4c9047a044c16580570bfa0b54383846108be117431186190cfa486433083bb0f421f543c68e8d06ca140416e8177077b1b3436788748777043c85883bd08360bec2284113822613220f2ca4503ca2632089c2d5047a044c858841b077a0eec22843bd887642c2089c4b50776108408943bb847a12d416a865700ae043c22e83bb2c1e188c17b839527ad0eee069810e85eb091c3114113847a015c089845d05ea583c128862285eb044c0088015049e021473f82f48227044c17ac7d50f4208f425a82d50cae015c08784b308c2004422f8015002e117437b84f909f61b3c077926905ea188c30c8077076219f4b0b821702f2030406a81ad1bd60eb42d383311e710eb652e91c513dd0cc63ac8bd485eb08f402b810f002211749f5960e82271f5402b823d05aa2cec2bf84e5096a195c08784610022005422e8181022639fc2c594db05ea) (ReplayFast.packedGroup 6 0x3e445fb8f3484530a34089810f098e01cc11481df096a1de4a178d34860b118462a428da9720a342d384b52dcd0a3618287d709920a340ef93cf0dca12cc8fc857526ca0c741978ef31e6a0e3449882e5123d0e3650682e5134d0cbe25980170b4e05f437284c926ca47e42ba848f030e25e408582ff071a25b20c3c19d030e3b5a18ec6e5060a1f5c26493650966077c9e791f90aea17dc247828d0e9a043c25a818119ee0c5c5fe949904da0274305867f063a0cbc7058f951f3a00941d1c5210b06482a197c3a324fe190c19743a39c1a0d663468de0865f12cc8fc857508aa022c9e688050ffa21ac1e5832f1e263c349618f0a865f12cc8fc857505ca1a344d389b109fa3e7a18ecf391e761a34779430583be1de2155c2911cf6061c745428d851a40340ef82d102ee0ef41468729021e032c06893cf0b4e1b9425987a10fae132424786bd0e4a47e42ef860b0aea0c1415589fb148e1034b994305896647e42ba8a4d055738142c18e06851b043c06981df0ef212d425987d70e3a57ac26441df821e12d414684c702261b943eb85a700e61dd41558c01060a0de40ef865504d10c16087828d098e1a9408942ab821e0a3426381130fae35c2146c2ab0e720a3436983bc851b0a3403982ab0e0e08a420d8305031a4e841ac430586260ce40bb82d10fe2112a146c2ab0e721c1c1b1846108be1f3c3e5876b0ede0d449d384c920b605dc18e8f25051a0e9c32a83a30c26327c182832f1411184e1a3810f002252c4ae643a3896a118422e83a2851b1dbc146431d891e043c0088015002e11748a0831d00f201ec0678f252b9a1a7a18ec011002e005422e914105a20ce412d8d8519b60e9c32a86c885570c743b2876b05560ef419c8725063a1d9415583bd0992123c2528439896647e42ba8f2506720d1c00881572b9a343c68992f119010aae18e876f0556043c25983bb23f215d421c93a706a6184c68a469f9b0a323a309c2cb0f16032c90b43fd80f60bec12d431d80e60c741fe80728c1f190476045f788c218442de45a786261cfc1de451d92ba0b6c4b043fda9720ff2226c96f12a207b45064439867205dc1688448884312d48de43bd8e0a1b9489043a7874e27cc83089dc876b0d8ca0543a38c3619f4b0f438b8e720d8c10a433385223a2c0ce8e9e865f0cbc4b183a313b90cbe1da839f12c90c1608783f31fa108f6259878f0ae908ae50b82e5135d08662db85ac841b1b7459693bb0eb9077e02b8e8d0f6627420ecc647135228bc17285431e1504d671b940a82270764089846108ba075c0ef820d043208f431081350fc208ac2ee83d1163a112217fc95d05ca259a09ac1df096a086411e95a5026a1bb4230845f0022518c9f842ab869a0d0c9d3428d99a233549d3423d8432177c10681df03ae07643d081350226015c22e85b90b6e094c1028251047a0c1419782e92c2e425c17f828d05550bfe50484ed07790a3614681dd073e4182146c2e3136908f63f0844906862b5a10cc20d03be075c0ec87a1026a044c02b84b508c2004422f845d05de08643f0865b089a16f4826820f0b4e0dd4224834b083210543078ddd0a3a27c44f289e312fe22ac4f7421983be076409a84610dda16f410c967d274d086610c97651a39086609a81df03ae076402b8205060a347422e84910bfa33346f38a12841b0764168817703be12d4106865b274e043c1c58057021e1174bb295a501a61082106c2d102ee077c0ec87a1026a044c230845f08ba08f4146820d0dea38dc2ef95a50c421b3439482190fc20bfc39f8fdb0cc217dc1b4843920da20f4b1f8613066628644e38a052609184e1b4963f0666572a2fbca5f1426270c5008dbb07421e1c85c9304843304d4146820d0dea0b440bb846108be044c0ec823d1c6e569436687290c42177c3d0810f096a117417986830bba08642fb8a5f0822275a2fbc3692c7e179641e843991fa1c5a146c113026a076411e82d102ee077c02b810f096a118422f940b132e26b44d886f51c6e569431086cd051a1f844d782f30c961a0c4cc866f1f510a3639485fd05a21e84087873f133a0a34179841113310a36206899705a2118422e82ff133e3f6c1b283a10cc252b421c423d821e118417d87e10dda09342de420d83be0044117820e83bf04d4230845f041a1bb432a85bd040656942f282d102ee1b3481f81d9026a083437684610caa16f4089823d0776179422e82030c4212d408782ed0d0617741a4833d069e569422f82d102ee1b3439f828d0416075c3d0858b08ba117c28e84b30022005400b900716ea055c0ef811b228a17dc0ca8e108c1f12cc22f845d2b7517de5098a091416286430789828bcb044c11e83bb026a083437684610caa16f410186212b4a075c0ec87a1021e12d4259801108be005422e85e5010a17dc341825d0502162c28a82e9256a2f448a2861312ce25e44ba896b12ba256c4b68361114517de25a846108be11742fb460f974e228a2fdc2db05ca27322f2c135041a1bb423086550b7a080c31095a5096a117c22e85e50bef3f6c2ee8345224e1b322f2c113096a1a0c12e910b021e0a0406a423d841a0c140ec420d83ae076408984b50fc20834a4896f8841b043c0eb811303b21f843ef82f90456083409a8057096a004400a801708ba188411e808516821a0c1e896970bca))) (q (ReplayFast.packedGroup 6 0x106c11485df1d3e3ccc148896b12ea34ec08289628767177c03a84b50022196c05383b31c0a3e541398f0a8a7f042c20d8149089a08a408784b508725b7c0a4810f0216106c2268229087211241b68375281511360a4810b083612d40088017223a113427e853f0c06047229fc149096a042c20d911d089a5b7c27ec011002e5a5c1f3811c889b075c089844ba7f2043a21cc3e71fa10fae323895285a7131c08741d78216043c25a89411b69055608784b51282075c085841b021e004400a801708ba4214227911d08921e84114833d06da0dd48a082d328163f441f5969b12d625d449f815512c50fae08581d7083611241b683750502502a194c079094d075e0eb84b50022005c19496e102390ca619381d78216075c3ea884106ba043a0ebc89500ea075c15ac44d146a25dc29f8a4a83af042c1f582b50fa61e8403a81d7146a25dc52e83291c6e27bc07c8b32865301d427e897683af042c1f582b50fa6075c24784450f420ca44ba843911a605ec7d94439873a167471b927f12c651ac70a8de30d2e0772194c43902160fac15a87d303ae12cc08784b5002e112ca35827b02fa05e41e783290d5201ec6a486808897042c15a87d309f910e608583eb056a11143e980750872113422544fd82f6371cb4d444d977235bc4b5444b88963ecc78d86911f6d112e2258f190d123c72225c68d0d2e3ed221cc46108ba175451a89771496297452c853f0bd256e47da868d1f650ad620d807500e632ac6da8c2f056a422a1f5c07507d6103608784b505f2196a1f5c10b083601d425a840d07d60a2432d440d896a0dd432d829908910fae0858db50226123c20d8075096a004400b86570cb65a5c1d883eb02360474956911c87d71674b4d973887635a5c25984610022005c22e8d850bb20cf422492ad079e04741ab8f2e821701d40878c3902161f741aec4c7022508a60088017023608a489a432f99223a92165c4b50b49042e08584c885570cfc8a6428d9eb626a2085c10b00ea30e408787df09660de425a8011051a526439295eb0dce4efa146c0110c22185c4298cf68453004400b90e0821701d4259848f1872043c3ef84b508be005422e810b00f24f849ef932f2296129c2ba82cb223a03042ef861105f20344090865d072a3872085c075091e30e408787df06f2042c11481b7036603448d78415089108a61bc810f0022005cae6811b0dd6310c2fb8ad708920bec17c91ac821701d461c87df06f2043c25a8011002e045c428810b0832112417c81878cb634da085c0170022045c259817902162144155410b92b624fc0f4810a82f7118422e8da721362f320b4c30519ed055607b8b3280eb005c03a86f10dde004422e845f02aa4f8408d810f051a044c26391f9045214543c88519026e0d3c1a587cf0eda12d40b481b7018a034404e85a882d3005c008811b0666256c22681e9127d0556146810f022601d437782290eda1bc42478011002e11740b4811b02aa033c25385df02f60274199810b12ea25b449f8963030e25aa18ecd9b03bf050c7524155802e01d437886ef002205a408d828d022608a43b686ed091e00540db819512d6042c4ba896d02aa24fc4b185f1030f048c1ae80f7211a160c74f4169851a043c08980750dde08a437886ed091e077c25a846108ba04f403c84a702d205ecb6881870196103417b8dfd1aaa36e430d8ead29ca17720c3c6ef0022005c3788151023a1bb40878015042a035465683b1018105ee008817b00e905a608784b50022005c0a893df22ae04743558e1e80eb043c1468113098e01d41dd8c01051a044c0ef810f02d205dc168848f00220c742ce861528c609b43f78186863b0a34089810f03be05dc0b484a5184e117467e82d100221b24927822f04da2d340c3cb39189905a622e83450022005400b83052282369c68c40758452043c1468113098e077c25a84b308c2117c22e87cf23f215d403a82ef204e57ac1828da7019201ec06780d30aaa34c41658d1921ba459203ac10f051a044c26382290f9e47e424781df096a118422e84a500ea06041f5818702d2103493f859d063a0b2c6a495470d060cf41ba9618863b043c012809310021fe4402886b051a044c247927f0b3a077c20684c7096608a43e791f90aea10a43a6845d1b2e3e747ba8f351e1a593401e8273079655347504187896647e42ba810f096a117406280d122ca0b2c7ce8f751cbe3c34b85868d1f3d05a6146810f0226131c11487cf23f201d425284b30aea12d470382cb02d235241354075851a044c25285df021e131c11487cf091e0c7403a810f051a044c26384b304521f3c8fc8575030e0b2c8a582290f9e043c1468113098e123c230801108be005c7928439022e421c1488c8521ba0cca0c3c10f0966118422f80171a26381c68a80c501a243748b28f3502f2061a03ac4b323f215d44bc810b12da15446898d1522421cfc7928074863b0a34089810f098e12cc11487cf23f215d424781df063a10341978979021625b493f86490aa23e72197c091065e2432206c0cb0d790cbe259801707a605f4a4a431d81220a3408984a50bbe08a43e787a1021e131c24793b509ca10e418e8a49170a0e741f283e907650c76087828d0226131c24793b5096608a43e791f90aea10a43a68979021625d44b6895f0aa253ac17c83e91e1a) (q (ReplayFast.packedGroup 6 0x42c40a487190f42118422f84c90fca182c82d80f5135626744d287010b1e0c2c39883a5299e242442d84d3055905560f2807500e642c40a4871908be087411e8155055b13e44d1423d85720ab411e810900ea01cc25a809f0cae28342a98f9c82ab08740f2807500e642c40a4871908be0b1c27c8154858f0d84230807500e642c40f281490e32117c11e87e520b604241e287a102ee448439482c705ae0e941998fc90db252f2199c09f03d6291216bc07503d6292a163c1eb13f50ae60f2807500e642c40a4845f08ba0ab428a84610e3208f43f2905b013e282c52089a5147627e4172840506c21d8a156c07300ea42c411e87e5037207940a48719078a12cc22f845d0aee1e3c28c8347224108f603a8073216205243e8821d037204240f28719096a027c32b84b308be08f4282857d1f3a155c27c8a36847b079403a80732162052438c845f08ba162c28a891c843b01d403990b1013e043c22f845d043a08f42c584c70a2a015c2318a3a847b087403a807321621f9408481e502921c6425a809f0cae0f1422f845d1f2a347c890878f0a2a290429e8a38843b06e408481e500ea01cc85881490e3212d404f86570966118422f80170a0a08743f2857720b63e740bf81bd1db9087628284e50372042403a80732162052425a809f0cae043c25987d10afa3e742ab84c713a107667ce81c51cc504260f2807500e642c40a4871d021e08740ac810903b224ec231823d00ad0766084821d03ca01d403990b102921c7408781d9169108f603c815683b3027c0398a0f055a0b9410e815908ba079403a90b10292117c9f08a3b14a6042409e871d021e0b4c02b815701a603242c58f0b1e1a3c0c72181d908e24b5a084c21d02b211740f2807500e642c40a4845f27c21c641e2809f0f420d1c09591210212294c51d898d145e08f416987d11156274211ec09f145e28ec03a8a5300e642c4522823d0aa645aa0acc1e500ea01cc85881490e323c02084c15900ea0874095809f002224ec231805705a60544163810905710b1e03a86471ec5056603a8073216207940a48719078a0d1c890821d0256117422f93e1021e01e4a0e805702b2118c49d421d80ea079403990b102921c641e2845f08ba087428a8519068e44843c7858b0fc90ab604f807507d9087604f8075072a079403990b102921c642ef82ad142e26bc115895914820d843818123043a08ec41d82c7066e09dc65c42c788c2117c203840116a2298210ec07300ea08ac4d7814903ca043c10e821f13b22964176860b058d0ab604f83eb0c8e027c03a9093072a01cc0878a0f135228ec172870302460ab44e982ed058e123c3f78de1013a07b44b842c78022005422e8057010a0b5a156c07500e642c40f281490e320f1404f89a9141e0b940bb91210bbe117414f88db055a19ac3378a4f14aa182c3e884c8855b100c10e83611ef6348c94e82ad03ce42aa15cc09f00ea0f8a146c28d0bc217d44d541e5813e004457c814883af027c5188463149d027e174809f00ea01cc85884b508be11740a486110c0a40cc02b84c90fa2162c33f85150572075c5208a5903ca298215cc4b50cfe11744d889a5135607963348e8083af12d404f81490c0a01d403990b10c2213243e8867f0b16015c38c83c50bbe1e840eb831322421ca40f28a09146228dc0aa8fc483cb0e0c22f845d0a2a01d403990b10f42079452d8a11147a101c172972b1156263c15c866f13a90ae60398a11021e4ad4427895503da25ca0f2c45f08ba145403a807321621e840f28a0b14860b947e241e588aa11742378f7b1ee63dd433484c10cc6150c29d84ed123625e4409852b1d361ff4767938b034e37f20ebc4b5013e0524302807500e642c430884c90fa219fc38c871d078a043c2598011002e1d2c4109121068e0d0c1a2817705a2055464f811b02ae03245b9415585ca28220a4c07500e642c408781130217131c3f44105896a196c09a40df98824bc4629409f8022005422e809f00ae044cb0786e708a640e4042409f80ea01cc858810f098e1fa437385450bed01ce03a810501be027c264810b0fbe106c247807309ca043c2598011002e117437b81490de6055427d8115214a01e48a584a70aee0ae413682f9276a44741e781d711a6191c0f241d7873a177c259801702f212d432b80df0f420fec70a8e1d0b06279a0aac07500e60524379809f0dee041406f810b0fbe106c15c801107ce5be410a41499e0201ca085c77500e5041604f807300ea00440828a5d0dd20de426494c30e4a1bdc163410580ea1c3404f8cab00e61bdc4f786d706be13ec17480ef14a64f64ba540f588be11742b98514813f01cc0878c2106b901ce03a810b083605542ef81d70292027c3ea8451089e01cc06f836d06ea21641ce8a5d20f627ba04fc14903ae05542ef810b083601d4655853f056a04141b680f5146a28cc4b586d10e1e23d444b809f13ee0f3422440f5821605540eb814900ea32ac039844d083608a429f82b5020a3a7c2ef846108be13c407a897712ea31f447a875b112e25c437a905b20fa0e7420440f5995603d44ab8c7d12b223d444b895700e6118422f86db0eb6254c04f86f520b6251a082c53f0216106c0a4844d045204141ce8e9f06660ece4b58291127e03dc4b1410582aa075c0a480751956113429f83b30216) (ReplayFast.packedGroup 6 0x33cc136813500ba04fc230845f07820ebc4cd899d0dea416c9f9810d1361087613685bf00ba015c25a8011060a1bb430a9463031a19fc4d8866919ea371203ac1e504da017402b813f096a196c03a861519de33c49d34075896a09b432d96810b7e015c09f84b5031a4e9c33f80751361086602b813f0ede332466593a683cb09b40ae81d78bbe015c09f84b508c2117c72d865b0dda1dbc10281d72762409c9d387cf20b60e9c66441d780ae04fc3b783510bbe017408785c11a7e4e9c189833907fa0e9a0aec5df04da017408784b5096604d40acc07b2bd5055602b8df0821349bc410409f80ae11747a3407380ae3d4202ec4c9013e015c09f810f08ba3d1c02e87dd0fa21f5c2c58f4f1ea212ec0398d81007a042477b80d1019637c4725801d0227066c61b4109896a12cc02b8ce319ce04fc22e8f47092a3d4c38c91210e96042411581131eaa1d641c98f268227015c22e8f47092a3d4c6718ce7027e1c6410c91208213015c25a84e31cea19fc07c407380e6015c09f84c900ba1f5c3e8810f096a004400a808501a6138c84f8ef70cfe195c07ccf57014f1a347aa40738992017404f8073014e015c09e813f0b16015c7a8805701f23d3a053c057021e0dfc09e813f0fae1f4422e8f4719c6339c2bf84b5096636040a881570b16125401e812b1e9e3d447a980a70e324a5c8908e4b0e96032c06283831dee37c499091490ffa10bc7f78f27185a5714765405d88ba015c7a384c90afe01cc09f810f00ba04f42c58f4f1ea203e46c08151007a029c94b8e4b0196031477b8df1264245243fe8803085e3fbc4178f2700ae0044193955918e23b2a053c057002206040cd819d031237c47938ecb052a029a07cc45d00ae3d1c08780c9019e392c6f8804103364b5a02ec09f00e6132407c810908ba015c7a3857f027e1e84087858b1e9e3d4402e894f12ae253426984710daa31f447d88f5111e227424e84f5003e5b1c72580cb018a3bdc6f8932122922004172948e8213118422e85df0bfa17ac3008a57213626b202ec45d00ae3d1c264813f0b163d4425d8f4f0a4201cc04f80f90afe1e8422a8f5300ba24645198a2b06d611bc38b8a3111f6223c470849d00c2268c90c86090cc228bc98d869c80bb015c7a9845d1e8e01cc04f80f90022005402e8a3f09a611bc52b8109205a3602084c0571ea604fc3d08011002e01840a189ad1d264864304811b0cc2294436f84f5113e238434e86490402270a02ec0571ea611747a384c9027e162c7a884bb1e9e03e404f80730f42043c00880170daa31f447d88f5111e227424e80610286017474984f50236134cbab89a51c9603146f893210ffa220c10291b308f903e622e8057099204fc22f858b0a2903d66e4903513b5027e26480731436042451286d501f203d404f8057027e1e8408784b508c2117c22e8ce31e8e1c3c89088f311ea23f439490b7112e41b40898a2702aa27d482d8a29162e273c0ae8f57268e5c2c2098e4b016e26120aaca270e52015c09f87a1096a12cc1c1874b0faa1e345038f5706ca0e944218fc8822703d404f80570212338c89080f91ea604fc230845f274e437439f87db1e4e27d4503892511be188a084c4c900ae04fc3d087dd0fa21f5c5038a29144e101c3958109206626841728113144617b4b9941138c0a0bba084c057027e1f5c51387d114521cac3ee8a07080e12d432b8a210c8e04247b3811309c62684172900b139e1a0c3378f6c822728a402b84b5144619fc086c6691ed904262ef810881eb1ae435980f5077a1b9c08641098bc20bbc51140f5944a03d41af89e10de21bd408640f581f2027c0398a1b00ae3d4c0848e9301ea16e4086ca2700ae12d432b8a210c8e3d52084c057027e1e8451286cf0dfa03e47a988f5113a23ec45d80731436004422f801708ba03bc27a86ad09a6042450e8a270a2a4f8427b811b143e1bd42b3810d0c45042607c86cf00ae1bb42d58a2081f328944378d3881eb1acc35c8057027e043c230801108be1bb486e836313c203e44b48fd1042d027e02b84b50e121c1c9d88a23145201d63348cf480e7015c25a845f1e4a0ba427c84fb0dee195c3748f5519ee03bc367805700e60cc47a7407380ae04fc3d083ac80af043c22f80f5021201ec0898d7b096a03d4087810900f6044c271807500e642c426487d10cfe162c02b809f019211740eb89d10cd23dec7cf8f971cca11bc239855a821303d425a809f00ea195c03990b108be117408480570226132421d84e30fa2162c38c867f27ae145427c81d71ba2274433486471c9a3dea084c2d30211052652c866b13b1042607a807500e642c4087845d09921fa403d8617094d03d60f280f509921294230807500e642c40a4871908be1f9482d8155021212d404f8657078a043c22e8f791a3e366c8908159004200f43c78f9d1f2a12ec15a821d1cc6032c7888583071908760c0810f096a4a1c70f8e0a81eb056403a8073216205243e880f502aa07942ef809f0f42043c10e82d300ae27441fc8dd11d1a162c172872b08224ad4280421d821201d425a809f0cae004400a845d05a6015c04293d681eb04240f2807500e642c40a484b5013e195c4d480f50fa226c410e89a308c6015c305867f135619a47d4421d8eea052207ac075135e027c4d486d902aa25ec039899f03ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc07b810900ea027c02e8607138226ac082864b14b20044107815d031a296c37682e114ae28447928a31264a0e8484b89fe820b017430389c105c2123c02b813f021e12d422e8cf31e9a3bf49f98f6d097a032c72880412722222440894dc81ef01cc6bf409f80e6015c09f846108ba056409a8bcd01ee027c678940b072a1754177878d06c5027e03a8073138205ec07b810d212501ce02e8057027e043c23084c700e601ec25280cf01a6027c0828305209a1f7c20d83b11ea50416087807300ba129403d8057179a3d4a04fc10f00e60174252807b098e015c09f810502d21fa2039c07300ae3bdc087826d00ea0344065805d091e015c22e8f471b0237c472590f321b24e42039c075021601cc04f81550d1a0174087848f00ae12d46f88d811eae031401e86811c960a7c25f811e82ab017411d86070d520b4408784c708c2004422e81551fb619f41dd83d1058d055602b813f00e612d4230845d02aa0a5c0eb83490bba1e4c3414297821e02740628057027e12d42598461002e117419e85dd224a1a0caab81791d85075e087805d098e0b4411d86a903ae147414b82cb071a17ec0f8899e85970fa4224429780ba181c02b813f0d52043c2638011058e1fa20ebc05700e6043c04e8df080e7015c22e8f4704da01cc02b8d8080e7017408784c700ea123c02b813f096600f487987fd110611e4a28847b0976141403991fb1ead042e02e810f098e09b42478057027e12cc22e8f4d1b1200f41408df9021611e4a28847b09763db428291fb1ec9042e86c90f2820b0c4402b813f052e1fa207bc05702f63d9a03ac1051d3a01d418885bf00ae04fc08281d7274e33c42db810b0402186a03ac10500ea07742df8057027e043c25a876b0ede07949d38c01276233d4af380f505e61e2a03ac10f01ee041403a805d096a118400880170cae0b2c11d807902361bcc9e4423b88ba129c02e40f79cee041203ac10503ae015c09f84b500ea31e41748e9680eb041411d8057027e043c25a80750cb6077421c87e880eb08ec19a810500ae04fc3b7807500ba043c0db809d136a26f407b93f91285041602b81051ea908ee0828057052a08ec7aa81d7958e075c1018e5a852b015c0088017023a3d5422f82d309f108ee082805704760a5474c8057096a04fc63c82e998f64e9c2d24295820a015c7aa845f052a0a4427f82d3896a1bbc379865685230a441d942958896017211dc05d021e1174194810500ae3d9c677813f19e24e9c25a82950cad05f626387de820b05f402e810f08ba041430a820b80f6129a082c17d0b7e0414105823b00ae338c0c6423b80ae12d433f82d6841705f4082805d021e108417982ed0212063416983ba820b396c03a805d00ae04fc3d0810f020a0b4426387e905e60be44e1899713660da410f9726820b396c0be807500ba015c09f820b13862714082899702124d6c10f836911f620ec11d868d047a4fcc7ab420b8416017402b813f021e131c3ef87e908360bdc1f3829500f20ba427e815085ef015c09f805d021e131c3ef87e908361c1c320820b08c244742248339052a0ab482693f305af3d5c15cc68d1ded0ab6087822908710a5602e810f098e015c0088017022a1e1415a8f4e82fb16fc02b813f00222b1c0be8295072a0ae430d81dd055a1f7c3f482d108360b1eb4b821485730e54087805d00ae04fc26387df0fd2106cb7c42ad872a015c09f810f1df607745f942978de230041dd429580ae0a5434686690cd63bdc0878011052e0bb417c82f713b608ac1c5429780ea043c4e389b30e0e1ce417883b4852b2b1c3208057027e08f414a8f69204e1e341b1816902b3017408784b50966056214ac5bf02fa186c02e810f00ae04fc25a84c71e4e3d5c33f86810f221f3c1788f511dee3d3c21785831419079602b8ce282fb015c09f846108be05f40f2823d19c6437211ec057096a33e20f2c057027e118422f868d03ca11141158b9721b908ae02e8057027e043c26395e683cb015c09f846108be32d464a90dc83bb0b4c02e417d872a0e7456380750b7e015c09f87a102fa186c1008bd514ba07744f7417d872a0a5c145805d091e015c087845d1e963bec6fb817d045e01ec91a8d8682fb0a5c02b84b30022005c10a958f07c20f54193817d2c5e0bfa03ac26d00ea042c0f29093043b015c7aa41e580ea09b4085826d096a004410b86f102ba3b32086c057027e043c230845f19e233bc7b390dd1e5609c413a8efb01a237da085c4b50cb101d613684b50216196c0858075045e09b402b813f0022117c3b28e5b28c616dc678943282170434085415d84da12d4b02410b82ba09b403a822f021216fc02b813f096a118422f82e10216063433f8a5f0cd233d486e8f2c8217017402b813f021e150479c8efd088a042a0aec26d00ea08bc084813500ba015c09f810f021a0b840ae8d630a8233cc77e93f305e63db433589d682bb09b40868075045e502c08485bf00ae12d40c6867f14be19a467a91ab1041043603a815d043e015c09f87a106d21794170823a82130044a31407584da017402b801103ca01d4677861528c501d603a821d03ca09b402e8057027e1e8408781090c2a08147b384c70a821fa417d864b1df627bc13881dc821301d410e89af0c96043479c805719e609b4084940a821b015c10e89af0c96) (ReplayFast.packedGroup 6 0x13c62c381bb26f5138e217950088ab13b422a92708973470c45a815c896b13b49be44b38dce1c9224ed1a70569121614c955088eb14940a5447380564772238c19928951156a8b854c813712fc020845480df00c48229689013601bc10c446f8f862db20c1c437030511862c3874f0a91117e2ce9220848f091c94f445d834a10c222dc4370b0e07ea22ac1bb02a9114e24884d48023041c008444d8b0602b2225c0e701ca14da21dc0c31c1510861978f5486bf00cc08d965506bd104e59885f11669104655085f11549103627d8a81081338146f884ed1b85101e2c1935882b3069c0ac440586720d1412d946288070084980846687fb0d24832908e87f709d41398ef287f30ab4954418d84ee06321f6d22b21a10fae86d93c110a2188a1f3c75522c10f8ea828f5287c350dc794438f805a0ad6072801882770c9c019863b04fe5b9c8cf93d328760e3c16182b5234e4a1414a813902750f6614c940887ab173499c41918a4e06421e8c1390a350f360078214878b4e4c442435d8c660d721e1c26d19f50ec61d88e5c8783167465943bd884e0b321ddcedb2b2e3cda1dbc70308f90ed6acb81b68767473434043b1818e36521d7cedb286e3cda1d6c4591026220cba843a781ca046a1d0c7650fc10e6eb288656872b069473943938c5e44921c6c63b224905b60b6801887171fd4756436b84162dfa0acc2290c7605621b4d50b03650d961ef917286c70a240a443618a3e07721afd5bd260d0d7629781dc85e70bcc3f343518532515219ac63b26e904a6125957d02510cce07a80158a4a0052198c1431b850ca60a18e2e8443088438988a90b850c6e17d8f1508663bca187c7010e0611d2186c1431cd50c2e0a18e9e860b426491042ff833a1a9a17dc42f23110be61558c8a85ef4a5440442ef833a38e2174c08f262108262b285710fcd0046008820885a700445ff42cb80224912163c01123e50ad60088c1c855b00447fe4139802204e214bc01121590a5600893d08523004480f428d80221212134c011202908f6008969484770044618422b8022534a114c01122010876008927a8433004486b420d80221cea105c011259d0796008926a83c7004481041e180223f7a0eec01109710066008801883af0a1c9c7418d92920bf20c3d25510f105f614c941282f7038cace41698c7631720aec4ed0a8d0566901826882ab47bc48b414f857e02fc87391710c7609ac026824522060e6c1818745039e4ca43c441498c6a144209fc1a5234904d6186830f0fd5047e6c080c71c95043e0e484c3031e4a1a086cf0b005e3812085c1e103d6079c0f18ae68213149c4764105804211a2081c7a10b1903fe3d487af15b103de283845a81eb040c00180fe813f010425f92a100064a2203dc01125ca49ec801407988c603ea03ac7cb20a501ce008917f2e2a1e6a02ec185244a562202bc39104d5005e2b8917e802b0edc106401180e6015c09f8011002a1f2c3ec809f01ee286450780f505de409c50886690bc23da200ac0730e0a017402b813f096a005430887190c16195c6718f5500ea448200ac07300ae04fc00a83790fa60bbc03987250d66005a00ac01100ba015c08784b5096657ac7a9801500f6362c508401180f201cc21480f701ea027c3728011293240e410a40f580ae04fc03987cb0e0a017408784b50c16338c33f93a71eae3d5407a82ed057103de03985a71bbd027e03986e50b4e1c1402e8057027e17dc3b282190caa0d8c1d3407980f20c4403987050dd6448402e8057096a027c308860b0cae3d5403ac075072a3d5c02b810f0d1a03dc77b82ed029103de02b810f0d1a191c77b8a4f05da19ac4e9409fa93201ca03cc073096a00440c3809f00e6017423080f7213e1b9c2fb95ed1cf201e207bc05d021e1174105801500ae0a347a9409f80e6017400883d880f310a402b8f271dee0b947c6407580ae04fc25a970e802f01cc382805d00ae043c25a84b32bd63d4c671807b051a1b9c890401580e61c1402e8057027e11840088015002e117435482ef228217541a2878d22421b9c7b58f5280e701cc03a8057027e07743f4407380ea01cc02b813f0c825a0c11593a680eb01cc02b813f00ea01e4384860e80f3015c09f80750f9e01cc087807905e603d40f2823d274d01e602b813f00ea01cc3b7878b0c1d01d603984b50cb6195c03a80790406361203cc09f096a01cc02b813f0cae310c07b865b08361f54383840d0c82017408784610022005400b845d0d5217548a0878d069e0d1419e912105a6041415a82951d2a0a4403c814e80eb027c25a807300ae04fc32b8c4301ee196c20d87d50e0e103402e846108ba33bc03a86a90baa1e3489082d31eba0ad4082d2ad223a0ab203ac073013e310c25a865b0836103403a846108be29644f58105073a0f0c1d5911d12e627fc82d82d30559041603a8a5700ae04fc3d08073013e310c4f592ed11ea225c425835f14b21b443ea8a47096a195c32088a1063628c4077878481ef01cc320807500ba015c09f87a108c2117c2ef85b50c0e416c52b8a5913d627fc39883ab2e85027e02e8057027e05f4087407380ea0174039809f01ee185435489c1149e192410e40f7813e01cc03a805d021e004407b8607021226ac4e081050c962964107815d0e42042c20b932f210e0bcc79282288217)) (q (ReplayFast.packedGroup 6 0x233e1ef817e904f02440cd8826919b14c446443b5876a43d2465cd3327c9232664382cb0e91231e06b90f48e6b54bc39a48a9a4fe46d495941298496034c4548128917f14cc29a9433265922ee0db81950ef22bb434596e8915700cc13b820f056a3f2caf848a9894a5694157404781a654dc125802d008d1276b7f8f3c855f092c01982772afa0abc7e593ad09390ba6174880b262909e613c929e808f129402348a3805a18d414191c10da613d410788c70cb51b4e31a8283278e470493c841d0da5228602096f2913f16dc31a922e913b18d410587dd1129225e31a82832cfa59b46d886428ccb160c3324873ace221ca350c5270d412256141971c8d8b12dcb7b414fad0a053a1ccc6c507310d1619e834481d714cc0754507833a141a321c6430cb105ee18a817a8c3713b430d45ed8bda52ca447d5772cd92226abb874290eb08fc8dc4873990e18d41058db1213121c684c865890df09d404c486d8042125c675485f9d4a3b747aa8d9b092e4b2a146d63b051a513242dc53103c521660bb8c4690a72fec1aa4851a93240cc107484f852a055a239cba505ca2f3a17ec20f2a3e084a158c38f1f96469a157c277275a0bf415882af08e50bf613b82fc909b127cb574047a00e021c02480472c6e2d02425cd551be2124c6fe4845a84a3c2a421cdf1092e3552332c45701164e2c33287fc8c97192cabe484187ae13d4107483f8b3a574a41ec27d08a920ee2ce9577065d20e60dd9286906f3acc9388fb081b713b406d4821849600b413b8837041d0636125818c903b5554a8c94709037075416290368fe32ecc13f959328e91f8614f838c8fbb14c40ee47d98f22449434284b708fe47ea3eac1431d4d1f4e2e587088da71b4c92b47cf8b96479c9d585168f97004c01a929921e91cee5b581bb0e751f263b7817c8f8b370c2768e048f77088c954453f85064f1c8e0924b0a7e4e7c20e97188f630b940fd47a39f2e13547534665912619923cbd17111e11e4e1c1967485fb571cb3a934d05f91996290866525851e3e28785cb22711e3601991c10a7e0c8c11d478b845e46c2192d26f04fe0c94a3a47898f1e1f923c3c22f2bc51e1635a90708eeb431c28b853302f114263ff88250a124c7a3b6c1bb02111d2631a923c8e8f1d1c3a443a98752194c2ab47659fe649248544763a426382a09fc275027d1d8629097028ebf18d4b5f4325864a1b323add375096e4db23a4c74903b9036e06d80270a4e062425c91c323d607a440d474f833a160c3a747558a6244a23a7c1c511923fa202bc63b00ad1d2e016812700fd1d16293818f272a4dba3a1c26f04e63ce239fc27316491cee7fa92f28e6b49a426c811685d70bac86394d48e67178416543c38786202a398d24d27811ca699e96aa8e430b0c87d4717a452195a388d1c1229e5212387d5e72cbd1c3622b936f0a4e201c20545b58b6a1222251c02d09451c2e23f867e8e1318ec33f46ff8b4244da37ec26d1fed1be6325924a8def211417346f5a222025a375d13d1ff5193e8e8864e8dd335d436ec1431d051b660a18e92826304c48b144a384a6128a36bd383116a489a352c4570d4a3fa236ac4c309fb007427e46d3867a0b3a12cc25922f104fe0d29439027d1b460e2950e8d9314840cd8583280917062e081b68d8310bc83946ad8c32364c31146ab803a503a354c63b230d1a9e0dd95748c13182425146a59022102a2adc55b2c022f92351c4c525911a860c4815d103a48b222ac19b2716409422a469fa60641d45b5467dae921e5c337c74303b919563a686548cd7167480e4669853e4aaa331c0e7286517ae3ab85ea8cbb2c0c0308bae8bef2a5496085f68cab18d4141865a8c97470427ad14f2e891186292846088bb09bc22e43e784e20f9a04dc18901350dce29384f4829f1a1c0a742a986e60aa21ccc6c30731138618984e08ba740bc2e945758f7a15d22adc7bf0ab517fe2db951c869f5a142ff4345868a0d3a324c08b178d190e2d78c4a8c37009c6a846138e064a9a307c03317e9180e381900486cb0d948b346018dfe1cca1ccc6bb073117fe34395a08bfb0eac73e440b811a2eea1a7c34f081506be38681ae8bf71adc28c45f785b62ad22f6d24d201a094410845eb834a482a2f4c6b50d821dda237c27b08dd13863a484e10d9917961b682108bc314b4ba945d586ea12122e9c8e5208208422d5c7bd0b5517361e993c68b8745b47c496a50f8e2b6a237c5c30f9211ba2e1cb8b0f8a2da22e0d375036116e6007820e8a8315043e287b315b516d6b4780188b571f0c3e48bec8b53108cab945a78b4e0b7416d8b288b4f2c9c1728b448b4b169460487c517c916963df87bd0f6e2f8a2bac7c90f622fc22adc7a50f7a2f9a2abcbb516ae2d741d28b5881ff54f407f96a7157d15565538aa31549109e21380728aa700946544551839a0b322a2cc0b250630243d48be28a871c2c63a43a1874248a43f04541957e1eac5614411882217fc2fa8ad48847109c21186828a7f0a0c10b453b9a6605e2209c4130bfe17d45c84537adaa2d546a187b717dd14ae24b92268a3b050c748451b828600dcb6345118c5e172cb7b45078eae202421981b92c9e0f1a280c18f0a4e43a227fc22f00c513f601b811289ef174c05d44f5831206ec26185832af620b441588251fe64e62239c47306a9) (q (ReplayFast.packedGroup 6 0xe2c3c788f124e216847cd48f19f5e52942458f168f1f01541c58091024a0164054878f09da49c426a848f11e203549b9880320460684268857f0c8e1532478c4d524e2167402c89132c351e3e0928f908eeb122c7cd46d78b0e1e3a340c49725d50e2e02a812500ae3e44276805909f63c3470381510286065c40a8ae514da3b640d5809d11e23cd20e4d6f5071504960e4812500a9072602a86810392146c8f48f0b09163e4a0e4c68100aa38140e48de1091638220e4ce09092e0722340c0550a361a020e4c6d7039202948968dd48d031a04a78880b104a4b9c76b4681804224a434084c90afe00dc0548f730286172ca4f87cf23ce4a5c9d5801309ba060496f87749253123c18641c98392329a38cc4972475049601b958681e30084a0c88010ff21ff44418ff304e600dc04684bf08da4be49c282a3054204940108457026a220c1398493169a498c9da830f01e208d480046d181aa54d2341d1e91b851a06249830c80af5094703405580ae01546c045c7ab0e365a02ac05700aa363402b8d650b8e015c6ca8041097e599c10e8d6a8b8f015c02a8d8d00ae35940208057030f36546cb84ed25a1015e02b8f5526a2015402b81871e8e3a4c77b804121a2561c3fe8f511fe618ec7fc829f0d3244947ac42ff9e6a43e40ecc42f1251061e7a38e931dee37c425f80410ff63d3cb338ecb03563c9c368821d1ea1015e02a818700ae076417f8e9a8973130c0e285830a424c3498742ff9d063a941398ed508da3a8414f863b224a1a6475441d981521af4247952480af01540c3935100ae3de4868880320463c0c7b984d524221a642478f75281a3df202bc18721a2200c81187fd1fe64d4401280a925123fe497c829f0972076476e80570c763ce48928f9519220bfc7d544b9a1a21ff47f98ff9053e064c94585c709723c3c31d91250d323e9a25cc0252512129434084b924e11a0610e8ed68b8f064c94590d10ffa3fcc7fc829f0082561c97c84bf110602a47cd948d1e1a129431d86830d0213ec7c885bf0b8e49c434c847d0b3a3e8428280eb04a643e482d87190c45214e27692ee8e6316748b7418780aa511c6e18e051bfa382c3e287310f8a009cae1846510fe408c6fe8e05032e061c97781691c1d1cc6020819725a2381c39891c310f221fc7f990231ff24bbc14f838d1c1d1cc625284b98b3a094c311940d0e61061e0c384b90b0638020c3c4ed00824b4470d85a1092218ec0c391c28767010425f8ff311064be47fc81b9053e0eca25ccdff1c02380c0cb85210b4212e22f9c57f099d0cd613880db885e1d641e34055a6a2036c2f98d811b3635d46158d65184e0cd46cb863b1b2a49c426a859d0b42123c6cc80550b9649dc847825110a50cd6ac1880320461ff47f792591ad60cd46ca93831af917ce9a885f326aa3d4c77b86971ea917ce06d9355128a3e8c7528193192223bc2f9920c928b58ec250935501b64d442358945128e554c4a486971d45252693885a10d325034b0449479d063c3cb6681930b4248324a2cf0b26aa1a5c7c940dba6a225144a38d811b3635546b2863b22be08a4884893d02de36646b585a101b5251e9a88d95128b251448e8e0a928b4d5448e8de10d2e382245ac8b525dd1e26a7091de8ecf1d9c3c444d98de61362377c6ef09b10cb619687b30f562f62184c3090295250e35b96068e4309fca36872092831d3449fc293267d24f62e5849f090e19fc9d5922282b306b40ac493b923e0daa207c49f081e5bbc156858c927322fc165464f803a1d643274931926249fa499ccb304da24ca49bc0b10ff924d631a83608e17034caf2456d8ada1c2a303c607036924be2b0929a924318bc3f3c56503b91b1e49784c88c0f18bc80d83f30cad0ff631783fd299111fe3178b990b1a0bce3b7959885db042c56f8921163109063178393281a162c88787910cfe0904473860b05e60352120d40d0b161e44259876f0ed618bc33f910f07264ec430380d5094e0bc4176847f203647ec0c582410bc1181e3c8910f0b162e640699723123e1b1c3f38725067e42ec5a744b38c5e19fc32b87e50fbe181c1bc84b287fb3ac41fe933c9267167480d49318b3a48e2058c4c31fe6224c058855f053e1dfc984492fa9ce1632495d2f91f0124a63ac959a924f2064947405d9c2e248c773805d1f01249649281890336376a492d4611c2d24360cd890c92473edc1398e16924304f40f987d2923f113c155961d0f22162ca06857b0af21374bad91d48cef08f42b38677090d2476067952c86d7162c1b5491b836a373c53f482b838a5384415944082b30a040ac91089233554cb1d49158c765b9c189813a884706a41c8842329ad22c60c496451162116a39ac87b2bad108e0d480e50c764db421187348d4f064445886a6921f2a3c1728a908fa72bcc5d081ed163d1e3e21b87532ad51c6e24f903b093e432215ed42b0fa50ab6487800d0026479c28985cb099a50ac3c78685057a0bc4156871b0c41244e12692769223035c307490da0ee025a485d02528f5242693a829b10834f1c8e088410da50da601487fb019e0da247ec19b20ad23ee1438635289a4144b6b948491eb237cb1d48f184e22bd2352c5210d49239e25284c891cb4fec167834b0676054a470c4372885237e2b0952691b70a0445f48d3ae0e475a2dcc31f0b71) (ReplayFast.packedGroup 6 0x104946880f102222f470285210b0604942af86250efe04ec425970a8277381c9a88de11c0a0714a878ded00aa3134627813a84674c84401902310021fe43fe8ff3100a21ac46c819b003a00dc13a87590c9e12ac2579107285a00fc09f854b03d607a41e580630dc608ca1c5c45707150d6e24b835a878702440cd88ef09ca2444b1e43c18332508a1cdc5830735034631780d08737066c02084bf08b202340e28521251a0f0c37a438bacc2224c7f98c450c4a12e21b4c18109ca48321b0d43320390c360aa945b05d1061e9299238824b115c8e4409ba036420499f40899ea6127c7a3405580aa026c13480891d963a4c0c38f4f0db24b2c09284ca857b50dcb36409b81123d44749809b030f01540c3826901123b2c74981bb057a04247a742bd8112360402a818704d20da46f841878112360404482bd1be23d447498055038a061c7a742bd81123d4402a80cf25b65ac43fd94111e9e3bdc7938181089a3d1a0c3c521030e4dca056c58329050226044830d01220af402a80ad04d239ec01080a9292609040dd8b6b1d52441c4018e9f0b0e12a4417920b0bd6116c3a68e8b127e3a0a186c2bd00aa02b4640862f2762370c18681dc86b71ff443c893321e50c362f0901c857b015404480ad04d218bc0ee82bd25964bac76b42bd8c5e123c24b8493099215fc15e893d1db61a847c942bd9ee61a8476740ad811202b415e8ea1098613f474f42bd815a022401080550c5e3a846e184c303ba147ca7881c5101a203c44388bd1d3e160c2af877f0cfe16fc3658e9b127a3a8ca1284972e363a0a110d1d929d902b604480ad00a9072614788be815b18bc0ee862f028602b40e4893d04423e443408f9a8443008428d9611061907267ba851b1ee502b631781c88113022402a80ad04d2088473d8d65004a02440548241292606ec9448b6b1d523a6c4018e9f2a6e20bc22d8e82844301541348d6506d2370a068d1a924aa09b443c83c1203502b60448055015a3a840688e9e830f160c49b40d18b0607142908937271502b604480551aca53e46e1408980aa02a40448269015a024412080d0824b15fc9d240d184d243443fe880110063fbc40c902301a2365430d8d6a81a3034486888032046200440c87fd1fde09a4317812509aa186c2478ecf03ba13242b0963a824b3dcc7cc953726aa3c2c34d8f9281a343443fe8ff30c5e49547fc848f053e1324058c23d261102b602a808904d202b41b48d951ad613c40dd8ca72d82367a056c269015238141208dd509e2383a044c055015a0224092862f21a2064c3fe8803204602c47c88f7509da49c45cc859d0afe0e6a058c8931fe618bc06884b917323dca044c62f1b2e36540e28583032e14840588088824b53e47038e051bfa12843c440f19eea3f3476740ad80aa010405685c7008218bcac390d11f221ff422992711fe63e6c2ce8ff911ce195c14f858d0f9a4c22056c041030e010431780f1019e4b6cb5887fb218607742678181091e147c2bf8caf1f223c2c0568f3281e3381c3e292d11c0903462bf862f038a0d84058408989da21e445791c308be153202ac0891eaa0224749805501e2034404480370db248ec868848f0ffa3fcc7f78f4f095a50347658f590d32161c77b9149086644b479340f180aa007c0688089006e03c477b86d9024a3d4c11b80630fee1fd44128ff3095a087476541259dee049434c8f58824b162ca0696ef091e05a47a340f1811247a46f840d181123a4c02a80891ea2026e28d8f4e8113034404d808900aa01647d1821d10bd03460448ea50bbe022402a8021006e016405480d11c160c740a8923b032643449eb88010b9654d43fc881910fa13ec7ca8c911616035403180f52386163c168821f06b61b8499540d18136022402a8059063a05440688f1101e24b8c7ca40f1891e4f5c264940d0cee15fc7d584fb1f2a32445878437032e1e94ab540d1909a3de49708f9481370224752808900aa3e7428d8f948113022409280550136370c0688ea30916529474140d180b202a406880d51d0654d474d8699092605a475440d19b8602a435e849320563a6a04dc09b1d46122ca128e828137026c15e8e9a813718ec8af821d070639ec04d8e9e813b22d4232408980aa02240788125006e1c6401b923b03264344247880320463e4ca0684ed25de3e9a044c0f100aa01640a8808909da13ec04e849725c502767048143032e20545728a6d1db6027406881ab15ea3c3c1388f36811303c402a8f932052125c440808924f903c6092805500b202a4110809101e21a0c9b9927109aa200c2ce848f204650341c585cb2afe54d493b861906fa1c8c35c82ad855a03521c5c1a109da4bbc7be40f18152124c07884d50d7a3c2a110c38b0bbe04942a780550d06088415e84ed00b23c0c0a192e3032e123c36b940d1ffd1a0e02a81250bbe1a0c15e8f728d07153c110c66104410e2e092805507165094168817700b2313c971848f055a212a1c5c12500aa177c2a786611c0a21347b98221892612fc010814324fa4c743fb87f5037e21ec7f9888308ce11947fc93850d96167c1104125824a3a840928055004200dc261838b0d06044c75594a509163a12341c6831d06122c751438b824a015474f85210986160ca7881c5101e18ec11488bd127a157c74d877f09265c2a092c055024a)))) (q (q (ReplayFast.packedGroup 6 0x132423f858d027606d49939435253504ee31796cb218e012c2a1929b0a6634cc12a876b010a078432b410d8156014cb1d8505094203447ce92f51f29034602a813b00a6034408681590152382c704826904821a6c707410d80a604ec02a8177021a00bc1058f11197e18bc6d88360821b014c068813b030e01540548e0b1aaa3784704862f04d2090401088431baa383c08685270312161c1479358830f02ac250963b123a382c0aac92f099104ee068805300aa04ec0aa818705ee18bc93994df06d600dc161839b046e125c335840287373e6c76d83731e6d0b0e0108f9305863e421b5cd971ad635f41b98d9485ef366c7ce8fa300420b0e11b84970771061e6aa8e071c120084421971a82ab02ac250891d1c16381c264857f1c0a20ac23f8dec8277014c05580550276061c6f08f111aea3c3493994df038a00dca7884c325363af4a18810d1016203c28f818902aa160c882882f28be15220c3c0ab00a604ec0688055005e382c6aa8e071c120084a788843101621ec0c3413b923a54dc6f040d180a602ac02a80a926aa172c24f80d12a6a0b0c16880d502765bbca06942b0afe57bc3428f951dba3eac14f88e08587127cabf85cb02ee103c7888169a85657ba068c0ab093e479c28293550f9e137494d8d9b1f3a5d5c7ca405381a2024405580a905860b44029830502d2035488786991f4e122c6cf41698156014c250940d01560b0c02c846b0d2e1a64b04405381a2009416194190ffa3fcc1688091015602a431d805305fe05a4a788d9929d2123c17b42ff81560154146c02b0519014e9aa949f0b96127cb0693b101aa014c243867f211e1344b6587d123421882161c0d1004a02440558055015205dc17f9351197e3c2c0cd931f100221f41828f0f250240a434a848f1aea3c54025963b071a144c87582c2860b4d5436842ff81a24d44786838b1e150bde6ca94e11b2d069e24f957f081d034602a815901a105a63ba8d968277069c24f96ef0e36479c2b4932281a304ec06882d1015602a46aa80d5091654d4704413b81a202ac02a802b094224740788dd5037638144588e0f281a0a32078c0ab24ce0152068c05526a205646f040b18b161f64a0640af811a130cbaa8124815702a409d809101e202bc05580b11e8e3de47678025048206ec0c28b6b1efa200c4178f730a4e161c22d880924163c0c4a08f3081630bdc01292891dba18bc068848f0992525496687fd1fe63fe414f80b0815702bc078813b02d23d1c76781bb16d61ff44018ff31fde408c7b996452c7a3df400287e1015505a6a4a816905ef3d3c04f8eca82d3190401292cd25164a243fe8edb1fe63fe414f81691d7a1a641c68ee082d302a435e9533092635aa057c0f1027601541348531015e3d547bc8f95004a12fc020819b27164a1c40287fd037221ac7f9954f2b8a3fe41c18f39053e05a4788845d071a3eaa0b4cf791eaa02a4b8986bd1f4654cc9eb40af80aa03c429880e504d204ec0578f471a023dcc67e938b100a200c435882f2c723cc413a85071efa162c3c891fb0af204dc28c81d10d6e1b0c3bd91230fbe0de4aa584490e4a39241ea40af827601540788531015e3d3c9b68f270eb209d4793813b00aa3d3c0cd80f10a62039413482f728f606e440288032a9e21ac41783830a0e0f1c7ac842906d502be02a853101ca4db405782732b060bdc23688050ffa06e414f886b2a9e43d41c1818102d21a6406d854f093a18ec1d941699e660f9c1c68f98815f0154298802526da010425f82692862066413a886f250e20143fe8803037221ac7f988832046553c0578383078205a43ac83c703d633642a6841f08c64e420b4c0a91e163e64b6086bc81e305a409d80a905fe523407892f910161ffca4a92cd07350bfe0b4813b08be0e6c01282ff0c5e03449d881dd091e124428f85350a6613242bf842307160b5468983051f35108e7c88d0f2c263b54136887087373d547a8839b1e9d0bfe02084bf1f3a044c7ca4169815205a4a46813b05fe03c60788f4685ff4be440587ff0452147c2118ecb2b060bfa211d2f9101620949448185290d0bfe9a88ebc82d30154054813b02d209cc22f82f7038a3d447c8938b08da066c31d88050ffa0a7c43596f51b2e00ac21182fe88bf3d1c7ba838b1ee50bde37a92f90336202c92f8f4e82d304ec32081692862066413a80970ffa200c7f9902305ee0714a10844da5f23dca17bc0a91ea23dd478697130d7a3e6ca99961a82d31d6c02a413b8276117c1058055005e11340b480a9035a247c11484ab01360bdc7bc409b8c764e0414493b101350bde76e8f3906d606ec17b8faa89573e546878d110512026e97d809a88bf11340b4813b011a02a46f88dfd1c16375422b84bf048206ecac48e0f1016203c4178e050a4e062417b858708b637b467d82931bc1113610e813a82d301540ac8dfd02764d446f08e05089a37540dd88b11c1e5b040b4444d9bfa010425f80550a6218ec9b68ded04e210bc3ac819d089a06e4aa78383078e219c7f980af053e449434c8e0e889b010425f92f905ee203470788870b161e448fd91cf0cfd0bde17b92f8827710cc09d93511c0e37f46f08e0b0986071431792f9101e20bc45e8e050a42160ca20855f1bda1dfcb85848f0d8d04ee09d843382b2015209dc08d1be2381c6fe84c3038a) (q (ReplayFast.packedGroup 6 0x27c02e8121028a3dcc9448ed6828b008c98f876d0ffa2d1c76741219f2e1db476f405d824200bc02e8f7b0082561c42d8f9e80bb027c0a2805d1ee5051604f82a50002008c98f87fd1fe63fe47a3409f824200bc0118f131e063c2c04f84c50082044c42d8f0c8243000416b4087866e3dea02ec2a507d9002e24b927c80030004054805d0d7a123c090964d008212fc86887fd1106014c077800b008e09346ca8d9d24e20514398400b80020484054805d2e2643443fe8ff31ff20a7c01192892c9a03bc0058da11dc6034cacb818c80170004054805d0d7a123c090971321a21ff47f992f9038606e47fc829f110612fc02083b72b0e064c324803f00464a24b26880100a6115c0778091011a13b4938859d010e36a46d68daf1ada167c153800b01ae0ed20a2d2710b3a13b486887fd1fe64be40e18883097e01041db95870326192401f8ff91002115c011808d054e0a8406e850b115a21740a291b100e1017602e8f0b21a21ff47f98121110612fc02083b72b0e064c324802325125934000805d1002024493884d508a6123c788859d09da014c22b80ef0b3e0a8c6ba802d04a60faa151d2f9038606e47fc829f097e00fc02080ef011a3c7c7918ebf054e558400581b7118d048602e8f0300a63dec00080a90d7a123c7b984ed24e2167404390d110022064a8d887d0ff2201c0c98023024200dc0a180630f1601c2090c4571b22308c205810187aa167c2d185230a4a596a043c0d32a0e092c9ed8087062e3f8a000c10100ba43443fe888305460104b26953900023c2c0548121091e54946ca4001a4e216740008c8709aa123ca068f150b0e24d4ba34001a4e216742768c8700010a8e151805d1ee649c43b6859d0782321c78343c1990e216c75d42a3a1a2200c81187fd1fe60714908844c8203434440190230ffa3fcc0298101038a4844495410180ba014c07781011e42590441b41018c6a014c01183c10fba4a2476f405d80a6040402e83c3053e47047d442a18fd6164c005405d87860a8c15080530202348c8688803105e20043fe88831fe6201443584570326008c048808d04e60f1425f80411daa4a2c01f840f241a167c2d183b70016037402e847d0a16229445688a711362174461862b028a10d440981fd0a4a1a642c4405d8c820a8c150829f1a46023443b83e711a2235c409889b10ba1cbc39b8525086a0f1c02e95611e890ede38083b6881f13b402981011f2d0f9e314862b23a50f56232920d0b42126a1e2c05302023dea1e1c10121a21ff47f980531ff23dea1e0c6350fba3b4c3b68f80820343443fe8ff3202e001439d8fe91fce475c1688101066f1a347bc410180a6064c05480ef23820a0c27a81011da218d4a1b87dd0da600b46c741ffa59a1ff47f991e52b2d002e40c800b01fa07fc0a283368773131496390a88767160c29081c50ec219cc98743998d660e6216bc02f05ae3d521cdc02f1e223af477b8f0b0e1a3c4a087c10f1e150e2e1c58ef71e1647d4787438ba3ae3e5c7ab85811f490dae3448f5486b700bc6ce4305aa7212441e24101a59a200440c802309da49c441f810085ff2284aa142f78dfa471a161c0a911450a4e0d28c6c8483147c5c98d02841709bc5de41e187b646040d841c98b3a04ea0c3c66705cd05a621b842f0eb904ee019878d009a14fa087cf0d021e3af2056c4c3038a02b4a78409f9e163c0c04f8ebc816335d478686d51e15000678580011e19000e293819b0b0e1d4cab2920b115e000c7f7963c8157050c21b914880ab0e0c0f583c6805f00bc02980ab015204ec1348ecb03760154048818504823d647a785270a12161c416845b10123bdc79395370526360499f801d1725015602980ab005e04ec02a8df129be4a6c105809a805f014c7aa80ab027600bc6f881691b0200740c38ecb030a06ec04991070ffa200c2548ff320464e8c14f8f4f2aca02c47ac418780a63d5409d802f1be205a46c08ce719ca338c055805501de02a47a781551ea608ccb1c8f2682d3014c05595371dee4d5434b8f52805f04ec0298f5500aa02a40178ef71e9e087476581bb11623d640d6893a8277014c7a884331be20bfc6c086d51e9d043693f80f18b3a223a068d29b0a6614d4072862f276200cc2cd94331a66195c3788c3c80a702ac05480d101220434078805304d2090409d862f2e9e09a4a4a8091015205a406a84cd099e2484247927f0b3a181c53a8a890be23b6a0b4d495259a200c4178025012205a40e48187092e49fc959859d045e181c20941879ad6061c6cf41c99db63e9c0c3c5270376161c90588090e9a24fc05241699b2a3e4c24b89308277172c0b4405381a203c4012809100a602ac0548d1f1a42366c7ca931f10021fe40aa8fa3092e04ea0aac40f060903c608680ab094258ec0aa80530156128408680d1004a3e54a9b819b263e3c44401882f01e23b740dd845b281a3eaa09dc0250152366c7d186bd275e08dc788410d80a60344086813b004a02ac02a80a9030e00dc0e4948d292a441c96684c30ffa200476c8f911fe63fbc3fc93a3053e43b47cd849700ca04f41e141c9815618bc9d8929b127a07847cd8f91092e066c68992b3039208dc78641e1a9e20e2c7f9835b1f25061e6cb838b1b2904ee6cd8f9d0daa3e52086c0d1012202ac02a802b094258eca2685d1021a) (ReplayFast.packedGroup 6 0x12400580d3008e0b445ca8ce7055d01260008e93008f0094262804725122dac3fe8ff31fde3d0c0248f7280ef009441c4047801654cc02380770082021494680870ffa220ca9c8edb10b63e6a043c0770082011c0428ff9053e002c06993cd04da092c1804085901620343ff8887259a54e40cc83ae808f011c00582d1172a04a2023c00b00ee198400080a91cf60214b8980471d450216000800b190e50dc2ce95331d1611c475140778092002c68082d1172a000474d805d81a60aba024d537001701dc02e800b1d7a02c47e68f0c8017012442d805d1e1a01dc029805d1e2600940058f0a80bb0214015804900ee014c0548087021e3b7c072805c821f01dc029808701623f347cf40b180ee014c042810f0091021e03b80850092014c054818d00ee1cec015804900a602a402e950501ca3b6cb508ece810b012403b8053058501b608a836902350126058807700a600040248f131f5202140129419100221f43fe8ff3100a21ac029806d1ef64be4aa181b91f4a094cabe8f3b25123b540cc8edf1f3e553c0ec8f9680db3fbc0258901071e035c76f963d1f2d01260588077010e3c44024804b071e0e6a024c0771e060bfc78784a5197e2e54015802500a6094cabe928907f650c475e93cd1daa0e3c16988051e1a012478588d92dfa1a2c090824706aa3c542ce806d05521c74a538380810f014c3468113010e01042798fe70e862034443957d2a72094c7d141138d1a1cec9338edc816300040588ea50d1a3a0a03bc09f1dee01dc0538f5100023a4c330810f81520406325889c80ef01dc77b40b1805e3a9a03bc077013f00bc7ab408584e61d0c7528d21122a3ea203bc1c500023fa44058077010a09cc7528f950162142476e40859fd2202c3ff947b0d1a3e5203bc69107c501768e0914f0032089c16740558a424e1a011c0551b0201540118d971b2a009400540558046015400e8037098a3d440898f4e80ab007401b8023098a000402a8ea102263a7a02ac01d006e008c02a809f021e021400e8037098a19840548c0d054a0174482826f0c6a040403b8f328203007405493fd0c963b1204fc05500461314330809f23ae0a94405880d120a1ffc43d87f9259a0604137826d01ca00dc0548aff016218d4a1b8cd500661be42dd85b30b6e44ac465960e81631d6c3a1409f80aa02c2042c0851e19015601180550202027c7c88d1505a205dc31a8c870e921674376819b24fe125cb0d8f9b0b5e232a04fc4c5013d040602a8023098a027c08081450332548c7994145803a00dc262811282034b343fe8ff32492494204fc0a9291a5254883405d803a3e549fe8edc80ab008c02a80a90d7a125c262805d0daa06647c996031e65015605486bd08ae13140468f911f3a189cb5d932103363b6440287fd1006441c072952311b221ac409902303723cd428f812104ea1d640bf846300aa1532042c0011d42007401b84c50cc202a41688c0d054a3e74482863504de3cd403bd3d309ea55f2011c35b005e3e7c261801d006e027a005d31f028a1ff2000c1930002130c0e29107000200bc03b8d9d21a21ff40a28d94800300bc0c98077000211ac0058d81184a30a46ce845721a22004403887d010a366c2058d95004613b40809270810b01dc00580851aea3604643859d24e23652042c02f00ee002c6c08d971b3a000439d868d1ad61d7c6cd400b805e021400590d11fea0e2a005c085005e07440058f5306d63d5a005d0d10ffa3fcc01780371fde12b440087f901de13ec0a1807702a2064c048800b1f263e9476d84ed098a07fc0db8ae483a300dc14781d12476123c24b84c91f2615fc22a41d1805e3d5c90283b8810b0214000849f0152024403b953501aa5bbc2bf957f10e63d4441e8f90810b050c04282d70152024403b80d501de054401784fb14da13b4b66832f033f1a347cb40858002127c264802f028600dc01190d110021fe4031822f1006408c41787fd1fe6064c2bf808504da067c0fe86692151067e25484c51eae05747cb40858afe050c0c99595100620bc0fe802f0326565440190230002127c0428f9f1eae3ea4a068fad10a63e5a042c429032656543fe8ff3098a42a414f8143006e008c40087f90f0e018a03bc0010096150c250963b01de00b403b808509464d5409791e31eae054c7cb833b06fe49c42ce82f4810b00bc000944d094200b402580ef033e1664b2e8fd5067a0a5c042419f800258ec250802d0096006426f80ef0272067c2da40778cc2064c01680012a6e012c2a1944d094258ec01180ef012202a448091e302725a3c26f82a3219e43444008819066e01dc0428fd5024e16640e8839726ea1d5203bc0ef027a01dc9fd921d25710cde01691e3120203bc25185c904a604f447292b90732556a151c91900010a8627691c321ca03d20c6c711289905164498ff3098a0eca090c62704ea404a04fcf9702263e7a02ec1c5220d0006000802f1eae027c02e80010242008c9448041097e064c07780911d963d3c98f8113250e1ff47a881b91fe63fe414f9597036e43d43e5800f200e491c1b58f52824300046c08023013e4a2402084bf00ba00040c980ef0122050c96a8ecb19ce3d4c7a78151263e044c88387fd1ea206e47f985311ff20a7cacb8873036e3d5487a88bb0266162c2bb409f80023d1a02ec02f0046))) (q (ReplayFast.packedGroup 6 0x102001c041222e5c940298041284a023427d80ad288e05440018f131e225b3474194311aea1ba426280770eb24b8c7868b0d091e50343bc40038082511c0a8828109f6014c0018ea71e763ea46ce84ed04e2557a001c041288e054427d8053284a02a4152868d08423ce47528d9b063a10bc00181a315fa3e8c20b8048815b014c0208031284a02a44844049850200c41679745067a43fc8ed82128083010401780011c16383431380491c0e02b40578d54815b00046f88001015a382425280491c0e01040178e0d1c16189c6278c4d08ae1a946228de1115e034c12b9421242237b413c8dc2815f02bc6f84049800237c400081451c1e00040758dc30082382c626804910f206346f0812902da35548148e08831b0004020802f1c1a1a34705416d806600046278041005e38347058c4d025209346aa91b90042167400380231baa021c6fe40498b160124272800101d6370c22b8041005e38342628e0b0c4e313404688130a4e3754aac868d1bc204a40b68d54828b0004020802f1c1a1a2c70541138a4e4b4cb224049800201040178e0d1c1601243458e0e809300040758dc3009206740c48ded2c723752024c1130b1600040758dc308ae01040178e0d098a382c3138c4f189a02340a28ded0eb212c42938dd500923554010816d10f21a242328e09010e212a024c001189e01220b6c8831fe600040758dc301ca00cc22b8041005e38342628e0b0c4e00dc869939b037214143aa90f5270a05b46fe8481099105160008041005e38347059523000e3752089c001008200bc70683591c1503ae00080ad1c1201040178e0d1c161a343458de11c1e162c3858d552d824b8a056c001008200bc70686891c1501564198dfc808300bc00080551c0e01047048c4f112d010600080ad1bc203ac0208d5510da37c2020c0011be2000402a8e07015a03ac05481131bfa010418281011b85044e05680a90319015605680eb022600040828e0f038a03ac26280ad0002015446088111fd23782089c0011bc21d3c6f641058c6a0bca075c0011c1902b60568001005e3832074c59d2132041427280ea815b1d24056876f04fa05243a48c8704fa59c40008c4f127102b60008e0f189e02b470388730d1e3822056c0011c1e153c29087810b1a02b46aa868f0e16382203bc52108ae189c03b40a5891e489a004c1170232038cafd4007814a001c2628009014b149c31384c505d2102c00288292c7901de9699382808f3fb4979400980124a8201fc457031206ec18640238926119a005d4df0536411493a80310c6a447c9e3884107ae0bc487f4003828613b457b40018006000401f800b0046011c65288c9190e32842f04047807e000400588cd0045000e023803f000201dc00e8003098a5a4c3b287fc808f01dc01b8003098a011c7a74001807e002c01180030cc2000405486350fba02940808e7a814b01dc01f800b0046000c330800101521a8c0dd880b0a12040474f4077807e002c01180030cc200040548d650202002c01f802300061314464863504fa14c49bf82651ad60e0c14f9478808f061403b403f8006002c0748047007e36547ca8c8d1e1500fe001800b007e366c4698f10807f000c15c80030c4e066c262800b0046023422b8025271620143fe880110d63fcc40987f910fa00fc28f80a5006e441c8eb90a9285a40a40e181b9197a0e6c153954f2b8a0e0ca1883fb0eb2044a052c00300161a346ba404781d2002c00184c5004605146cd8d951b02189cb5d8d6b2c72029402386890b3a57dc6cc414585a203a40058023015205147a786bd16a6585c7c981bf03325254b1c9430837f000c6888d0f006e131403b80871dad051601b80e900061314054932103361ff48838883037606fc0e181450df633941db8ca318262d4c67f80871a35070e3248ce0837f000c262819b220e06ec00580a91a42347c76e8f550d7a2d4c9eb80871f45051600184c526421ff47f990a9053e066c88381bb05a203a405481452862548c7658b532c060eea0a2c003098a4c843fe8ff321520a9c14f819b220e070c0df88010ff22014435801d006e00043ac827504661e4c089c3c7085a079c42a8063106a0b62074c00b000613140118001012235947498c81190a3a7c7528037003a115c0cd86270d1a4a1c1748e83037239ec29881ff014a06dc3aa804702f20e5c2ce800f01d221d2001c02f0005043e99080b1a0ea116a043c24d1155000e0588f7b00023a9c043800b00460244054810f01aa044c7d2849f099250342bf8fad1f2e4c840cd8803204605147d4800325de45a476f84a90a3e441c7ab81b90d7a57142318cd90149051600580230152024408780d502263e946948872822702a4048800b021e03540008ea7010e044c7ab8033051e3e5c24b819b1151044e05480910016043c06a808716a6027a087c0b11ef6043c78995351f4a021c0058023015213342678f97091e162c7ab819b0d7a49fc959859d045e0a3c2e98410821f02c47bd810f2a6a3e92087c09f010e08dc24b92b303363e5a058c09f010e007494484930016008c25f84591a4602347cb8edf2716066c3ee880724fe23bc90092b30c4a226427384eb08e9021e0058d9c810b0914644404985a22e5413b93ad0561011e13a8feb0241002e00582d1172a0004023802f01a63a9c69482ae808f) (q (ReplayFast.packedGroup 6 0x127cb4585c916ce4f9426e85170702181408282ab07410e062d6871686e70af46aa40db9b2a366c06d8d7c86cb0a046cd40db8346036c6ba82bd1aaa09c60968d8081b70e7413880db03b90af688a81a284e31a3431d8d9c81b712dc15e956d057a12dc6be82811b3609c40d180bf018a09ac6aa83831ace51ec43480da857b0a046cd81a305921a346ce42818c6a0af4143828104c90af66158c272cd90a066c080031aaa04146cf82bd1ad6068c1598d750c6a0774140852d0d3e365a140c1a305920a1c1598d750c6a30ac613864305010af66158c2705790a06168828083930d9411b81c886cb0a3c06286911c190726147819b264220043fc869b0d2234946948fad281a123c03483690faa072493f435d894e4dc49de80bb2d3e02f479f8cb706ba18d4a93889505060b049e38db10aca15c4b3f81050ba64adca19831f06ca54ec24285d5027629ec5448eb72196170c5e48b3286d3177c02c84a706d60da477b436bae9a032c1a2836286d31a447ab42d9898e0b621b1c051120e15a42b2848d2cba57aa147c101051e068ca9b827c851f07fc0058277004a04040058277034609f4250940d00ee161ca9388fb0a3e17ac1094101801609dc0ff8497051e0b4426a810104890a3e0ff817700d607fc24b800b04ee0a3c26a8244851f07fc24b800b04ee0074147846711020d864039320851f0a3c0ff84970b3a196413e800b04ee066c0c388ef09ca4ac49f7832b24b90d6e13482b885d31eec1aa42d78042124c633847b234645642328467043e5c42157cae70f7a2bb2154c6e50ee50a960a18ea885474b348c6918e85430b2431d913b200609aa14ec5d90d090a6e25b867b009215f214bc051120e2d9cb4f81371de90a2616495790d510a066cc8d9d0d2235d213cc6c91b2909860ea8cc284af073c8c087dd04c202fa125c0c528d101be3cc81d500dd091e06284cc844f51ec81294ec83fb46349c541c5ad660ff480d41c3828645220c6c5212b51060e24984d482931094039409ba66e1e7c037c425017d00c60238da48007000c005d425001618bc0ee80310a6614d40374031a4ea00c404d80ef036500c6005829d2036167499f874d0c5e5ad40ee851f276253e404d927500625094a14840511b606042f0814903fa12d413c41498286052425a829705d207120a4c1c30552095c0c182ae8137026c0a4809e8137002c1ae862f03ba026ca6f824480df18bc9d8806f06c1002e0058232829307fc0a4818d05460a2493994df267e083444a418d8016089a0a4c00b031a091ca6f8148831b153c140824b048a537c31793b129f20634b364281833a062414082d724e60a6a140c62f03ba4ec414e94df2d6a4cfc80d82a505421b1437685951a65092e01085830c5e0774290854f02920a74a6f96b526b2124c24b82810a22092a0a4c289048a49cc0a4400ba84a002a1acc4970375002e1448661001649cc884803110810cde249830480170d8c330800a86531a34a12806a861b46ec8144305807a100a101c62f267e080c32b43018d6e562a17fd211013d0bd69ef8157252653ea179c04104ee07fc938824485e35b14639414f85660d148df814f0f2e02fa177c0270a4e4b344769397100207a449342e98b064b9c0de86ea85b315a4244400180020ca216bc00105dd047e000811e85a70004b6e42cf80023192161c00118c50ae60008e3c856300046b042af800238fa154c0011c890a9e0008d58854b000463042a3800238c2150c0011c510a6e0008e2a852f000471d4281800238b213ec0011ca909e60008d5e84ef00046dc4257800239ba125c0011c65091e0008e34848b0004717423380023992113c0011cd9084e0008e4683ff000472541fd8002356a0ecc0011c8107460008e56838b000472741c3800239a20dfc0011cb106ee0008e60834700046ae418d8002305a0c3c00118d505b60008c68828b2fac5ee846317c104a635b83cd065603b2075c60f036102be0c38671102502b62db813a8153004c0068114814f073cb5c9646803f139c27587f2800f007c003409f8002397a046c0011cc501de0008e6680d700047214047808e3c2c00083b0808f3654020869124863e4a020c0011cb900fe06284ce806f0944aa8402f8e3a188a001c0c5208900060018001108a00dc0178003033d00de0008037005e000c7cb8003208a033c6ca94251e16227c7c9886d1e9d00de0018f948003000c0008e04800f050c07e400380825094001806b008e001c7658ebd1ad621b43468edb1b463b72003c047098a0104a12806b000e3bdc6ba8037007d001e0238041000e06ec0c48527098a4bcc405882502c2001403b803f1ea901de02381bb25e6202c41296f12891011e0208047035a00bc001942501523c4c76f8f3b06e63e7c080802f0082509478980031dbe011c0d68f3b00d6367401b809f1f52122c3538fa50afe00fc26484bf2be901aea238040808f000c0208047019e17bc3fd404780060104018942500ee011c7658e7b1d7a35ac01081970286475c01b880b101a01ac43d87f909fe0a82023c077008250940dd808d000a00dcb1e80471ae9023603b8007098a599c75280ad1d2501de0178003013e3a9c6ce881f1dbd0126297874103b9000e0208031284a02a4001804905024424017809f1dee210405340539d46050c6cc4049ae4a) (ReplayFast.packedGroup 6 0x6ec13e802700d618bc49e929a80d709f402581bb2dde01ac043944d0b92009c24f940d2c765b2c000802b2afe18d4a9384dd04aa18241c0406b804e163447a8086809701ac11981ff0082009c31793b10bbe002c13b800100f2123c1ac82d3099205b4018859b0afe066c02590eb259a200c811808d0e9a195c32d82030b760a644658725036a2caa046c027001609dc0cd94ed1d8e0d6c04f4079804e002c13b80410c5e4ec4000816d00ef066c086406b808209f433080270c820004080828f0519009e013804080bb128401840278002009c13b808d065205641194027804e023402e806b2a6e09f46a681fe80d7009c9a8807880bb05b401381bb00d609f402e8031163607fa02ec02702da061c02e800080d700040d3882100f1009e0ff806b004e09cc0464027811a1a640cd92cd1006408c400887d100a21ac42380cf012205b40c38077004e084c3ac842f28421a341e58281013e08cc18b8155071a09f414f82e7045e034c473803081a7009400095df0045009e0c3816d019e0004069807900661c84193957701c60a5401340d398de0002067c06b011a1a5c0dd409d85da042c3e981ef03e22bba013c59d00d900060208245024a00c40d0848f0002033c08f80d303fe13b4913802710f221fc7f7877d2046186c15c809d221e01da04ec09d011a09a4347823283431334067c1250062033c13b811f01a600040ff824505e6114c27685a105de023415c8269051d047e08f81ba824b047c0dd82450d0207fa069c1810336034a08fc1a1094a0004a0681a1024a047c046412584a600b425285b71aae3b2208fc11f00ee0684252940d0001047e0d080590d32049408f81d8824b068c13b82450342049427692c4834754c40d0c24500620684264848f25d607fa0d0c0010afe0684005824504f202343a981a32d5e123c9c481fe83471a6403541a18002054412284fb03fe13b413b80870062050cb26816d030e1354536827d091e0ab2092c1810342034e3fd82768003049402080d303fe091404f84ed26a201acb8f8277034654c4000803083470b4c97841258082034c0ff8245013e0494b8f91e904ed04960358041013e09140ff82ff0b06065cb8f88af117209dc7f7883128224b9c01882b9288a0492069c041013e068c12281ff00f2034c290827104ee093411984c10be6068404582f684e3002c12641a3813e068c122824d83fe08cc04684ed065209dc0d082a68347228c03c40018082091400088232a120ae413b800b011a1b04092d117042503ee00e8292810f010403cc27100d600c40d18277020201e40ff835901f501e609282b1013e09c401881a304ee007498f88032046201446c819b02021904119824d03fe05dcac080fb091e5694145839d0eb204842ce80790a96149c03b827d057200bc17a8087036e13ec0008ae4851700c408081a304ee093413882bd0b3a01e4a18828b2bd2084418b8245000201c215ec2712862093401881a304ee066c1388125020219040bb958101f649c49068281091e1394ad2807704fa09142228767256216c4af442b184661a2c0804281813e09e62c5807684e30404346823284130504a374125846604040d18277006204940ff41bf91161262092c4c10c4e022c1b08124820302340808233037e06ec082868f00ed04060df81bb011a040401881a304ee0a0cb3e8209058659b2104c2830c6a59f400e81a52cda14841678497080d07462bf84c8837f227c0464101813e02340808187112d04060d18277046600c410481010376536444287ff264104060e88101037d082623580310376040404f41a384660ca4005808c82f7125c00e931f0336179a018c0310345036e07280bb017e535c006804d06261074b3283f880630af46aa80db2af20ac40188d8106ca05ec1048d971b3a359427682a682f7036c6c09579006209e4aac8271050209fc019946d064e213c08d8c2b02f50a061048625071e35aa138c0db2aee1674019832704fe55e440e957d056200c46c08365041209c4140920707424f4c2cb85bd0d6e145c658808b2c1e32cc89b887904e60dca1d0c2711b0209e410482c12092046c00990c7091a583c93f4373841209c46bb8d79031a35ca06dc28101b509e613c8d9d0502366c34683ae8563066c01842a78a421304313808b08ae009409295ad0962201c43c80990c9a11a213cc373054e139413c82091b2d0a9e140826d054e43f415842a784da09c413990fd054d082615e8d5504e20d9410482731ae908260d183b11b02123caf983b71ad60e841d88d81091e0ebc9da84e506ca560c3f7859d0ffa127c0458281057a36542938c270766036c6158d8d2b52162c19380331b3a1e441dc860f023a082481e935d04220fcc3ef42098f2247ecb84857b0c16452c10443b9a166004c07180e70266559c5fc91a102521b321dbc281287a036a1dac17f002643ba1d8c2711aea0d94a0683b08743068c1d0957107670ebc1b283b18d32367a1d7c2711ae90e866ce8d990d120d921cdc0cb221e0d1415f84cf017e18e42b58fd684e30a046cd82bd1aaa09c40d14113811e044a1ccc63303b90aae3ab826f05550e5e22781b516d10aae2c3819b1216152206ac2690c5e443c2c5940d0f220e4c06a84b3016e0a443b7857b1b6206d42b6851927c20aac176438fad76365c2608d9c8717))))) (q (q (q (ReplayFast.packedGroup 6 0x53ca128e04829f0004a1281a7011e153c06580770566053c80480bf1c1a0134ab181db2a1a37b20d3d42500ee37520d1c63705390156293808f00aa00c20d0d1470b325cfc0ee4199867e4aba0c4c0010a62073c97283b520a505660ac8c070f56300a0acc7a50f6e3012093c5ab0b4903ee00e82f081a700f423d408d8002466c95440859e82066470940778002023403b843b000201dc04680cb024e02140a3834505a22e5c69084471f2a031c018801d264220043fc82b3237e0c0c7bc822f201d021600080cb028e049c1a282d1172e023403b8d21088e034c86a8fa280ef00041688b97024e01dc065814701a60d14063803101860accb16943101f605640c48275177a200c81194211a2202147c9418985a22e5c7048c4f010905661688b971a2a02147cd41559bfa3dd400e83a281f7000416880cb2c5a50c415991bf0186049c03b8147068a031c01884cf0afe05540ac8dfd1eea148407d41598002031c01880cb068a051c09380c3056646fc168962d28620554267857f172e034c0ac8c4f088e08fc1814159833a125413a8c3b0bea33620aac00105a22e5c06380311a223dcc7028447092a09d48f68c3a828f000402681cb0175049e0008077019603d62c684ce81bf314406f8c4881ab14d41cc40d38002032c15d81cd017d02369098000811318549964015802a02248218dc2811300540448ea3011a1332044c001002a022474180d31d4a443c66b8ea90d1e3a9a069c00101123a0c0638031294a3a4a044c015221e1a6c75440158002005424780c51b8603240188e9f26421ff444180d3093e3a6c044821d01aa021a044c001019200c400a80d3018a370c74f9321093e3a6c3fe808b1cf602242938ea52b520a247534015a81a0004062801501963a0c754869901123a9206ad64b1d4d02360008127009e3cfc25280311d2600840a8849f1d3632046428c8318fe123c06a86170c16184474f808d0cc2087408f827b1b86042c5318093150a23bc53b8a87028e050440186df09ce087c0a588c52046235c230885d1d520ffc8ad40d5894a00c4749802102a2127c74d85df091e153c046821d023e09ec6e1810b14c62a24049927f11de051c0a087fd1002220c3fc80d52345023674f8ea7097a023473d811f04f6023c2938dc301260eb43fe408d81ea0232093c001277a39ec05d81b9017a3cfc25280311d26054424f8e9b0bbe3204642848f0a9e3a7c08f85270312370c08590e914c649fc4778509045e0d9c0a0888501aa2a24159917d1d060de461940d58dbe00f438a908d11e611ec6338daa81a7000474f811f1b86066c6408c85091e3a8c06980310192011479f969f024a3a4c093874b24fe29dc0a985f906fe2a22069c0011d463a7c08f8dc30336123c02c8e9326e2129c940846b1d4a034c74180d503920d7206ad2410001034e00080cb21ce0daa044c001019200c4065811f04f6055406980d502b202247028f0b1f2e1a447c9849f1e9e59347b940898002123c064803125d637c4000848f25d64c4c1b4808882b3000406480310196047c74f8dc31d06007498f88010ff20564751918b03910566642889681a7000426380c902a200c4065827b0362034c74f8dc31cf63a0c754801d0a4e10dc2c3920b072e1d3434d817d1d45034e00084c7091e032401880cb02862b9c06992eb0b0e3d62069cae7091e38147cc8f0b01a60abc3e18ae1296e2baa0aac0010192054401880cb023e09ec0d8940d09f605540ac814308125b34571815d1e9e0a8c2318f930b6e2ba20aec4fb006205747ac858701550556000940d019200c4065811f04f606c474f8dc31d260554000859d004a4c7c401882f10021fe427d8e7b1d063aa429384370b0e116c1558b650e8a06e474585d508c60a6453c962a82ab0004012931f100221f408f827b241a49fc938848f02aa00c401184971d363a8ca1f8ea70342032cb66940d0d263aa20d0c001030f0a5cb82416daae2000208fc001018a44bc08f800082bb13b40acc03102a2050c5724155800200b4a1341258002042c08fc257049606ca086cc4f189a0d52085c08d0361040653482e514c903d600080c504ad034e17182e529ee5652067c001018e032c9484087800214c40ee81cf2ca615f414d858b25ca454a00ad40d0002033c03b821d0a6207749ce8031099215fc05580150f46021c0698f98810f01dc07a401580ee00c42bf80ab09260054b0b80871e0500560008077006215fc05580510912159c00a40f5806202ac0cd93211006408c0438f152d9a1b742a687bf2291021e01893211006408c41788011032066c04380f52b9e4524906854d0a8e3aa4323833281573a4c7a78ef701563d6200ac4fb0062087403b80152d9a021c07a8f970d263e6207ad14909da10dc754401582a200c403b8015010f18d40434015843a01dc58780151f323e5c069c6931e1500560cd93212292200440187b31032408c78a8fad1d5203d40ae854d0d1a0052067c00100ee08749ce80311be238346f08e051b864bac247940d0d26383a04fcaf1161207ac57e408d80024604b219182810f00c436e831d0d320a9203ccf3f0a3101de00081cf0196472a035c43d0885012e14b84d0808344540004027a7ea2d32005d1990003009c44f804b03fe06ec2488027001609dc000816d030e01dc020404b8096) (q (ReplayFast.packedGroup 6 0x4e7c00042d3809658a2168d2a900010b3e5db8000859b2e0400042c9809636d2162c04b1e290b0eb2980008583012cb6642bfad52000215ed68700010aeeb45800085735a7c00042b7ac8e000211dc23b00010ace79f800085634ef400042af98ae0002156d62700010a9e95b8000853b2d9c000429b9a0a000214bccb700010a4e8cd80008523205c000428fa06e0002146d0ef00010a2e9a48000851350fc0004287a8ea0002140c04b28f909f6483800084f345ec0004277a306000213ad10b000103060608000816b02d4000404f809e0002026c04d000109c60258f1084d3012c78b426180963c3212dc04b1ded09660258cbe84af012c78e42558096378a126c04b1d0909160258f208483012c741423f80963a1a11cc04b1d7908ce1608000817302e4000422385920002109c04b089107fe025844e83e3012c22841eb80963c620edc2c5000107660258f0483ab012c78141d38096096a064c0c9000101160228000817f02fc00040bb8176000205ec0bd0001073e0e78000839b075400041cb839600020e4c1d3000102ce0598000816f02dc00041c7809637920e1c04b1bd107060258dbc818b0314000405180a200020ddc04b1e2506be0258f0a80f3000403c825882133b847cc81091c1d069e8be80008347012c6f041878096113c17d891a82ef0dfc60a41618002013c11180bc82bb105c20d81a30471055e025833d069211420a7d13b000105260008427029202fa09fca7314de178c538413b86a60d340ed412da32e0002089c30b02861b24750410da2a2000206bd0fd0001033e2a280cf0f721eb43e38bf0819f033c3da87c11821033e5f687a717dd032e00080b728e5031e6278c4d2cd901de02590430062014c6f08cbb197e3c2c9908803204601dcb368f1080ef012c0008ef30d2a50843448f151e1a55c478940539f26010470480771f36014c751971f1ea5014e0258f0f008238247c980531f4609cca3d8803105e1ff47f780771f361b2427285830a4204fc79b955900660c9c6388eda80a701047048f9300a601dc7cd819b0caa089a029c04b00ee014c2c680411c123c3c13781051e6d014e025800100a63e947c980771f36160c2908f0f008238243468fa317d200c432a86aa80a713240258f9300ee3e6c2c18521008238240cd8f0f1a36345c24780530372032c7d380c71f4609cc364947b044e243436d87fd1002200c3a68751112621f441781fb08521f943bf855f0aba12ec09184d30a1a229444d8f530b3e32ca063c04b0002014c0dc8f9300ee3e6c2c180411c12066c787829117d200c400e93210482200c41784e3018d032e025800100a601dc78787a10d323e8c31784cf084e4642029c0011f2601047049143006201dc7cd85210b061aac3a68053009600048a18d1d1a32481c9b182e906ea0df43f481271f4d014e02580011f260104704914300624c844019023105e123c33080771f36160c0cd8f0f019606f476d80d7019e0e54ae78f37027a443402940d78002012c03b8f9b037a3b6c7c980411c12450c018932110021fe407d84e50b06347403490e3234604f402981e7006a3ddc019910d01ca2eac16682eb05f2046a067c04b00ee3e6c0de8edb0382071c68d8d171e1e08d4118885511ba012c7c980771f36160c2908f0f00823824172869d0386452409f8ea3027a443479b40cb8f622e7a03bc00100ee3e9cab8804b1e1e3e94065868d1f45032e03b8fa7020a227203bc04b00023e4c0208e0900ee03240189321100620bc0cd8f0f1a3a346434c95cf1f46014c31a813b0bc20772063c2871e6d01de000804b1e1e01dc7d1910f1f4e3e4c79f80411c12066c68e8d190c6a077428f82ab1e6e178409d87f10b823a8c016815c80ef012c7878699221e3e9a025c0012426000402580cf025a3d3c00080cb00ee46fc7a340778002031c018804b26421ff4067808b00ee3b2c29395a926a23d5a067cf551f2a000402582d102ee024403b80cb068a033c0da8d210226035ca86835481af000406580770096024406794070369033e000810d027a032c06780770096066c1688177018e00c499087fd10063b746908fef2046149c089814f14fe079c0f98161122e1aacab480d7074a139408b94310232003415b414f800201dc76e85271a42031c018804b068a00745db844706aa3eac22085870bd63ce2089c00101960134804410d8002032c025819b018e00c49908a6310025aa43fc815721963ab41bf8a771ef22a240898fa3092e17e493f40cf800201dc025819b0122031c01881df0362033a061cfa11f0656b47c7408f8d0e000202bc1af15062de2025c00101860004025876280ab039c2d8404b8002032c26780570b16000402a8113284a012c16888590196015c1308f3f068a01dc0638031189e37f46ea8df11c0a383c086808f0a4e591401088af116656a443e8e0d08ce0afc87390df0b3a0034a5341138002032c03b849f030d012e00080cb00ee031c247804b1095015600080cb237e000402b80cb221e015c0d3814f0c4e509403b805508b212f40dd8dd91c26044c71041bb80ae069c344814e80ab000402b81a7029e509403b80c71ba6380c02a8dfe834f000406594570735053ea128e0c80af015c00080770a9e032c0a7890700a213dc09b8b67093e515ca128e090d1238320a7d4251bfa) (ReplayFast.packedGroup 6 0x2eb210ac26d04e60bbc12941c7898e5aaa0e0d4e9049105ce0e0825525e2071a076c045019202ec1d8802d01060854180820f04be0064076817303b90b2e02e829c82530b2c3298210822b00cc08c81150e7a1bcc09441d386ee2e720cec1a3018e382c0058394816b073c3aa400b9c0a02d46f6819d018e382c0d1827500160e0c10e83351c0e21ac45b9420816b38146f8825300420e749758dc3016a37f401e81d30fee569c03341d384a637c4702839d25d6370c0108734816b094c1d08df11c0a0e749758dc303a602d21cec3a11c0a02d412980c71c1637c4249839d1bf90e860638e0b1c0a068c1d08e0d04460be405f8ded001606e410e950f1c0d0e8606383a11c15094e0638e0b03460ec41118394810700b40648253071e020a1d8c045019202f21d7d3c70c6a006427081dc818f0ec406383af1c1a068c3e483b38d22014a1d8ce0f03460ebc3498e0c875f075c06343ad808a00ac05d80bd074f020ca3b803087431a340d1439d83460a241cac68d1c19074e24f82bb0512054613f881c80b301640a8408180b2074a018c0810061020e041803080ff01fc018414d829a00c2127c24f006101f603e803084a7094c018438f894a00c2014c029006100ae015803081930324018402d805a00c2022c045006108860cd82208703130433240db8942036a1b5c39d07010d9ea7f8b4083c307840db415d86920572113c19b044d0a8e151812486c7248c12b430d861a0492071c0e501c507560ea867c82ef1c140bb43618a2208a21add18f024906260c4908886b3000c3284353818a443a0e4c1c9241d0d468c58124810301140404083808a020a03fc04500fd099e0ed8266861f0a5c68442ef818a028a11bc23702490936028848c84830a5c66f422b852e340210dc0d7079e09d205ac0c500a60e6434b8e0b018a31346f88c4f019200c431a81dd113e014c3408dc3278e4704019888f0e8e02d43318cc083b30dd40f841a183be0cc413988e90db105ee070805102f60684a4f81ba83430494029417b824a014c070849f09920a7446f80e1093e074414e8505099200240628297172e163413081a30982148499087fd0c6a224cb72836a824b049400480c50346066c0d7417585de0d840c9824c824b002406281a304b6125c940827104b6125c93f859d01c20a5c0288b9706b2096c24b82c111dd036e24f828b04660d8a03bc0e10576127c0294009899e038406d800900ee1632004c00901c21334145827d00a2549c9e385650ade05d40d040db8012038414b8b97020a59b2004c0e12a6a03841ad8008819f2bec58387af160901de03b827d2d5a4f9203bc28b04fa014433c848d0ad2133a004c05900ee07640bd803301c20acc145823300a20ae414b8059172e09fcabb957d21965b8c428800904fe0a5c145823304fa2e5c1538051024a55dcabe881d06020dd4246861f0ae6033c06d8e26819f1f8c06782c483b30384145827d0372014412d81d9043e086c019801906a6431c0d0c1a10919086e10d81ae843f125c029421b84b60904653823883b3038402881e502f7016427d834f02a20b0453640e182f6410c070409b813618fc33740e38026038c18d41d5809201ba0c8c5630ad608ac05f40e183460e840ea838f01c206bc12d815f03aa124c045817b032250c40d292cd11de49fc3fe8801100616743fc90231d5a05041ca82c5221e0984a7688f929c506460ea825b09264c840cd880124fe1fe42ce95d1045e0d420bdc38f073207641d081d501c306bc01e825b0926022c01084572642066c3fe880110061924477927f1106224c3fc902309ce13acae88ead06ce05040c884bb0b0605eca7194ed061e1b2c2c886450e5a1abc10f814b0436224442e87830fd6568c070419184b64c8440087f91d5a5744249819b24fe098411793211006408c402886b0b3a066c1388bd3062e0c9ca1883030eb20f241e5838303e60adc0c8823887430e3c12041d9871e07641204221a642200c81187fd011605ec11094e283b307540ec8259172e02b20ecc1af03b20e6402c825b00a6129c0bd8305a81a09820ecc25b07320e8411783a703b2124c5a6830504da1674a7943a78742096c1178399264220043fc95d103a90e9699081ae874718d4acc43a1858a096c1cc815f03aa06bc249932103362004477927f0ff216747568141072a0d44a18439583364c84401902308c21ff4441803d09260e5447186cb08ee163c301439b8dbe00f425d847908ee204c2c785290c250e6606281a2872f0efca5780be871f06bc0ea92e104b5032e0d480ca8513127c144438d893e5bbc14e858d0a0a15643bf863506d50e2e3c08144870310bc3a186f704150dce0db81b500660e9a06dc59718a902ae00a8ea08097012c055400181b6000204dc09b000101be037800086d70004025838a86c70d8c0004247848e0002150c2a10001075e0eb80008497092c000403f807e0002056c0ad0001029e053800086d3592400041e183c200021b2c04b21210d8602588fc86bb206c000435ba1460002192c32500010d663c6800086a755bc000434f80961b721a2c55100010cceab9800086530ef4000431d8b52000218dc4f700010c0e02583fa85ff444c00042fb80960c6a17cd57900010bde5eb800085eb0d3c00042f3a2ea0002177c04b20ad0bb60258c1885d3))) (q (ReplayFast.packedGroup 6 0x10dc054c65d0f4a094a03cc07300921e62037c37903e1000603c806f04da00043d080a903aa03fc10c81d90bc902a603c806f04da1e84054924d042d02a63d081e1005a0024000806f0f420754171814880f300043d081d500f202c4016820701520022058c06f04da02c410780790f4207549268540816301e43d081d50002425407f40798f4201e40ec87a100de09b4107836d043101e63d081d5005a081c037807906f2002400082e10aa901e63d0821880030004037826d05fe0672000c06f04da1d343d081ef001209cc0c880010162161c35581b90a3e1484293827d017602fc00980d703c6076c3bc894320a605e403c8eea800301bc0f7800904e609b417f87a101ae05bc0008693124900060008779030f1d6c124400183024f1c0f180d5286e47dc8ff8195170a00020b7c06f03de002421b826d05fe1e840fc81ff0ef2061c53f93c702de078a0fcc1ef001201bc13680d7086e0bfc0fc93c70d260d8a0c8c06f03de0024137843704e606447948f5f07c24f1c41381f987be0f4c53f419180de07bc00482730e9a161c355851f032107be037826d0e9a011405d81b903de096c13981f90b0e066c22d882d220a1424aed85490a9a147c13b8c9b056233b213bc01b008a02ec01683b1058e078c0d3814d084107e602380d71ec107be03781ef04da035c0cb41ef808a02ec0dc874d0f42161c0cd80b12a52066c02280bb037220bc81195db1d8e153427284ed00fe04f40fc82fb04725564055407f808a02ec016801b00fe0c540b08259052608e2058c19b01624b3208ad19d03c502a6054811483c30de410c419183c63d520a4c0a91581045655382e5158102a63df87a5158501be1cf87a1022a01bc14280a90322052410687770dca15020a4c0a9023e1e840c890470302052400480ff048e140c15c82e50f7e2cda0a4c7a105a614da054c7a101e901be08a839f0f4201bc07a801b0f420acc05381b51b9e02a414083b100560b4c0a48779029a069c38380568293011405d87a10322078c2b296aa81531e840c38008814f09dc05381e080df04541cf81ef015205240378009086e0ae63d08ac10f4a0644561406f83de1e841f983ef00de42fc08c903f0dde078c154406f8f4202a42a083dd0e7201ba0a4c7a1008a0ec405d82b905a605242b581270446414a0a4c7a105a6052429b42d38056006c38283ab071e0eb20a4c045017600ac3d083f307de0524b558565073a0ec2167c6b10d761dca0a4c6e5217e1cf2054c1ef02921e842c685c3059e1b9485f924d201a0fcc1ee833f023202a418d84db09f105263d0814883df07bc3d082d303c20f6c13a839685a707bc3d08149050309dc13d84fb14fe2a0421b82c083df13ec3d0828107e60fbc0f7858d0a9e09dc055827b179229fc54695110f5e2a220f7c7a105a60b0421b85c314fe2af485f81ef14d10b4e27d8acd15761ed456442818f420a042c682cf859e2b0c56087a715790b3e1678add0f822b4a167c7a90f6a2b42140c1e104ee09ec5468a7f0f522a2a08ac39f0f4207fc10c83e906f2075408a87a10b1a161456741158f420e7c0ea821906f207fc1f4828104ee3f7408a811f04f504563d0839f0502076410c837704ee0b3c16982ed022901be13a806e87571c9c1bf837d00fd0d5e0c08356873f0eac1cf8ab287571e840eac149032307540c884ce873f1e943d587b315622abca5c8aaa869b0144112906727b50cae1a0834d03e101a612d8f2b0d2e3ce2033c06700d200f428e42a588ee18ac309413b828602aa098c2230c760be41cf412b854a3ab47be41178066045c00c80e703ca04c4060832b02560462098c03303ca0064060813b02610e7e1cf80c08333172415d412b833204aa0c2c0c50339058e0c28162822f004c006804d2cca2e7408b439faada07721cec25f03b90ad615a93fa868f2ab453381f315550ce602280bb06360b1e01682c6862b00b41ca412b82562e72189c181062349fc7ac42cd80a6125c1ce4295852a52c215ec12b0601086616781f083b30b3c0ec41ab800606720cbc0471f2d054e05595ad1d4d042e020819c81e7227c02940eb845e577a067c541098e033a00dc10b02a60ce400d80c9068e2e7406280f303022cec18a819d003a024c400887d19c6478415e82cd01d5042e0a9801b018a03cc0c0848f033a23bc671401b81e6060459d8153003613342478ce31a1e00844778465033a21fc01f90230afe042c2a38cd10a4e06ac650410b86262ae41888ab7073e0eac55d8acb0fb60d0a00dc15301e6011410c801b005200ac085819d1a1e0bc4689415382a6065c022802b0431065e0a98b3b06720d1c188831500662e7408d4153993e338a079c31506220d1c19c8b3b076a03cc06280c919020ce41a3831506222cec1da815319c6327c0ce81932cde2b92079c339068e0c541888b3b076a054c1db8c8101e6327c0cb8ce881e72adc0798a6c876f0ce41a3831506222cec1da815315022f2464f8c78876b046408e8b9d0055013e027823301790cce0b0808082bb057420c833286870ce41a181f0873b12547a3407980f215f20a6c14d072b093c03f4335a2ba18549ab4179919e05e2097c12f06030dfc5ce42dd8512014a16dc0e104e643cc40087f923463dea112c60d0449095623982db05ba2ea2112c22506fa0202129cb0100c2) (q (ReplayFast.packedGroup 6 0x15c039800b001e1e8410687770dca47fc84081ff0512127c84481450d263d141378bcb0f562f7c196405780e6003c3d0800b0ef208348ff9081000207fc064825b01c2015c134805106c2127c066838b04ad01e601b800126420322039c00b0f42003c44e877880970004064869b024900de0c28000802f06046e7819500664552007c27f002e002c3d0800f0de20272007c0bf010e005c00580010f424d5cabb926f05f20aa410b800f019a00dc03c93752ac20e4425b80b702fd00de08180870002002c3d0801724de0aa405f935705f203340e38217001e55dc06280c90036084403982cf0a9e03fc2bf8059015606740a1804b019e087c01b82430d5a072405840ff85ee01e2066c00b0f4242241469052817f005c00587a10dda02769378772810f005c03987a100160b3c4a183e507d2006c0ab82ed010e02741928c54813b4d5c10881f70181021e000800b07a60fa405b8262802f002c2e6829900161dc43b4800300021e8404385ff0b6e196431880170bda1ab426381c70312027419a941507e211ba00bc297002d021e043829900161e840f180cd0316352c005851f017e000406480570e9a5aac2bf869b06b21aac3498fb4819b078c25b90a6817f0004064801b00161e84383908920a6027403d873328a5021e14c800b0f4208a4317901b00364ecc2f081c50ba6163418e872880f3000406281b104f62e6a00bc01b093e005cb77407380161e843c24057824a05ec0f5404983fa574200bc199053a47f4366400b8f42002c195815703fe005c1ba82ed068602c2005c04900ae0004062800a809301cc02483a300f101ce00080c900e61a64070407980ae0004064807301c203143498e2280af0004064807301c2015c00b822f0d324c8440087f9010e574406680790d263e2a03cc0cd0002032402480170f4202fc03c8536819b021c0398057002e08bc101800101924c8440087f92ba2038434c8f78810f0004064808700e6038434c8f55017f1e8400b90950cbe012203cc07902fa01ea043c001019201cc07080170d3201243d08537010e01e403d817d1ea9021e00080c900e6038400b869904063d5202bc05700e7000406480170f4201440438537013a0ca4039810f024d027633e828d00f1021e11285030575015e00080c901c210dc02b8087018a1a64349869b1f6e04340bc40878092005c3d08087212a197a043c001024e131c5ed87b717b1015e00080c901c21a6402b816e80f70d2419d808080af0e8c024c04900021e8406281b51b9e015c17d8b690f7a2dba02bc7a105f600042638049018a373c0da80170f422dbc3db87a516da2dc41be9095153649347f08b650aae3c9a024c0570206012202bc049002e00043d080c9018a131c05a821d25ca021c29b822509ae04bc92682bb02660dcc1b4404980920bdc00087a1018a01ec05a4049817e005c00087a10192049c0248617099101261be90b501021acc1a4879a802f027400b80570a6e00043d080cd0b1a131c2b1810f0092064411480e12db60d245a082cd04a9033600b812700af015c07f80010292131c00b82f70f4207fcabe80cc829303fc04e87a105da005c0ac81d3002e0524030814f0f6e1e945e0414f802e2efa0a4c149162a1eac58841498f6e1e9458940ff8f42106c07f81fe819b0004062827b03620332087c4c70ace0a7207fc21b00f1015e02b87a1074607fa02bc7a103fe086c02b40b388ae220c00e808b092659341cd91e081534c84400887d01f6007427382210045015e00080c500ae096c05480b30386095c122971f047d02ce345827081531e84abe81fe80af1e843ce8001018a07fc00b86990d263f047b68e231f6e1a7c0cd81491dde06a402b409d81920002037c19b021d005e00087a101920314054924d002e161404e80b301fe053c0ab82ed06f201bc53c81d3082a1c8c54d80c1051e465435b86cf0dce004c00685150bba046c1358263087212dc1ab8b4b171e2e0c5c48b2f171a2d6c5c38b7d0e56134c33a8308829f1e8400b80b3015202fa07fc7a1002e0274059924d00020324179834d0e1102ce801827526d1027600b80a90f42027421380be813b0de41b2401781521e840a7809d017e07343d08017045202ca04ec7a1000202a406280c901fe075403c87a1029e18ec111821d04ea0bd47f0837f04ca0f6c04e41d58f4202a40a780be81ff053c19d81db06ba2a6c0608013001a03fa0a7c2ed06f20b2403783650e4615ec1ae85fa81671e8403c80be816309fc14340a98f4202a400084c70e4e1c7c817858d067a0cec35a8191029e175c5d880528153000426380c90f4202cc2c681d500de0644058837f01521efc3d98b60816300043d0858d098e02cc0ea8191029e187400d80b10e46588c11983670a260a720ead24d03b607349ed80c08167000426380c90c0a0aec07087a10dce53f43918b5f0b1a0cec0c880b30151064603c863b047905e67bf8f5f1c2a00f4b268021276a4f345a692630ffa200411886df11061fe491f847900ca11ec25d933282df3dfc2498f5e82933ad47e08f6d2e3e388a07fc0e106760d2c92683010e46046c35b8519033a0b0ca4981b10b4d02fe2ba855a81671efc17287b3178502a600084c7019202a45ed87a517b902c63d0800100de032400d870505a202cc16c82bd0002131c06480e104aa) (ReplayFast.packedGroup 6 0x13240c0848f06220672014c01f000a00a401dc01b03c617844474029a07e00a408a801e8053007c00282fb064e006c214963901ca06a488695590b1a0c8435f973d0ee21bbc29d81dd039604a4a5884ce803f001417d875b000a0bec19381ad003e0674012c07900023e640008025263e066c4008fab1efa21f4945800f0106014a00fc00505f6007c014824c803f001417d81ad00760aec24f801f033a000415d848f064e00ccabb957d0b3a5b8c09c94b10626046200fc00100760aec00f849f091e0a5c028800505f60c9c0d682c5003610a405e80bb026e0c6c06d819d04fe55dcabe823b0b3a5b8c1bd8119068e0604139927f1edd00ee00282fb0053054400fc2f905f5003e00e804901d6008a002c041001e007c21484fb00b200ec2a7858b002a04ec0ce8193000a027c57281cf0361001600280410076067400780152c9a007c2c58029003610a416084ed085e3ccc7b9849f03320a7415d850f0a26173c387403b801e13ec0028021005201040ce803b00860b041978273012a20043fc80631d5a017c7b98289033d017e16082730042025440087f900c63ab43fe808b08ae13b402f815280c709cc01080950ffa022c22b8143061604ec6418c7f02a602a402fc2891d35010e021834f03be09cc089404380b2010c7ca8e9f035e09cc39f8647032610bc57a8b0d15ca0fcc799404380424e2c0cd82f1100202ac13087f9103203f417292fc80770014014800f003e00ec0bd842f008604147454043ae3e1f2479a403b803e00e421781ae807304147994005800a007c12d842f010d0016014825b000a0a24003c68d1ead001601c825b00e209cc007801d012a20043fc80a1008210fc21a842f0856206401485df010a00ec002806500863a4406c8a2d000e126437194ab1119010e01c825b00e209cc007801d012a20043fc80a1008210fc21a842f0856206401485df010a00ec0028065091e007c749804300bd00e67498f4f19ca003c12d807104e6007404a88010ff2200c0508041087e10d4217842b103200a42ef8085007600140328231013a123c3fe801f0fda00e402fd40d1ea100e6811808b01f6160ca71807309de0174314889a800b096c1188085000a00f401c805f1e923a4466e885525d228b442484ef063100ee10480670076018a050c6d9001d00ee01e803b013b337442a81be80e301046f840298052096c217801f00e2021e7aa81051e4d0216a898c7680e300a412d806f8d2e014a02ec75124c900a60298041001e007c092842f005201740378143020a36fa037c05d092e00841ad87f710f601bc97584671b7e16741ec406f820a37ba02ec49706620c3470a92eb1b9500a60078497024a010401481c103420a8a014c00f024a10bc020801f005204140ca4029892e0a8c93f859d0286028a007c05d0052003a02ec06f0192011405d81b9003e01c432084cd099e123c02e857f010e027420482c1085e0214050927f0b3a02dc0238f9726621dbc79940b789da028e1ec8e8a81430004160842b01163d3ca3d87fd11263d447498f4719c2148411394e309d213bc25d872d0abe05a43008902810b06540f6876f2992021204ec0870192133427d806f091e011405d83b10036027405080df014610340f68a6d05ca51dc54e40a380e2007c08281b68143032403884cd091e021c27d804501764ed421f8a81036205ac0f1409d84b605d42a980a0810f0324266848f010e0b8c0ba809c814305cc12d409d84b623bc0d1408785c60b02042c409121a065a038c001019201bc041833902b600b402280bb0762006c27d8223009e00640b38171218e0b2c2ed8071150229f41608401086a10bc1c4886311ee21843828177072a0a4a038c429032a5a6c0f6937504fe18f41fa82fd040a0c7ca4c9541027d01be064910f003d002e0008e1918be3734064804501760ec400d8fa125e2123c005401f803e01bc17d401f8002007c7d0809100e2011406480bb056206e40558001021101c60008079058a007c042938b100220643fc819b004a10ac2178435015613b40a18071000e0b7c97e407180020b149c5880110321fe40cd80252a2613b48508143000e01c400280d90dc2018c18c8231109234b442a408580023e6200fc00100f20b1417d801f010a3ee417c868d1f750216000971f1d51007e0008079004a0b1417d864102be021cb8f938b0b0614841788c990ffa200c16a84eb2046075c0428eb90e5a18b400f890302d1021e17d80011d5e43443fe8fef25ce50dc77440858002022c22b921125863ae203cc0011eb101ce29084e901ba03da037c24b0339015e00d858b0a261e52014c0c90052507a025c6ff00a500de00d8017805601140a6823a801f032401480a10366032402280bb076200a405180a104be05ac0ee400b805a0e9a000c7a1001e0bec01b809100161e840078779000203240ff820d20de01cc025817b00f2201443580171e6a06941378431070601bc15581b90a3e07748a283a8802f012c03c8803204600dc00587a1001e08348ff906f01221d3400b911a809701cc3d0805700961a4c1508f60809701cc005800f0f4208343bb86e5210200040ff85e90096021c0429089038e1ab2042c7a100e60a82025c057001e002c01b80010192012c048874d1e820214137820b100a21ac1e38693070609d47da4087806e)))) (q (q (ReplayFast.packedGroup 6 0x227c00d81af003e200443e87f9003a087c029846706b61674447830a806b006c000802f003a005c01c938b100221f411580351efa00ec10f92eb08ce03c4754403b893e5bbc01d829c806b00e400b802f008600d411b80f2808700bc00b817b0456010a01ac17b2716200443e801d012201340cd8035059a45dc0298467281a1a442ce81551a8a3dea01ac005003605ec9c5880110fa01340cd8805108e0b9c14f822b100620bc3fc809100a206e4060800d006a438c247940d1eea05541e881bd0e9a3b3c06a80e9060d0146002819b03f607442c1848f1eea140442d8ece809b00140bd938b100a211c173829f051e0134029849f053a15bc0f1404d800a05ec9c58805108e0b9c14f828f0372200443e8803105e125c29586910a02001400d828f0372066c0fd857f0b06132405582ad0fb208a476c816b01a100e60008005002e00bc0bd82411e8e3d640cd9321100a1ff44018847112620bc01c8053046e01341738691053e3d5c147839303724bdc7a8404d80023d64021c26f020a018a01cc00100363d6424f8289281a07447ab8f51098214841c6402f802e00bc99088010ff20d44079402f803611ac07080171e9e3444b268e9f003e20043fc8351015a014a00fc0011f32082c01c40179f2a0004002810b002e11ac0708f55007a115c00e808b00924e2c1178231046a1ff44008883026a1fe443e8ead05ae478401181df0a0a1c0c0918fab0b3a2f4c054819b11120c5c1938f9d0e263ce42c588ad02ca0b0c42e83851db9005e7bc801705ba000400b830f02163d5400f848f043e0aec14e8f951f523eac2e7802f00663e7407d832f08c60192019c01b0a2601ac021402f8002006c138810b0e863d547ca819b043e123c15d85cf1f560a7401986c9241a3e742ce835d0a260d54128802e8067001479c827102161d0c7aa8f952716200c4178805108e1ff40cd848f00a2115c04580330372030414f836b00c207448a44033800a07d40fd80610a7202bc173401f9f2a001400f827102161d0c7aa801d1d1e0264401882f0aa60cbc89b859d1e7201447d48053093e0aec14e85cf0a0a00cc14f828f037207440fd40338002006c7d58f55021609c41b5822f070200bc7ce82a70476030200fc01f1eaa042c93f883b11dd007e08581871dc9005e1878125002e1a447d4401780023eac085801705f23a3a00bc0050216014400e8093100620bc17981b9002e15fc0fd4017800a042c00e8f55024a024c4028847046e125c93f859d01220a8c0d0888905ce0a7c02882f311de139409e84c9000a00cc11b85df00a202443ec801705d6007c03d834516522f4c083860e803f006c019959f0c1e046c191808c802f177c048815d2b3e005c886860e802f0244109833d06da0d7a002c005009a007c02a842f00360ec412c801680ab001400f804d00da0ec400d8cd5002d007e036804d000a00242178055003e035c02c80671e721a3479d4067899a02240f1405982c20ccc03d82ff00660d041b7837b042e0d7cb7184d903c5007e026805500da0024217800500b2227c002804d00da00242178055003e10a4496804100b20804136801b033a09440338f2700ae3cc2033c05104760a2a02cc161040209b4199807b00820a0c1a0837b06be0e842728069043e4ed202ac001003e0134004842f085217dc039807100aa0164111825d1532443c04d8aa90766219202cc055009a007c00484290bee00142ef8085020207cc0f681e7153e30cc487858b0172038c02c80670222006202cc001009a007c004842f00aa10a42fb807300e2177c042810104ba2a640f98a9f0856001407793ff00b21f5c040408580020134004842f000a03bc15f8b9d06020dc402c93ff00cd0156026806d001210bc793806d009a00242178f3300da0134004842f010a01040ce807300e210a40cd8c3319aa333c66981b500aa029c0548f34810b08dc029406780ce0022040c5fd154d01ce171800880e32a4c004406d809a007c002801b00660414abb806d008a0ec4041814d04761ac447f406d800a55f4abb875b05f20544026804f003e04140d6806d0c2a1332036c04d003e001421480812dc60dec307801301c602ec2c5806d22ee09342b9935280db013415d82cd158a29aa033c2e5152d016600482e51549015e2498b4d01d6498a026c0c50192007c0ce808b009a096c09280e1035e0e9422b8053093e05ec3fe828904e206ecad68304809b007c217804d1e4e041417c80f880ab10bc002801b00ce3cc2026c0c5033a001400f80c9085e013402b8059003601547988f33033601b410f804b263101b600d806785123cec056868d1e710156062819d000a007c064842f009a015c02c801b00660c9cabb957d24de1d6c2ce8295292a44dc0368055043d016613980590b3a018c032c1051ef23e5417c815103364fb415d406380364c6202cc01b2aee223c79c4057818a067421780c9000a0b9402483372baa3cca026c22b1a22339c66a84930336012419380eb24fd010e24f82bb0b9e0a740cc801b0a1e437402b401f8052007a01dcff103c500a60008d2e803f0bec00f8299000a0c9c019801b085200a402183f70e8e078c133888f2afa0ba401d85b30b76112c1d7811b009a5202021c0010052007c00282fb064e00cc0d6801b041a078cabb859d28661784073858d023a) (q (ReplayFast.packedGroup 5 0x240708017000a00540ce808b219a1ff401384570926008200ac19d0012038400b90cd0ffa022c0028015004f3d5c7a3818d1ea1005600480e1002e09cc0028457276a498c273802103360052010c00901c2005c86687fd011600147bd95ad1ee90056002803d0c9200547cf8d2704410056004801501c1001e00480e1002e00142a783530b16001c16193a5033a022c866827303361ff40368231046a009c01093b524c6167c01d8703011600240708017219a1ff40138803204620043fc8fef000a00f47568649028256d430188ad0a4a017442e868d03d23b7c1c38162804f002400b80051d963d5c1168f46800f0024070854f002e001c2828057004300240708005002e4bac0ce80ab219a09cc0cd93b5006620143f784eb09ce21ac2ce806d004214f43468f7b004e0c5c19380651e75008600480e1002e433440190230ffa220c2c78701000a066c045802108ae01c402e805b026a215c0a588d518ce1712036c00901c2005c34682da806700240708017219a1ff4441868d0065015e00480e1002e124c01dc68d1ef500ce0048f571ef6124c0694009802e001414b803b04b601b4004812508ae031402b808b2716066c40287fd1002200c46c886b1fde2064811805300ee127c14485cf053a06ec31395ad04c200cc2c5943106061d64090806500d20e0c05a8239036a149cb5d861b0a9619b403d84e508c62dec1ae8b7700ea120a02bc03b0732002201dc017007620b43ff90cd021500ee00b803b04e6042a01dc005002e1a5c346803b0336014c24f8289048e383201dc01f093e091c0ce801f093e0a741448005002e1a34866880320463d5c01d8f9f218e160c364942100ce017c79d81b9037a09f414780cb1dbd00ee00b868d051200ec24f940c800b015c002812503d5015e002801f80de005a002c1af003e00147b9401f85123e5c00ac68d002d00167a7801f1f2201040ce846b0926005c00f80e100424334139964d276a1ff440087ef0dbe220c3fc8ead002a050402b92a5062e0c9c6338f3305223e5c002838304e9007e0208f4f08d603842498017097600f4686819d219a09ccb2693b50ffa20043f786df110621f42cf82a50165005e00b801f0355006e00d80b08003000409540898036045a043c01b074d021600080c2810300047d0407b80022cca039c01b18290016002816480e300148a4406d80020b12035c01b034d01a600283c680cf00140fd4065800a0f2a031c0011a9d01860008f3c80b3001450a405580023eea028c00516dd013600281f4808700047b8403b80023eb201cc00505cd00d60008e0e805f000462f401f802e00bc01a8f4f0536) (ReplayFast.packedGroup 4 0x4c00ac19b271641d403340138002065c002813080173d3c008800b000e133c2bf819b00ce20b43ff809721a209bc08280070012000466580371d11002e00380090002002c0148036801700240088001000e002c111801500f200b40cd938b1002200c43e882f00ce01342c1813d01560294018400b8016001c00480010056004c01780368017000403c80170082002a00bc11f00690056000804700a9004e0038009001a0bbc07a825f0fce00fa008c1b90019003e14f8008801b001400380ba801300041d8400780020322002c04500030024070801702164334400800d000a1fe40038000801b001c03c4005801a003c00480e1002e042c866880510d61ff4139808b0c82010400380052dd601843bc868d00b20694a60805100d206d41c182b704ea0204042804300c602a2007c00703fe0036003810b064e002400b86410049001e0038009003e0382003c00901c2001400b8007025a06748668803105e066c00a8021011e088c31d8279001e03ec2c184e500be01c4033813d03720bcc17a8013001a42ba007c00901c2005c866880110fa00740028f75030601248f08023015608bc272859d001e09941578011011100860b68006802b001c00a816d1ea1005600480e1002e04b40ce90cd1006408c002942105f23c9a003c0070082))) (q (ReplayFast.packedGroup 3 0x9cc03f40178006348200ac0070002042c001802d00265574018848f0106339c688819b193a012c6494013800a079400540118016001c0a3400f82b6002e0008083000e0024000800d0022000c085800f00a600b40058d211f2a3b741388f55010e063c24792cd24fe329c402859d1d4a211c44485f50071002e0858007001a0014000802d001609b41818215009e0b1c12c801b0032093c2dc400b8216001c0048001001a00b400585a1292a44dc24784910456021a005c0070012000408580111e9e339c765852711d600dc74940038006031c00581af000e0044005825b099e15fc00a400b800e0044267857f0016) (q (ReplayFast.packedGroup 1 0xe52002c009002201aa001c00700120014005800d00060004008800f005a0ad403983710026021c03e80ec801f042c0078001000e004c00a955d002e) (ReplayFast.packedGroup 0 0x1000e00b400780050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38437 : (runProg 6 (evenMask 217) (s38437,get4 s38437 0) p38437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h56 h80 h82 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z920 82),Z4504,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1554 27),Z5780,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2666 56),Z7004,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z189,Z3641,Z189,Z189⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4759 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1800,(R (R Z6206 u44 44) u108 108),Z1800,Z1800⟩,⟨(R (R Z2855 u103 103) u120 120),Z7187,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,⟨(R Z1250 u120 120),Z5010,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6576 u44 44) u108 108),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7651 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z671,Z4208,Z671,Z671⟩,⟨Z1446,Z5162,Z1446,Z1446⟩,⟨Z2438,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2438,Z2438⟩,⟨Z3219,(R Z7785 u110 110),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z954 27),Z4568,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),Z5994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2698 u120 120),Z7033,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3713,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1154,(R Z4793 u8 8),Z1154,Z1154⟩,⟨(R u104 Z1851 104),(R (R Z6266 u44 44) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 (R Z2884 u40 40) 56),(R (R Z7273 u44 44) u108 108),(R u56 (R Z2884 u40 40) 56),(R u56 (R Z2884 u40 40) 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3988 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1345,Z5070,Z1345,Z1345⟩,⟨(R u37 Z2278 37),(R (R Z6644 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3100,Z7680,Z3100,Z3100⟩⟩,⟨⟨Z689,Z4276,Z689,Z689⟩,⟨Z1502,Z5261,Z1502,Z1502⟩,⟨Z2553,(R Z6870 u110 110),Z2553,Z2553⟩,⟨Z3264,(R (R Z7826 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3539,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1018 82),Z4644,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1643,Z6036,Z1643,Z1643⟩,⟨Z2753,(R Z7108 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3757,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1186 85),(R Z4857 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),(R Z6469 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z7340,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4060,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1382 91),Z5099,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,Z6688,Z2345,Z2345⟩,⟨(R u121 Z3142 121),(R Z7719 u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4352,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨Z2600,(R Z6907 u98 98),Z2600,Z2600⟩,⟨Z3280,Z7846,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨(R u85 Z1083 85),Z4732,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6102,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,(R (R Z7154 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z429,Z3829,Z429,Z429⟩,⟨(R u56 Z1214 56),Z4910,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2109 121),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),(R (R Z7382 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,Z4136,Z640,Z640⟩,⟨(R u27 Z1399 27),Z5135,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,Z6745,Z2409,Z2409⟩,⟨Z3182,(R (R Z7757 u98 98) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z778 16),Z4432,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1537,Z5724,Z1537,Z1537⟩,⟨(R u56 Z2648 56),(R (R Z6975 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z926 82),Z4520,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u27 Z1564 27),Z5850,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2677,(R (R Z7018 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z193,Z3651,Z193,Z193⟩,⟨(R u85 Z1131 85),(R Z4765 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1813 u103 103),(R Z6210 u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2860 56),(R Z7238 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z497,Z3876,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5022,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2188,Z6592,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7656,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4224,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1468 u21 21),Z5173,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6845 u98 98),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3234,Z7793,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4588,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,(R (R Z6003 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u37 Z2706 37),Z7037,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨(R Z1170 u21 21),(R Z4798 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1879 37),Z6277,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),(R (R Z7277 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4004 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 Z1351 82),Z5077,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2290 37),(R (R Z6648 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,(R (R Z7691 u98 98) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z703,Z4292,Z703,Z703⟩,⟨Z1506,Z5363,Z1506,Z1506⟩,⟨(R Z2564 u18 18),Z6874,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3268,(R (R Z7830 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1026 82),Z4664,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1653 u80 80),(R Z6064 u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2766 56),(R Z7122 u110 110),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u104 Z386 104),Z3776,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1190 85),(R Z4869 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R Z6494 u98 98),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2943 121),Z7349,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4080,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),Z5107,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),Z6698,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7735 u98 98) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,Z4372,Z739,Z739⟩,⟨Z1525,Z5443,Z1525,Z1525⟩,⟨Z2623,Z6913,Z2623,Z2623⟩,⟨(R u56 Z3284 56),Z7852,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3602,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4740 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z1737 u38 38),(R (R Z6142 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2811 56),(R Z7158 u110 110),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3837,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,Z4915,Z1228,Z1228⟩,⟨Z2124,(R (R Z6546 u98 98) u110 110),Z2124,Z2124⟩,⟨(R u121 Z2975 121),(R Z7387 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,⟨(R u27 Z1403 27),Z5141,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z6763,Z2415,Z2415⟩,⟨Z3193,(R Z7764 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z784 16),Z4448,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1541,Z5740,Z1541,Z1541⟩,⟨(R u56 Z2652 56),Z6980,(R u56 Z2652 56),(R u56 Z2652 56)⟩,(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4536,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u27 Z1571 27),Z5872,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2687,(R Z7022 u110 110),Z2687,Z2687⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨Z1135,(R Z4773 u8 8),Z1135,Z1135⟩,⟨Z1821,Z6222,Z1821,Z1821⟩,⟨(R u56 Z2866 56),(R Z7248 u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z502,Z3883,Z502,Z502⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2211,(R (R (R Z6632 u44 44) u108 108) u110 110),Z2211,Z2211⟩,⟨Z3074,(R (R Z7670 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z681,Z4244,Z681,Z681⟩,⟨(R u85 Z1481 85),Z5180,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2493 57),Z6853,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3245,(R (R (R Z7818 u44 44) u108 108) u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3475,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z995,Z4604,Z995,Z995⟩,⟨Z1621,Z6010,Z1621,Z1621⟩,⟨(R u101 Z2732 101),(R Z7047 u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3743,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1176 85),(R Z4811 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6453 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),Z7283,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4020 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),Z5082,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2317 101),(R Z6656 u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R (R Z7698 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4312,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1510,Z5376,Z1510,Z1510⟩,⟨(R u82 Z2571 82),Z6880,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨(R u56 Z3272 56),(R Z7835 u110 110),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1030 82),Z4684,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1657 u80 80),(R Z6080 u110 110),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2784,(R Z7134 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u104 Z395 104),Z3786,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1201,(R Z4887 u8 8),Z1201,Z1201⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R Z6506 u44 44) u108 108),(R (R u104 (R Z2063 u102 102) 104) u120 120),(R (R u104 (R Z2063 u102 102) 104) u120 120)⟩,⟨(R u57 Z2947 57),(R Z7364 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4096,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5112,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z6712,Z2388,Z2388⟩,⟨Z3166,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z766,Z4388,Z766,Z766⟩,⟨Z1529,Z5550,Z1529,Z1529⟩,⟨Z2632,(R Z6922 u98 98),Z2632,Z2632⟩,Z3296⟩⟩,⟨⟨⟨Z175,Z3615,Z175,Z175⟩,⟨Z1110,(R Z4746 u8 8),Z1110,Z1110⟩,⟨Z1774,Z6168,Z1774,Z1774⟩,⟨(R u56 Z2816 56),Z7163,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,⟨Z1233,Z4928,Z1233,Z1233⟩,⟨Z2137,(R Z6556 u98 98),Z2137,Z2137⟩,⟨(R u121 Z2979 121),Z7396,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,Z4168,Z656,Z656⟩,⟨(R u91 Z1423 91),Z5147,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R Z6819 u98 98),Z2424,Z2424⟩,⟨Z3202,(R Z7768 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z793 16),Z4468,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1545,Z5752,Z1545,Z1545⟩,⟨(R u56 Z2658 56),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3415,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z936,Z4552,Z936,Z936⟩,⟨(R u91 Z1585 91),Z5964,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2694 u120 120),(R Z7026 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1139 82),(R Z4787 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6231,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u56 Z2874 56),(R Z7254 u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z508,Z3938,Z508,Z508⟩,⟨(R Z1329 u18 18),Z5062,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2220 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3089,(R Z7674 u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z685 16),Z4260,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u85 Z1493 85),Z5190,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3259,(R (R (R Z7822 u44 44) u108 108) u110 110),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1010 u18 18),Z4624,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1628,Z6026,Z1628,Z1628⟩,⟨(R u101 Z2740 101),Z7057,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z343,Z3749,Z343,Z343⟩,⟨Z1181,(R Z4840 u8 8),Z1181,Z1181⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6465 u44 44) u108 108),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2934 121),Z7292,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4040 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5087,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,(R Z6672 u110 110),Z2330,Z2330⟩,⟨(R u121 Z3132 121),(R (R Z7715 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1514,Z5403,Z1514,Z1514⟩,⟨(R u82 Z2582 82),(R (R Z6894 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3276,(R Z7841 u110 110),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1035,Z4704,Z1035,Z1035⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6092,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7141,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1206,(R Z4901 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z6512 u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4116,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2403,Z6736,Z2403,Z2403⟩,⟨Z3178,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R Z772 u80 80),Z4416,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1533,Z5714,Z1533,Z1533⟩,⟨Z2644,Z6928,Z2644,Z2644⟩,Z3303⟩⟩,⟨⟨⟨Z185,Z3632,Z185,Z185⟩,⟨(R u85 Z1123 85),(R Z4754 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1788,(R Z6194 u98 98),Z1788,Z1788⟩,⟨Z2845,(R Z7178 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1241,Z4988,Z1241,Z1241⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6568 u98 98),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z2998,(R (R Z7646 u98 98) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R Z666 u69 69),Z4188,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),Z5155,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2432 u103 103),Z6827,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3208 u110 110),(R (R Z7779 u44 44) u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u16 Z800 16),Z4484,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1549,Z5772,Z1549,Z1549⟩,⟨Z2662,(R Z6998 u98 98),Z2662,Z2662⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z922 82),Z4508,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1558 27),Z5786,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2667,Z7005,Z2667,Z2667⟩⟩,⟨⟨Z190,Z3642,Z190,Z190⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4761 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1801,(R (R Z6207 u44 44) u108 108),Z1801,Z1801⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7231 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z485,Z3873,Z485,Z485⟩,⟨(R Z1252 u120 120),Z5011,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z6577 u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7653 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4212,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1447,Z5165,Z1447,Z1447⟩,⟨(R u16 Z2439 16),(R (R Z6842 u98 98) u110 110),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3231,(R Z7786 u110 110),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4572,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z5995,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2699 u120 120),Z7034,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3716,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1156,(R Z4794 u8 8),Z1156,Z1156⟩,⟨Z1854,(R (R Z6267 u44 44) u108 108),Z1854,Z1854⟩,⟨(R u56 (R Z2885 u40 40) 56),(R (R Z7274 u44 44) u108 108),(R u56 (R Z2885 u40 40) 56),(R u56 (R Z2885 u40 40) 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z3992 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1347 82),Z5071,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2281 37),(R (R Z6645 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3101 u108 108),Z7683,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z690,Z4280,Z690,Z690⟩,⟨Z1503,Z5276,Z1503,Z1503⟩,⟨Z2558,(R Z6871 u110 110),Z2558,Z2558⟩,⟨Z3265,(R (R Z7827 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1019 82),Z4648,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1645,Z6040,Z1645,Z1645⟩,⟨(R u56 Z2754 56),(R (R Z7111 u44 44) u108 108),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,⟨(R u85 Z1187 85),(R Z4858 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z6477,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R Z7343 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4064,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1383 91),Z5100,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,Z6689,Z2348,Z2348⟩,⟨(R u121 Z3143 121),(R Z7720 u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4360,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2616,(R (R Z6910 u44 44) u108 108),Z2616,Z2616⟩,⟨(R u56 Z3281 56),Z7849,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3593,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4733 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1726,Z6128,Z1726,Z1726⟩,⟨(R u56 Z2807 56),(R (R Z7155 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1216 56),Z4911,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2112,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R Z7384 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z642,Z4140,Z642,Z642⟩,⟨(R u27 Z1400 27),Z5136,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,Z6747,Z2411,Z2411⟩,⟨Z3184,(R Z7759 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z780 16),Z4436,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1538,Z5735,Z1538,Z1538⟩,⟨Z2649,(R Z6976 u110 110),Z2649,Z2649⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z927 82),Z4524,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2681,(R (R Z7019 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3652,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1132 82),(R Z4766 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z1814 u103 103),(R Z6211 u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2861 56),(R (R Z7241 u44 44) u108 108),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z498,Z3879,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5024,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6600,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7667 u44 44) u108 108) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z676,Z4228,Z676,Z676⟩,⟨(R Z1469 u21 21),Z5175,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u104 Z2469 104),(R Z6847 u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3236,Z7794,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4592,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1614 16),(R (R Z6004 u44 44) u108 108),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u37 Z2708 37),Z7042,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3722,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1172 u21 21),(R Z4802 u8 8),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u37 Z1880 37),Z6290,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2924 57),(R Z7279 u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4008 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1353 82),Z5078,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2291 37),(R (R Z6650 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R Z7693 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z705,Z4296,Z705,Z705⟩,⟨Z1507,Z5366,Z1507,Z1507⟩,⟨(R Z2565 u18 18),Z6877,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R u56 Z3269 56),(R (R Z7831 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1027 82),Z4668,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1654,Z6066,Z1654,Z1654⟩,⟨(R u56 Z2768 56),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u104 Z389 104),Z3780,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1193,(R Z4874 u8 8),Z1193,Z1193⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),(R Z6496 u98 98),(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨(R u121 Z2944 121),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,⟨(R u91 Z1388 91),Z5108,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z6700,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,(R Z7737 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z761,Z4376,Z761,Z761⟩,⟨Z1526,Z5461,Z1526,Z1526⟩,⟨Z2626,Z6914,Z2626,Z2626⟩,Z3291⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3603,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4741 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1765,(R (R Z6144 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u56 Z2813 56),(R Z7159 u110 110),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3839,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1229,Z4918,Z1229,Z1229⟩,⟨Z2134,(R (R Z6548 u98 98) u110 110),Z2134,Z2134⟩,⟨(R u121 Z2976 121),Z7389,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,⟨(R u27 Z1404 27),Z5142,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,(R (R Z6772 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3195,(R Z7765 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z787 16),Z4452,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1542,Z5742,Z1542,Z1542⟩,⟨(R u56 Z2653 56),(R Z6982 u98 98),(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4544,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u27 Z1572 27),(R (R Z5927 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,(R Z7023 u110 110),Z2688,Z2688⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3663,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1136,(R Z4784 u8 8),Z1136,Z1136⟩,⟨Z1822,Z6224,Z1822,Z1822⟩,⟨(R u56 Z2868 56),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z504,Z3884,Z504,Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5055,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,(R (R Z6634 u44 44) u108 108),Z2214,Z2214⟩,⟨(R Z3075 u44 44),(R (R Z7671 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z682 16),Z4248,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u85 Z1482 85),Z5181,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u57 Z2497 57),Z6855,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3246,(R (R (R Z7819 u44 44) u108 108) u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3483,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z999,Z4612,Z999,Z999⟩,⟨(R u16 Z1622 16),Z6014,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2734 101),Z7049,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z331,Z3745,Z331,Z331⟩,⟨(R u85 Z1177 85),(R Z4812 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1898 101),(R Z6454 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),Z7285,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4024 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1371 27),Z5083,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2320 101),(R Z6657 u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3116 57),(R (R (R Z7712 u44 44) u108 108) u110 110),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4316,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1511,Z5377,Z1511,Z1511⟩,⟨(R u82 Z2574 82),Z6881,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3273 56),(R Z7837 u110 110),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1031 82),Z4688,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z1658 u80 80),Z6084,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2788,(R Z7136 u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u104 Z398 104),Z3787,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1202,(R Z4888 u8 8),Z1202,Z1202⟩,⟨(R u57 Z2067 57),(R (R Z6507 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),Z7368,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4100,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5113,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,(R Z6721 u98 98),Z2389,Z2389⟩,⟨Z3172,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z768,Z4400,Z768,Z768⟩,⟨Z1530,Z5587,Z1530,Z1530⟩,⟨Z2639,Z6923,Z2639,Z2639⟩,Z3297⟩⟩,⟨⟨⟨Z176,Z3616,Z176,Z176⟩,⟨Z1111,(R Z4748 u8 8),Z1111,Z1111⟩,⟨Z1775,Z6169,Z1775,Z1775⟩,⟨Z2821,Z7167,Z2821,Z2821⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨Z1235,Z4930,Z1235,Z1235⟩,⟨(R Z2140 u44 44),(R Z6560 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2980 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z657,Z4172,Z657,Z657⟩,⟨(R u91 Z1424 91),Z5148,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,Z6820,Z2427,Z2427⟩,⟨(R Z3205 u110 110),(R (R (R Z7776 u44 44) u108 108) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u16 Z796 16),Z4472,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1546,Z5754,Z1546,Z1546⟩,⟨(R u56 Z2659 56),(R (R Z6995 u98 98) u110 110),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u27 Z938 27),Z4556,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1586 91),Z5965,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2695 u120 120),Z7027,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z284,Z3703,Z284,Z284⟩,⟨(R u82 Z1140 82),(R Z4788 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6256 u98 98),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u56 Z2877 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z509,Z3970,Z509,Z509⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨(R Z2221 u108 108),(R (R Z6639 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3093,(R Z7675 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u16 Z686 16),Z4264,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨(R Z2537 u81 81),(R (R Z6866 u44 44) u108 108),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3260,(R (R Z7823 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u18 18),Z4628,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1634,Z6027,Z1634,Z1634⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7058 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3750,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1182,(R Z4850 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1969 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z7334,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z560,(R Z4044 u8 8),Z560,Z560⟩,⟨(R u91 Z1379 91),Z5089,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2335,Z6680,Z2335,Z2335⟩,⟨(R u121 Z3136 121),(R (R Z7716 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4332,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨(R u82 Z2585 82),Z6900,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3277,(R Z7842 u110 110),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z149,Z3577,Z149,Z149⟩,⟨Z1040,Z4708,Z1040,Z1040⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6096,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7144,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1208 56),(R Z4902 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2100 121),Z6518,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,⟨(R u27 Z1396 27),Z5120,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2404,(R Z6738 u98 98),Z2404,Z2404⟩,⟨Z3179,(R (R Z7754 u98 98) u110 110),Z3179,Z3179⟩⟩,⟨⟨(R Z773 u80 80),Z4420,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1534,Z5715,Z1534,Z1534⟩,⟨Z2645,Z6930,Z2645,Z2645⟩,Z3306⟩⟩,⟨⟨⟨Z186,Z3633,Z186,Z186⟩,⟨(R u85 Z1124 85),(R Z4755 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1789,(R Z6196 u98 98),Z1789,Z1789⟩,⟨Z2847,(R (R Z7181 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,⟨Z1244,Z5002,Z1244,Z1244⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R Z6573 u44 44) u108 108),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z2999,(R Z7648 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z668 u69 69),Z4192,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),Z5156,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2433 u103 103),(R Z6829 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3209 u110 110),(R (R Z7780 u44 44) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4488,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1551,Z5774,Z1551,Z1551⟩,⟨Z2663,(R Z7000 u98 98),Z2663,Z2663⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z924 82),Z4512,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u27 Z1559 27),Z5787,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2675,(R (R (R Z7016 u44 44) u108 108) u110 110),Z2675,Z2675⟩⟩,⟨⟨Z191,Z3644,Z191,Z191⟩,⟨(R u85 Z1129 85),(R Z4762 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1811,(R (R Z6208 u44 44) u108 108),Z1811,Z1811⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7232 u110 110),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,⟨(R Z1253 u120 120),Z5018,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2170,(R Z6580 u110 110),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7654 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4216,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1450,Z5171,Z1450,Z1450⟩,⟨(R u16 Z2445 16),(R Z6843 u98 98),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3232,Z7787,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z4580,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),(R (R Z6001 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z7035,Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3718,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1158,(R Z4796 u8 8),Z1158,Z1158⟩,⟨(R u104 Z1863 104),(R (R Z6268 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2915 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3996 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 Z1348 82),Z5072,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2284 37),(R (R Z6646 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3102 u108 108),(R Z7688 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z691,Z4284,Z691,Z691⟩,⟨Z1504,Z5330,Z1504,Z1504⟩,⟨Z2562,(R Z6872 u110 110),Z2562,Z2562⟩,⟨(R u56 Z3266 56),(R (R Z7828 u44 44) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,Z4652,Z1022,Z1022⟩,⟨Z1647,Z6060,Z1647,Z1647⟩,⟨Z2758,(R Z7112 u110 110),Z2758,Z2758⟩⟩,⟨⟨(R u104 Z383 104),Z3763,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u85 Z1188 85),(R Z4861 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),Z6480,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4072,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1384 91),Z5104,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),Z6691,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3144 121),(R Z7721 u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4364,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1521,Z5431,Z1521,Z1521⟩,⟨Z2618,(R Z6911 u110 110),Z2618,Z2618⟩,⟨(R u56 Z3282 56),Z7850,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3596,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4735 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1734 u38 38),(R Z6132 u98 98),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2808 56),(R (R Z7156 u44 44) u108 108),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1219 56),Z4912,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2117,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z7385 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R u27 Z1401 27),Z5138,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,(R (R Z6757 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3186,(R Z7760 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z781 16),Z4440,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1539,Z5736,Z1539,Z1539⟩,⟨Z2650,Z6977,Z2650,Z2650⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z929 82),Z4528,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u27 Z1566 27),Z5852,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R (R Z7020 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3653,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1133 82),(R Z4767 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1817 u103 103),(R Z6212 u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2863 56),(R Z7242 u110 110),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5027,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),(R (R (R Z6629 u44 44) u108 108) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3052,(R (R Z7668 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z678,Z4232,Z678,Z678⟩,⟨Z1470,Z5176,Z1470,Z1470⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R Z6849 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3239,Z7795,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3470,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z985 u81 81),Z4596,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u16 Z1618 16),(R Z6005 u110 110),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u37 Z2712 37),Z7044,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3724,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1173,(R Z4806 u8 8),Z1173,Z1173⟩,⟨(R u37 Z1881 37),Z6292,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2926 57),(R Z7280 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4012 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1356,Z5079,Z1356,Z1356⟩,⟨(R u101 Z2313 101),(R (R Z6651 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),(R Z7695 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z714,Z4304,Z714,Z714⟩,⟨Z1508,Z5371,Z1508,Z1508⟩,⟨(R Z2567 u18 18),Z6878,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3270,(R (R Z7832 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1028 82),Z4672,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1655 u80 80),(R (R Z6074 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2771,(R (R Z7131 u98 98) u110 110),Z2771,Z2771⟩⟩,⟨⟨Z391,Z3783,Z391,Z391⟩,⟨Z1194,(R Z4875 u8 8),Z1194,Z1194⟩,⟨(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z6500,(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120)⟩,⟨(R u121 Z2945 121),(R (R Z7356 u98 98) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,Z4088,Z605,Z605⟩,⟨(R u91 Z1389 91),Z5109,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2355 u38 38),Z6704,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,(R Z7738 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4380,Z764,Z764⟩,⟨Z1527,Z5471,Z1527,Z1527⟩,⟨Z2627,Z6916,Z2627,Z2627⟩,Z3293⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1095,(R Z4742 u8 8),Z1095,Z1095⟩,⟨Z1770,(R Z6148 u110 110),Z1770,Z1770⟩,⟨(R u56 Z2814 56),(R Z7161 u110 110),(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨Z455,Z3840,Z455,Z455⟩,⟨Z1230,Z4919,Z1230,Z1230⟩,⟨Z2135,(R Z6552 u98 98),Z2135,Z2135⟩,⟨(R u121 Z2977 121),Z7394,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z650,Z4160,Z650,Z650⟩,⟨(R u91 Z1421 91),Z5145,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,Z6775,Z2420,Z2420⟩,⟨Z3197,(R Z7766 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z789 16),Z4460,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1543,Z5750,Z1543,Z1543⟩,⟨(R u56 Z2654 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R Z933 u81 81) 82),Z4547,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1580 91),Z5954,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2689,(R Z7024 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3665,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1137,(R Z4785 u8 8),Z1137,Z1137⟩,⟨Z1828,Z6228,Z1828,Z1828⟩,⟨(R u56 Z2870 56),(R (R Z7251 u98 98) u110 110),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5056,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7672 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z683 16),Z4252,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1483,Z5182,Z1483,Z1483⟩,⟨(R u121 Z2516 121),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,(R (R (R Z7820 u44 44) u108 108) u110 110),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z1006,Z4616,Z1006,Z1006⟩,⟨(R u16 Z1623 16),Z6016,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7051,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z332,Z3746,Z332,Z332⟩,⟨(R u85 Z1178 85),(R Z4815 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1899 101),(R Z6456 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),Z7290,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4028 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1374 27),Z5085,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2322 101),(R Z6658 u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R (R Z7713 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4320,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1512,Z5379,Z1512,Z1512⟩,⟨Z2578,Z6882,Z2578,Z2578⟩,⟨Z3274,(R Z7838 u110 110),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1033,Z4692,Z1033,Z1033⟩,⟨Z1659,Z6086,Z1659,Z1659⟩,⟨Z2797,(R (R Z7138 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R Z400 u80 80),Z3789,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1203,(R Z4891 u8 8),Z1203,Z1203⟩,⟨Z2086,(R (R Z6508 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u57 Z2949 57),Z7369,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4104,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),Z5114,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,(R (R Z6724 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3173,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z770,Z4404,Z770,Z770⟩,⟨Z1531,Z5616,Z1531,Z1531⟩,⟨Z2641,(R (R Z6925 u44 44) u108 108),Z2641,Z2641⟩,Z3300⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,⟨Z1115,(R Z4751 u8 8),Z1115,Z1115⟩,⟨Z1786,Z6185,Z1786,Z1786⟩,⟨Z2824,Z7169,Z2824,Z2824⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨Z1238,Z4957,Z1238,Z1238⟩,⟨(R Z2141 u44 44),(R Z6564 u98 98),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2981 121),(R Z7643 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,Z4180,Z660,Z660⟩,⟨(R u91 Z1425 91),Z5150,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2429 u103 103),(R (R Z6822 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3206,(R (R Z7777 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4476,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1547,Z5759,Z1547,Z1547⟩,⟨(R u56 Z2660 56),(R Z6996 u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4560,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z5966,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2696 u120 120),Z7028,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨Z1141,(R Z4790 u8 8),Z1141,Z1141⟩,⟨(R (R Z1844 u40 40) u44 44),Z6257,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u56 (R Z2880 u40 40) 56),Z7264,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩⟩,⟨⟨Z510,(R Z3980 u8 8),Z510,Z510⟩,⟨(R Z1331 u18 18),Z5065,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2222,(R (R Z6640 u44 44) u108 108),Z2222,Z2222⟩,⟨Z3096,(R Z7676 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u16 Z687 16),Z4268,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1500,Z5192,Z1500,Z1500⟩,⟨Z2541,(R (R Z6867 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3262,(R (R Z7824 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1014,Z4632,Z1014,Z1014⟩,⟨Z1636,Z6028,Z1636,Z1636⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7061 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3754,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1183,(R Z4852 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R (R Z6467 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z565,(R Z4048 u8 8),Z565,Z565⟩,⟨(R u91 Z1380 91),Z5090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z6684,Z2341,Z2341⟩,⟨(R u121 Z3137 121),(R (R Z7717 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4336,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1516,Z5409,Z1516,Z1516⟩,⟨(R Z2588 u98 98),Z6905,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u56 Z3278 56),Z7843,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z150,Z3579,Z150,Z150⟩,⟨(R u85 Z1070 85),Z4724,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6098,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2804 u102 102),(R (R (R Z7152 u44 44) u108 108) u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3826,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u56 Z1210 56),(R Z4903 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2102 121),(R Z6535 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,⟨(R u27 Z1397 27),Z5125,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2405,(R (R Z6741 u44 44) u108 108),Z2405,Z2405⟩,⟨Z3180,(R (R Z7755 u98 98) u110 110),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u80 80),Z4424,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1535,Z5716,Z1535,Z1535⟩,⟨Z2646,Z6931,Z2646,Z2646⟩,Z3309⟩⟩,⟨⟨⟨Z187,Z3635,Z187,Z187⟩,⟨(R u85 Z1125 85),(R Z4756 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1791,Z6200,Z1791,Z1791⟩,⟨Z2850,(R Z7182 u110 110),Z2850,Z2850⟩⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,⟨Z1248,Z5003,Z1248,Z1248⟩,⟨(R (R Z2166 u108 108) u110 110),(R (R Z6574 u44 44) u108 108),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7649 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4196,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),Z5158,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),(R (R Z6832 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3210 u110 110),(R (R Z7781 u44 44) u108 108),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4492,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1552,Z5776,Z1552,Z1552⟩,⟨(R u56 Z2664 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z925 82),Z4516,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u27 Z1560 27),Z5788,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2676,(R (R Z7017 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨Z192,Z3645,Z192,Z192⟩,⟨(R u85 Z1130 85),(R Z4763 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1812 u103 103),(R Z6209 u110 110),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2858 u103 103),Z7236,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨Z1254,Z5020,Z1254,Z1254⟩,⟨Z2181,Z6588,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7655,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4220,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1463,Z5172,Z1463,Z1463⟩,⟨(R u16 Z2451 16),(R Z6844 u98 98),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3233,Z7792,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),Z4584,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),Z7036,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3719,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1167,(R Z4797 u8 8),Z1167,Z1167⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6269 u110 110),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z534,(R Z4000 u8 8),Z534,Z534⟩,⟨(R u82 Z1350 82),Z5074,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2285 37),(R (R Z6647 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3103 u108 108),(R (R (R Z7690 u44 44) u98 98) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨Z1505,Z5341,Z1505,Z1505⟩,⟨(R Z2563 u18 18),(R Z6873 u110 110),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3267,(R (R Z7829 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨Z1650,(R Z6062 u98 98),Z1650,Z1650⟩,⟨(R u56 Z2764 56),(R (R Z7121 u44 44) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z385,Z3775,Z385,Z385⟩,⟨(R u85 Z1189 85),(R Z4867 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 Z2055 104),Z6488,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2942 121),(R Z7347 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4076,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1385 91),Z5106,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),Z6696,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3149 121),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4368,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1524,Z5432,Z1524,Z1524⟩,⟨Z2621,Z6912,Z2621,Z2621⟩,⟨Z3283,Z7851,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3598,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4736 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1735 u38 38),(R (R Z6141 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2810 56),(R (R Z7157 u44 44) u108 108),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3835,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),Z4914,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2122,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2974 121),(R Z7386 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z645,Z4148,Z645,Z645⟩,⟨(R u27 Z1402 27),Z5139,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R Z6758 u110 110),Z2414,Z2414⟩,⟨Z3188,(R Z7763 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z783 16),Z4444,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,Z5737,Z1540,Z1540⟩,⟨Z2651,Z6979,Z2651,Z2651⟩,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4532,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u27 Z1570 27),Z5854,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2683,(R (R Z7021 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3656,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1134 82),(R Z4768 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u56 Z2864 56),Z7244,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5028,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,(R (R (R Z6630 u44 44) u108 108) u110 110),Z2207,Z2207⟩,⟨(R Z3073 u44 44),(R (R Z7669 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z680,Z4236,Z680,Z680⟩,⟨(R u85 Z1475 85),Z5177,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2490 57),Z6851,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3240,Z7796,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z4600,Z989,Z989⟩,⟨(R u16 Z1620 16),(R Z6006 u110 110),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 Z2729 101),(R (R Z7046 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3742,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1175 85),(R Z4810 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1885 37),Z6449,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R Z7282 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4016 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1363 27),Z5081,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2316 101),(R (R Z6652 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),(R Z7696 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4308,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1509,Z5372,Z1509,Z1509⟩,⟨Z2568,Z6879,Z2568,Z2568⟩,⟨Z3271,(R Z7833 u110 110),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1029 82),Z4676,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1656 u80 80),(R (R Z6076 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2778 u38 38),(R Z7132 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3784,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1199,(R Z4886 u8 8),Z1199,Z1199⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R Z6505 u44 44) u108 108),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120)⟩,⟨Z2946,(R (R Z7363 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),Z4092,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1390 91),Z5110,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6711,Z2382,Z2382⟩,⟨Z3161,(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),Z3161,Z3161⟩⟩,⟨⟨Z765,Z4384,Z765,Z765⟩,⟨Z1528,Z5532,Z1528,Z1528⟩,⟨Z2630,Z6921,Z2630,Z2630⟩,Z3294⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z1109,(R Z4745 u8 8),Z1109,Z1109⟩,⟨Z1773,Z6160,Z1773,Z1773⟩,⟨(R u56 Z2815 56),(R Z7162 u110 110),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,⟨Z1232,Z4926,Z1232,Z1232⟩,⟨Z2136,(R Z6554 u98 98),Z2136,Z2136⟩,⟨(R u121 Z2978 121),Z7395,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,⟨(R u91 Z1422 91),Z5146,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,Z6778,Z2421,Z2421⟩,⟨Z3199,(R Z7767 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z790 16),Z4464,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨Z2655,(R Z6986 u110 110),Z2655,Z2655⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4548,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1584 91),Z5958,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2693,(R Z7025 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3666,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u82 Z1138 82),(R Z4786 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1834,Z6229,Z1834,Z1834⟩,⟨(R u56 Z2872 56),(R Z7253 u98 98),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R (R Z6637 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3077 u44 44),(R Z7673 u110 110),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u16 Z684 16),Z4256,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u85 Z1487 85),Z5184,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2519 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,(R (R (R Z7821 u44 44) u108 108) u110 110),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z4620,Z1008,Z1008⟩,⟨(R u16 Z1626 16),Z6025,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u101 Z2738 101),Z7052,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z334,Z3747,Z334,Z334⟩,⟨Z1180,(R Z4829 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z6457,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2933 121),Z7291,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4032 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2325 u110 110),(R Z6670 u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3124 57),(R (R Z7714 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4324,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1513,Z5381,Z1513,Z1513⟩,⟨(R u82 Z2580 82),(R Z6891 u98 98),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R u56 Z3275 56),(R Z7840 u110 110),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨Z1034,Z4700,Z1034,Z1034⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6088,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7140,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3792,Z406,Z406⟩,⟨(R u56 Z1205 56),(R Z4895 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2093 121),(R Z6509 u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4112,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3174,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R Z771 u80 80),Z4412,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1532,Z5671,Z1532,Z1532⟩,⟨Z2642,(R Z6926 u110 110),Z2642,Z2642⟩,Z3302⟩⟩,⟨⟨⟨Z184,Z3620,Z184,Z184⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4752 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1787,(R Z6193 u98 98),Z1787,Z1787⟩,⟨Z2843,Z7171,Z2843,Z2843⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨Z1239,Z4970,Z1239,Z1239⟩,⟨(R Z2143 u44 44),(R Z6566 u98 98),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4184,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),Z5154,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2430 u103 103),Z6824,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3207 u110 110),(R (R Z7778 u44 44) u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4480,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1548,Z5760,Z1548,Z1548⟩,⟨Z2661,(R Z6997 u98 98),Z2661,Z2661⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3425,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z945 27),Z4564,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),Z5981,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2697,Z7030,Z2697,Z2697⟩⟩,⟨⟨(R Z294 u69 69),Z3712,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1148,(R Z4792 u8 8),Z1148,Z1148⟩,⟨(R u104 Z1850 104),(R (R Z6265 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u56 Z2881 56),(R (R (R Z7272 u44 44) u108 108) u110 110),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z511,(R Z3984 u8 8),Z511,Z511⟩,⟨(R u82 Z1344 82),Z5066,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2276,(R (R Z6642 u44 44) u108 108),Z2276,Z2276⟩,⟨(R Z3099 u108 108),Z7678,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z688,Z4272,Z688,Z688⟩,⟨Z1501,Z5201,Z1501,Z1501⟩,⟨Z2547,(R (R Z6868 u44 44) u108 108),Z2547,Z2547⟩,⟨Z3263,(R (R Z7825 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1016 82),Z4640,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1641,Z6032,Z1641,Z1641⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7062 u110 110),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3756,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1184,(R Z4856 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7339,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z566 16),Z4052,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1381 91),Z5091,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z6686,Z2342,Z2342⟩,⟨(R u121 Z3138 121),(R Z7718 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4348,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨Z2594,Z6906,Z2594,Z2594⟩,⟨(R u56 Z3279 56),Z7844,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z151,Z3589,Z151,Z151⟩,⟨(R u85 Z1072 85),Z4728,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6100,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7153 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3828,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1212,Z4904,Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R Z6536 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z639,Z4132,Z639,Z639⟩,⟨(R u27 Z1398 27),Z5127,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z6742 u110 110),Z2406,Z2406⟩,⟨Z3181,(R (R Z7756 u98 98) u110 110),Z3181,Z3181⟩⟩,⟨⟨(R Z775 u80 80),Z4428,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,Z5722,Z1536,Z1536⟩,⟨Z2647,(R Z6972 u98 98),Z2647,Z2647⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z188,Z3637,Z188,Z188⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4757 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1799,(R (R Z6205 u44 44) u108 108),Z1799,Z1799⟩,⟨(R (R Z2853 u103 103) u120 120),Z7184,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z482,Z3866,Z482,Z482⟩,⟨(R Z1249 u120 120),Z5005,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6575 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7650 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4204,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),Z5159,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z6833 u110 110),Z2435,Z2435⟩,⟨Z3211,(R Z7784 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4496,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨(R u56 Z2665 56),(R Z7003 u110 110),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38437 ok38437)
